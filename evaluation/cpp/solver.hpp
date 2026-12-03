#pragma once

#include "common.hpp"

namespace detail {

template <typename T>
struct SolverWorkspace {
  std::vector<T> prev_f;
  std::vector<T> prev_b;
  std::vector<T> curr_f;
  std::vector<T> curr_b;
  std::vector<T> level_image;
  std::vector<T> level_alpha;
  std::vector<PixelCoeffs<T>> coeffs;
  std::vector<int> x_map;

  void ensure_capacity(std::size_t max_pixels, std::size_t max_w) {
    if (prev_f.size() < max_pixels * kChannels) {
      prev_f.resize(max_pixels * kChannels);
      prev_b.resize(max_pixels * kChannels);
      curr_f.resize(max_pixels * kChannels);
      curr_b.resize(max_pixels * kChannels);
      level_image.resize(max_pixels * kChannels);
      level_alpha.resize(max_pixels);
      coeffs.resize(max_pixels);
    }
    if (x_map.size() < max_w) {
      x_map.resize(max_w);
    }
  }
};

template <typename T>
inline SolverWorkspace<T> &thread_workspace() {
  thread_local SolverWorkspace<T> ws;
  return ws;
}

template <int C, typename T>
inline void resize_nearest_buffer(
    T *dst,
    const T *src,
    int h_src,
    int w_src,
    int h_dst,
    int w_dst,
    int *x_map_buf = nullptr
) {
  if (h_src <= 0 || w_src <= 0 || h_dst <= 0 || w_dst <= 0) {
    return;
  }
  std::vector<int> local_map;
  int *x_map = x_map_buf;
  if (x_map == nullptr) {
    local_map.resize(static_cast<std::size_t>(w_dst));
    x_map = local_map.data();
  }
  for (int x = 0; x < w_dst; ++x) {
    x_map[x] = resize_coord(x, w_src, w_dst) * C;
  }
  const std::size_t src_row_stride = static_cast<std::size_t>(w_src) * C;
  const std::size_t dst_row_stride = static_cast<std::size_t>(w_dst) * C;
  const bool use_omp = static_cast<std::size_t>(h_dst) * static_cast<std::size_t>(w_dst) >=
                       kParallelPixelThreshold;
#pragma omp parallel for schedule(static) if (use_omp)
  for (int y = 0; y < h_dst; ++y) {
    const int y_src = resize_coord(y, h_src, h_dst);
    const T *src_row = src + static_cast<std::size_t>(y_src) * src_row_stride;
    T *dst_row = dst + static_cast<std::size_t>(y) * dst_row_stride;
    for (int x = 0; x < w_dst; ++x) {
      const T *spx = src_row + x_map[x];
      T *dpx = dst_row + static_cast<std::size_t>(x) * C;
      for (int c = 0; c < C; ++c) {
        dpx[c] = spx[c];
      }
    }
  }
}

template <typename T>
inline void sanitize_alpha_buffer(T *dst, const T *src, std::size_t n_pixels) noexcept {
  const bool use_omp = n_pixels >= kParallelPixelThreshold;
#pragma omp parallel for schedule(static) if (use_omp)
  for (std::size_t i = 0; i < n_pixels; ++i) {
    dst[i] = clamp01_safe(src[i]);
  }
}

template <typename Fn>
inline void for_each_boundary_clamped(int h, int w, Fn &&fn) noexcept {
  const std::size_t ws = static_cast<std::size_t>(w);
  const auto visit = [&](int y, int x) noexcept {
    const std::size_t row = static_cast<std::size_t>(y) * ws;
    const std::size_t idx = row + static_cast<std::size_t>(x);
    const std::size_t idx_l = row + static_cast<std::size_t>(x > 0 ? x - 1 : 0);
    const std::size_t idx_r = row + static_cast<std::size_t>(x + 1 < w ? x + 1 : w - 1);
    const std::size_t idx_u = static_cast<std::size_t>(y > 0 ? y - 1 : 0) * ws +
                              static_cast<std::size_t>(x);
    const std::size_t idx_d = static_cast<std::size_t>(y + 1 < h ? y + 1 : h - 1) * ws +
                              static_cast<std::size_t>(x);
    fn(y, x, idx, idx_l, idx_r, idx_u, idx_d);
  };

  for (int x = 0; x < w; ++x) {
    visit(0, x);
  }
  if (h > 1) {
    for (int x = 0; x < w; ++x) {
      visit(h - 1, x);
    }
  }
  for (int y = 1; y < h - 1; ++y) {
    visit(y, 0);
    if (w > 1) {
      visit(y, w - 1);
    }
  }
}

template <typename T>
inline void validate_and_compute_initial_means(
    const T *image,
    const T *alpha,
    int h,
    int w,
    T *fg_mean,
    T *bg_mean
) {
  double fg_sum[kChannels]{0.0, 0.0, 0.0};
  double bg_sum[kChannels]{0.0, 0.0, 0.0};
  double fg_comp[kChannels]{0.0, 0.0, 0.0};
  double bg_comp[kChannels]{0.0, 0.0, 0.0};
  std::size_t fg_count = 0;
  std::size_t bg_count = 0;

  const std::size_t n_pixels = static_cast<std::size_t>(h) * static_cast<std::size_t>(w);
  const int shift = std::is_same_v<T, double> ? static_cast<int>(std::bit_width(n_pixels)) + 1 : 0;
  const double scale = std::is_same_v<T, double> ? std::ldexp(1.0, -shift) : 1.0;

  const auto neumaier_add = [](double &s, double &comp, double x) noexcept {
    const double t = s + x;
    comp += (std::fabs(s) >= std::fabs(x)) ? ((s - t) + x) : ((x - t) + s);
    s = t;
  };

  for (std::size_t idx = 0; idx < n_pixels; ++idx) {
    const T a_raw = alpha[idx];
    const T *px = image + idx * kChannels;
    const T r = px[0];
    const T g = px[1];
    const T b = px[2];
    if (!std::isfinite(a_raw) || !std::isfinite(r) || !std::isfinite(g) || !std::isfinite(b)) {
      throw std::invalid_argument("image and alpha must contain only finite values");
    }
    const double a0 = static_cast<double>(clamp01_safe(a_raw));
    if (a0 > kInitialForegroundThreshold) {
      if constexpr (std::is_same_v<T, double>) {
        neumaier_add(fg_sum[0], fg_comp[0], r * scale);
        neumaier_add(fg_sum[1], fg_comp[1], g * scale);
        neumaier_add(fg_sum[2], fg_comp[2], b * scale);
      } else {
        fg_sum[0] += static_cast<double>(r);
        fg_sum[1] += static_cast<double>(g);
        fg_sum[2] += static_cast<double>(b);
      }
      ++fg_count;
    }
    if (a0 < kInitialBackgroundThreshold) {
      if constexpr (std::is_same_v<T, double>) {
        neumaier_add(bg_sum[0], bg_comp[0], r * scale);
        neumaier_add(bg_sum[1], bg_comp[1], g * scale);
        neumaier_add(bg_sum[2], bg_comp[2], b * scale);
      } else {
        bg_sum[0] += static_cast<double>(r);
        bg_sum[1] += static_cast<double>(g);
        bg_sum[2] += static_cast<double>(b);
      }
      ++bg_count;
    }
  }

  for (int c = 0; c < kChannels; ++c) {
    const double fg_avg =
        fg_count > 0 ? std::ldexp((fg_sum[c] + fg_comp[c]) / static_cast<double>(fg_count), shift)
                     : 0.0;
    const double bg_avg =
        bg_count > 0 ? std::ldexp((bg_sum[c] + bg_comp[c]) / static_cast<double>(bg_count), shift)
                     : 0.0;
    fg_mean[c] = clamp01_safe(static_cast<T>(fg_avg));
    bg_mean[c] = clamp01_safe(static_cast<T>(bg_avg));
  }
}

template <typename T, bool AlphaSanitized = false>
inline void build_level_coefficients_buffer(
    const T *alpha,
    int h,
    int w,
    T eps,
    T omega,
    PixelCoeffs<T> *coeffs
) {
  if (h <= 0 || w <= 0) {
    return;
  }

  const T min_normal = std::numeric_limits<T>::min();
  const T inv_min_normal = T(1) / min_normal;
  const T max_val = std::numeric_limits<T>::max();
  const T huge_thresh = max_val / T(16);
  const T s_up = std::ldexp(T(1), std::numeric_limits<T>::digits + 2);

  T eps_s = eps;
  T omega_s = omega;
  T inv_scale_up = T(1);
  const T hi_param = std::max(eps, omega);
  if (eps < min_normal * T(8) && hi_param <= huge_thresh / s_up) {
    eps_s = eps * s_up;
    omega_s = omega * s_up;
    inv_scale_up = T(1) / s_up;
  }

  const auto read_alpha = [&](std::size_t idx) noexcept -> T {
    if constexpr (AlphaSanitized) {
      return alpha[idx];
    } else {
      return clamp01_safe(alpha[idx]);
    }
  };

  const auto compute_pixel = [&](std::size_t idx,
                                 std::size_t idx_l,
                                 std::size_t idx_r,
                                 std::size_t idx_u,
                                 std::size_t idx_d) noexcept {
    const T a0 = read_alpha(idx);
    const T a1 = T(1) - a0;
    const T t0 = omega_s * std::fabs(a0 - read_alpha(idx_l));
    const T t1 = omega_s * std::fabs(a0 - read_alpha(idx_r));
    const T t2 = omega_s * std::fabs(a0 - read_alpha(idx_u));
    const T t3 = omega_s * std::fabs(a0 - read_alpha(idx_d));
    const T hi = std::max(eps_s, std::max(std::max(t0, t1), std::max(t2, t3)));

    T u0;
    T u1;
    T u2;
    T u3;
    T u01;
    T u23;
    T U;
    if (hi == T(0)) {
      u0 = u1 = u2 = u3 = T(1);
      u01 = T(2);
      u23 = T(2);
      U = T(4);
    } else if (hi >= min_normal && hi <= inv_min_normal) {
      const T inv_hi = T(1) / hi;
      const T eps_n = eps_s * inv_hi;
      u0 = eps_n + t0 * inv_hi;
      u1 = eps_n + t1 * inv_hi;
      u2 = eps_n + t2 * inv_hi;
      u3 = eps_n + t3 * inv_hi;
      u01 = u0 + u1;
      u23 = u2 + u3;
      U = u01 + u23;
    } else {
      const T eps_n = eps_s / hi;
      u0 = eps_n + (t0 / hi);
      u1 = eps_n + (t1 / hi);
      u2 = eps_n + (t2 / hi);
      u3 = eps_n + (t3 / hi);
      u01 = u0 + u1;
      u23 = u2 + u3;
      U = u01 + u23;
    }

    const T q = std::fma(a0, a0, a1 * a1);
    T gF;
    T gB;
    if (inv_scale_up != T(1)) {
      const T W_true = (hi * inv_scale_up) * U;
      const T inv_D = T(1) / (W_true + q);
      gF = a0 * inv_D;
      gB = a1 * inv_D;
    } else if (hi <= huge_thresh) {
      const T inv_D = T(1) / std::fma(hi, U, q);
      gF = a0 * inv_D;
      gB = a1 * inv_D;
    } else {
      const T inv_Ds = T(1) / (U + q / hi);
      gF = (a0 / hi) * inv_Ds;
      gB = (a1 / hi) * inv_Ds;
    }

    coeffs[idx] = PixelCoeffs<T>{
        signed_ratio(u0, u1),
        signed_ratio(u2, u3),
        signed_ratio(u01, u23),
        gF,
        gB,
    };
  };

  const std::size_t ws = static_cast<std::size_t>(w);
  const bool use_omp = static_cast<std::size_t>(h) * ws >= kParallelPixelThreshold;

#pragma omp parallel for schedule(static) if (use_omp)
  for (int y = 1; y < h - 1; ++y) {
    const std::size_t row = static_cast<std::size_t>(y) * ws;
    for (int x = 1; x < w - 1; ++x) {
      const std::size_t idx = row + static_cast<std::size_t>(x);
      compute_pixel(idx, idx - 1, idx + 1, idx - ws, idx + ws);
    }
  }

  for_each_boundary_clamped(
      h,
      w,
      [&](int /*y*/,
          int /*x*/,
          std::size_t idx,
          std::size_t idx_l,
          std::size_t idx_r,
          std::size_t idx_u,
          std::size_t idx_d) noexcept { compute_pixel(idx, idx_l, idx_r, idx_u, idx_d); });
}

#if FASTMLFE2_HAS_SSE && FASTMLFE2_HAS_FMA
inline __m128 signed_lerp_sse(__m128 a, __m128 b, float st) noexcept {
  const bool neg = std::signbit(st);
  const __m128 base = neg ? b : a;
  const __m128 other = neg ? a : b;
  return _mm_fmadd_ps(_mm_set1_ps(std::fabs(st)), _mm_sub_ps(other, base), base);
}

inline void store_rgb_sse(float *dst, __m128 v) noexcept {
  _mm_storel_pi(reinterpret_cast<__m64 *>(dst), v);
  _mm_store_ss(dst + 2, _mm_movehl_ps(v, v));
}

template <bool AlphaSanitized>
inline void update_interior_pixel_f32_sse(
    float *F,
    float *B,
    const float *image,
    const float *alpha,
    const PixelCoeffs<float> *coeffs,
    std::size_t idx,
    std::size_t ws,
    __m128 zero,
    __m128 one
) noexcept {
  const float a0 = AlphaSanitized ? alpha[idx] : clamp01_safe(alpha[idx]);
  const float a1 = 1.0f - a0;
  const PixelCoeffs<float> c = coeffs[idx];

  const std::size_t off = idx * kChannels;
  const std::size_t off_l = (idx - 1) * kChannels;
  const std::size_t off_r = (idx + 1) * kChannels;
  const std::size_t off_u = (idx - ws) * kChannels;
  const std::size_t off_d = (idx + ws) * kChannels;

  const __m128 mu_F = signed_lerp_sse(
      signed_lerp_sse(_mm_loadu_ps(F + off_l), _mm_loadu_ps(F + off_r), c.t01),
      signed_lerp_sse(_mm_loadu_ps(F + off_u), _mm_loadu_ps(F + off_d), c.t23),
      c.t0123);
  const __m128 mu_B = signed_lerp_sse(
      signed_lerp_sse(_mm_loadu_ps(B + off_l), _mm_loadu_ps(B + off_r), c.t01),
      signed_lerp_sse(_mm_loadu_ps(B + off_u), _mm_loadu_ps(B + off_d), c.t23),
      c.t0123);

  const __m128 img = _mm_loadu_ps(image + off);
  const __m128 r = _mm_fmadd_ps(
      _mm_set1_ps(a0),
      _mm_sub_ps(img, mu_F),
      _mm_mul_ps(_mm_set1_ps(a1), _mm_sub_ps(img, mu_B)));

  const __m128 out_F = _mm_min_ps(_mm_max_ps(_mm_fmadd_ps(_mm_set1_ps(c.gF), r, mu_F), zero), one);
  const __m128 out_B = _mm_min_ps(_mm_max_ps(_mm_fmadd_ps(_mm_set1_ps(c.gB), r, mu_B), zero), one);

  store_rgb_sse(F + off, out_F);
  store_rgb_sse(B + off, out_B);
}
#endif

template <typename T, bool AlphaSanitized>
inline void update_pixel_scalar(
    T *F,
    T *B,
    const T *image,
    const T *alpha,
    const PixelCoeffs<T> *coeffs,
    std::size_t idx,
    std::size_t idx_l,
    std::size_t idx_r,
    std::size_t idx_u,
    std::size_t idx_d
) noexcept {
  const T a0 = AlphaSanitized ? alpha[idx] : clamp01_safe(alpha[idx]);
  const T a1 = T(1) - a0;
  const PixelCoeffs<T> c = coeffs[idx];

  const T *I_px = image + idx * kChannels;
  const T *Fl = F + idx_l * kChannels;
  const T *Fr = F + idx_r * kChannels;
  const T *Fu = F + idx_u * kChannels;
  const T *Fd = F + idx_d * kChannels;
  const T *Bl = B + idx_l * kChannels;
  const T *Br = B + idx_r * kChannels;
  const T *Bu = B + idx_u * kChannels;
  const T *Bd = B + idx_d * kChannels;
  T *F_out = F + idx * kChannels;
  T *B_out = B + idx * kChannels;

  for (int ch = 0; ch < kChannels; ++ch) {
    const T mu_F = signed_lerp(
        signed_lerp(Fl[ch], Fr[ch], c.t01),
        signed_lerp(Fu[ch], Fd[ch], c.t23),
        c.t0123);
    const T mu_B = signed_lerp(
        signed_lerp(Bl[ch], Br[ch], c.t01),
        signed_lerp(Bu[ch], Bd[ch], c.t23),
        c.t0123);
    const T img = I_px[ch];
    const T r = std::fma(a0, img - mu_F, a1 * (img - mu_B));
    F_out[ch] = clamp01_safe(std::fma(c.gF, r, mu_F));
    B_out[ch] = clamp01_safe(std::fma(c.gB, r, mu_B));
  }
}

template <typename T, bool AlphaSanitized>
inline void red_black_half_step_in_parallel(
    T *F,
    T *B,
    const T *image,
    const T *alpha,
    const PixelCoeffs<T> *coeffs,
    int h,
    int w,
    int color
) noexcept {
  if (h <= 0 || w <= 0) {
    return;
  }

  const int color_bit = color & 1;
  const std::size_t ws = static_cast<std::size_t>(w);

#if FASTMLFE2_HAS_SSE && FASTMLFE2_HAS_FMA
  if constexpr (std::is_same_v<T, float>) {
    const __m128 zero = _mm_setzero_ps();
    const __m128 one = _mm_set1_ps(1.0f);
#pragma omp for schedule(static) nowait
    for (int y = 1; y < h - 1; ++y) {
      const std::size_t row = static_cast<std::size_t>(y) * ws;
      const int x_start = (((color_bit + y) & 1) == 0) ? 2 : 1;
      for (int x = x_start; x < w - 1; x += 2) {
        update_interior_pixel_f32_sse<AlphaSanitized>(
            F, B, image, alpha, coeffs, row + static_cast<std::size_t>(x), ws, zero, one);
      }
    }
  } else
#endif
  {
#pragma omp for schedule(static) nowait
    for (int y = 1; y < h - 1; ++y) {
      const std::size_t row = static_cast<std::size_t>(y) * ws;
      const int x_start = (((color_bit + y) & 1) == 0) ? 2 : 1;
      for (int x = x_start; x < w - 1; x += 2) {
        const std::size_t idx = row + static_cast<std::size_t>(x);
        update_pixel_scalar<T, AlphaSanitized>(
            F, B, image, alpha, coeffs, idx, idx - 1, idx + 1, idx - ws, idx + ws);
      }
    }
  }

  // Implicit barrier at the end of omp single ensures all interior rows and boundary pixels
  // for this parity finish before any thread begins the opposite parity.
#pragma omp single
  {
    for_each_boundary_clamped(
        h,
        w,
        [&](int y,
            int x,
            std::size_t idx,
            std::size_t idx_l,
            std::size_t idx_r,
            std::size_t idx_u,
            std::size_t idx_d) noexcept {
          if (((x + y) & 1) == color_bit) {
            update_pixel_scalar<T, AlphaSanitized>(
                F, B, image, alpha, coeffs, idx, idx_l, idx_r, idx_u, idx_d);
          }
        });
  }
}

template <typename T, bool AlphaSanitized = false>
inline void red_black_half_step_buffer(
    T *F,
    T *B,
    const T *image,
    const T *alpha,
    const PixelCoeffs<T> *coeffs,
    int h,
    int w,
    int color
) {
  if (h <= 0 || w <= 0) {
    return;
  }
  const bool use_omp = static_cast<std::size_t>(h) * static_cast<std::size_t>(w) >=
                       kParallelPixelThreshold;
#pragma omp parallel if (use_omp)
  {
    ScopedFTZDAZ ftz_daz;
    red_black_half_step_in_parallel<T, AlphaSanitized>(F, B, image, alpha, coeffs, h, w, color);
  }
}

template <typename T>
inline void estimate_multilevel(
    MutableImage<T> foreground_out,
    MutableImage<T> background_out,
    ConstImage<T> input_image,
    ConstAlpha<T> input_alpha,
    T regularization,
    T gradient_weight,
    int n_small_iterations,
    int n_big_iterations,
    int small_size
) {
  const int h0 = static_cast<int>(input_image.shape(0));
  const int w0 = static_cast<int>(input_image.shape(1));
  if (h0 <= 0 || w0 <= 0) {
    throw std::invalid_argument("input image must be non-empty");
  }
  if (static_cast<int>(input_alpha.shape(0)) != h0 || static_cast<int>(input_alpha.shape(1)) != w0) {
    throw std::invalid_argument("alpha shape must match input image height and width");
  }
  if (static_cast<int>(foreground_out.shape(0)) != h0 ||
      static_cast<int>(foreground_out.shape(1)) != w0 ||
      static_cast<int>(background_out.shape(0)) != h0 ||
      static_cast<int>(background_out.shape(1)) != w0) {
    throw std::invalid_argument("output shapes must match input image");
  }
  if (!std::isfinite(regularization) || regularization <= T(0)) {
    throw std::invalid_argument("regularization must be a finite positive value");
  }
  if (!std::isfinite(gradient_weight) || gradient_weight < T(0)) {
    throw std::invalid_argument("gradient_weight must be a finite non-negative value");
  }
  if (n_small_iterations < 0 || n_big_iterations < 0 || small_size < 1) {
    throw std::invalid_argument("invalid iteration or small_size parameters");
  }

  const T *image_ptr = input_image.data();
  const T *alpha_ptr = input_alpha.data();
  T *fg_out_ptr = foreground_out.data();
  T *bg_out_ptr = background_out.data();

  nb::gil_scoped_release release;

  T fg_mean[kChannels]{};
  T bg_mean[kChannels]{};
  validate_and_compute_initial_means(image_ptr, alpha_ptr, h0, w0, fg_mean, bg_mean);

  const std::size_t max_pixels = static_cast<std::size_t>(h0) * static_cast<std::size_t>(w0);
  SolverWorkspace<T> &ws = thread_workspace<T>();
  ws.ensure_capacity(max_pixels, static_cast<std::size_t>(w0));

  for (int c = 0; c < kChannels; ++c) {
    ws.prev_f[c] = fg_mean[c];
    ws.prev_b[c] = bg_mean[c];
  }

  int prev_h = 1;
  int prev_w = 1;
  const auto shapes =
      build_multilevel_shapes_flat(h0, w0, small_size, n_small_iterations, n_big_iterations);
  const int n_levels = static_cast<int>(shapes.size() / 3) - 1;

  for (int i_level = 0; i_level <= n_levels; ++i_level) {
    const std::size_t base = static_cast<std::size_t>(i_level) * 3;
    const int h = shapes[base + 0];
    const int w = shapes[base + 1];
    const int n_iter = shapes[base + 2];
    const bool final_level = (i_level == n_levels);

    T *curr_f = final_level ? fg_out_ptr : ws.curr_f.data();
    T *curr_b = final_level ? bg_out_ptr : ws.curr_b.data();

    resize_nearest_buffer<kChannels>(
        curr_f, ws.prev_f.data(), prev_h, prev_w, h, w, ws.x_map.data());
    resize_nearest_buffer<kChannels>(
        curr_b, ws.prev_b.data(), prev_h, prev_w, h, w, ws.x_map.data());

    if (n_iter > 0) {
      const std::size_t level_pixels = static_cast<std::size_t>(h) * static_cast<std::size_t>(w);
      const T *level_img = image_ptr;
      if (!final_level) {
        resize_nearest_buffer<kChannels>(
            ws.level_image.data(), image_ptr, h0, w0, h, w, ws.x_map.data());
        resize_nearest_buffer<1>(
            ws.level_alpha.data(), alpha_ptr, h0, w0, h, w, ws.x_map.data());
        sanitize_alpha_buffer(ws.level_alpha.data(), ws.level_alpha.data(), level_pixels);
        level_img = ws.level_image.data();
      } else {
        sanitize_alpha_buffer(ws.level_alpha.data(), alpha_ptr, level_pixels);
      }
      const T *level_alpha = ws.level_alpha.data();

      // Build coefficients with full IEEE 754 subnormal support (no FTZ/DAZ).
      build_level_coefficients_buffer<T, true>(
          level_alpha, h, w, regularization, gradient_weight, ws.coeffs.data());

      const bool use_omp = level_pixels >= kParallelPixelThreshold;
#pragma omp parallel if (use_omp)
      {
        ScopedFTZDAZ ftz_daz;
        for (int iter = 0; iter < n_iter; ++iter) {
          red_black_half_step_in_parallel<T, true>(
              curr_f,
              curr_b,
              level_img,
              level_alpha,
              ws.coeffs.data(),
              h,
              w,
              static_cast<int>(SweepColor::red));
          red_black_half_step_in_parallel<T, true>(
              curr_f,
              curr_b,
              level_img,
              level_alpha,
              ws.coeffs.data(),
              h,
              w,
              static_cast<int>(SweepColor::black));
        }
      }
    }

    if (!final_level) {
      std::swap(ws.prev_f, ws.curr_f);
      std::swap(ws.prev_b, ws.curr_b);
      prev_h = h;
      prev_w = w;
    }
  }
}

}  // namespace detail
