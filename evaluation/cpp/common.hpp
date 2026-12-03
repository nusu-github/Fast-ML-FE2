#pragma once

#include <nanobind/nanobind.h>
#include <nanobind/ndarray.h>
#include <nanobind/stl/vector.h>

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <vector>

#if defined(__SSE__) || defined(_M_X64) || (defined(_M_IX86_FP) && _M_IX86_FP >= 1)
#include <xmmintrin.h>
#define FASTMLFE2_HAS_SSE 1
#else
#define FASTMLFE2_HAS_SSE 0
#endif

#if defined(__FMA__)
#include <immintrin.h>
#define FASTMLFE2_HAS_FMA 1
#else
#define FASTMLFE2_HAS_FMA 0
#endif

#if defined(_OPENMP)
#include <omp.h>
#endif

namespace nb = nanobind;

template <typename T>
using ConstImage = nb::ndarray<const T, nb::numpy, nb::shape<-1, -1, 3>, nb::c_contig>;
template <typename T>
using MutableImage = nb::ndarray<T, nb::numpy, nb::shape<-1, -1, 3>, nb::c_contig>;
template <typename T>
using ConstAlpha = nb::ndarray<const T, nb::numpy, nb::shape<-1, -1>, nb::c_contig>;
template <typename T>
using MutableAlpha = nb::ndarray<T, nb::numpy, nb::shape<-1, -1>, nb::c_contig>;
template <typename T>
using ConstCoeffs5 = nb::ndarray<const T, nb::numpy, nb::shape<-1, -1, 5>, nb::c_contig>;
template <typename T>
using MutableCoeffs5 = nb::ndarray<T, nb::numpy, nb::shape<-1, -1, 5>, nb::c_contig>;

inline constexpr int kChannels = 3;
inline constexpr double kInitialForegroundThreshold = 0.9;
inline constexpr double kInitialBackgroundThreshold = 0.1;
inline constexpr std::size_t kParallelPixelThreshold = 16384;

enum class SweepColor : int {
  red = 0,
  black = 1,
};

template <typename T>
struct PixelCoeffs {
  T t01;
  T t23;
  T t0123;
  T gF;
  T gB;
};

static_assert(sizeof(PixelCoeffs<float>) == 5 * sizeof(float));
static_assert(sizeof(PixelCoeffs<double>) == 5 * sizeof(double));

// Per-thread RAII guard enabling Flush-To-Zero and Denormals-Are-Zero during Red-Black sweeps.
// Never instantiate around build_level_coefficients_buffer, which handles subnormal eps/omega.
struct ScopedFTZDAZ {
#if FASTMLFE2_HAS_SSE
  unsigned int saved_mxcsr;
  ScopedFTZDAZ() noexcept : saved_mxcsr(_mm_getcsr()) {
    _mm_setcsr(saved_mxcsr | 0x8040u);
  }
  ~ScopedFTZDAZ() noexcept {
    _mm_setcsr(saved_mxcsr);
  }
#elif defined(__aarch64__)
  std::uint64_t saved_fpcr;
  ScopedFTZDAZ() noexcept {
    asm volatile("mrs %0, fpcr" : "=r"(saved_fpcr));
    const std::uint64_t next_fpcr = saved_fpcr | (1ULL << 24);
    asm volatile("msr fpcr, %0" : : "r"(next_fpcr));
  }
  ~ScopedFTZDAZ() noexcept {
    asm volatile("msr fpcr, %0" : : "r"(saved_fpcr));
  }
#else
  ScopedFTZDAZ() noexcept = default;
  ~ScopedFTZDAZ() noexcept = default;
#endif
  ScopedFTZDAZ(const ScopedFTZDAZ &) = delete;
  ScopedFTZDAZ &operator=(const ScopedFTZDAZ &) = delete;
};

template <typename T>
inline constexpr T clamp01_safe(T x) noexcept {
  return (x > T(0)) ? ((x < T(1)) ? x : T(1)) : T(0);
}

template <typename T>
inline T signed_ratio(T wa, T wb) noexcept {
  const T s = wa + wb;
  if (s == T(0)) {
    return T(0.5);
  }
  return (wb <= wa) ? (wb / s) : -(wa / s);
}

template <typename T>
inline T signed_lerp(T a, T b, T st) noexcept {
  const bool neg = std::signbit(st);
  const T base = neg ? b : a;
  const T other = neg ? a : b;
  return std::fma(std::fabs(st), other - base, base);
}

inline constexpr int ceil_log2_int(int value) noexcept {
  if (value <= 1) {
    return 0;
  }
  return static_cast<int>(std::bit_width(static_cast<unsigned int>(value - 1)));
}

inline constexpr int resize_coord(int i_dst, int src_size, int dst_size) noexcept {
  return static_cast<int>(
      std::min<std::int64_t>(
          static_cast<std::int64_t>(src_size - 1),
          (static_cast<std::int64_t>(i_dst) * static_cast<std::int64_t>(src_size)) /
              static_cast<std::int64_t>(dst_size)));
}

inline auto build_multilevel_shapes_flat(
    int h0,
    int w0,
    int small_size,
    int n_small_iterations,
    int n_big_iterations
) -> std::vector<std::int32_t> {
  if (h0 <= 0 || w0 <= 0) {
    throw std::invalid_argument("image dimensions must be positive");
  }
  if (small_size < 1 || n_small_iterations < 0 || n_big_iterations < 0) {
    throw std::invalid_argument("invalid multilevel schedule parameters");
  }

  const int max_dim = std::max(h0, w0);
  const int n_levels = ceil_log2_int(max_dim);
  std::vector<std::int32_t> flat_shapes(static_cast<std::size_t>(n_levels + 1) * 3);

  for (int i_level = 0; i_level <= n_levels; ++i_level) {
    int h = 1;
    int w = 1;
    int n_iter = n_small_iterations;
    if (max_dim > 1) {
      const double ratio = static_cast<double>(i_level) / static_cast<double>(n_levels);
      w = static_cast<int>(std::nearbyint(std::pow(static_cast<double>(w0), ratio)));
      h = static_cast<int>(std::nearbyint(std::pow(static_cast<double>(h0), ratio)));
      n_iter = (w <= small_size && h <= small_size) ? n_small_iterations : n_big_iterations;
    }
    const std::size_t base = static_cast<std::size_t>(i_level) * 3;
    flat_shapes[base + 0] = h;
    flat_shapes[base + 1] = w;
    flat_shapes[base + 2] = n_iter;
  }
  return flat_shapes;
}
