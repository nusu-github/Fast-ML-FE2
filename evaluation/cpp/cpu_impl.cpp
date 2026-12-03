#include "solver.hpp"

namespace detail {

template <typename T>
inline void build_level_coefficients_py(
    ConstAlpha<T> alpha,
    T regularization,
    T gradient_weight,
    MutableCoeffs5<T> coeffs_out
) {
  const int h = static_cast<int>(alpha.shape(0));
  const int w = static_cast<int>(alpha.shape(1));
  if (static_cast<int>(coeffs_out.shape(0)) != h || static_cast<int>(coeffs_out.shape(1)) != w) {
    throw std::invalid_argument("coeffs_out shape must match alpha");
  }
  const std::size_t n = static_cast<std::size_t>(h) * static_cast<std::size_t>(w);
  std::vector<PixelCoeffs<T>> tmp(n);
  build_level_coefficients_buffer(alpha.data(), h, w, regularization, gradient_weight, tmp.data());
  T *out = coeffs_out.data();
  for (std::size_t i = 0; i < n; ++i) {
    out[i * 5 + 0] = tmp[i].t01;
    out[i * 5 + 1] = tmp[i].t23;
    out[i * 5 + 2] = tmp[i].t0123;
    out[i * 5 + 3] = tmp[i].gF;
    out[i * 5 + 4] = tmp[i].gB;
  }
}

template <typename T>
inline void red_black_half_step_py(
    MutableImage<T> F,
    MutableImage<T> B,
    ConstImage<T> image,
    ConstAlpha<T> alpha,
    ConstCoeffs5<T> coeffs_in,
    int color
) {
  const int h = static_cast<int>(alpha.shape(0));
  const int w = static_cast<int>(alpha.shape(1));
  if (static_cast<int>(F.shape(0)) != h || static_cast<int>(F.shape(1)) != w ||
      static_cast<int>(B.shape(0)) != h || static_cast<int>(B.shape(1)) != w ||
      static_cast<int>(image.shape(0)) != h || static_cast<int>(image.shape(1)) != w ||
      static_cast<int>(coeffs_in.shape(0)) != h || static_cast<int>(coeffs_in.shape(1)) != w) {
    throw std::invalid_argument("red_black_half_step: shape mismatch");
  }
  const std::size_t n = static_cast<std::size_t>(h) * static_cast<std::size_t>(w);
  std::vector<PixelCoeffs<T>> tmp(n);
  const T *in = coeffs_in.data();
  for (std::size_t i = 0; i < n; ++i) {
    tmp[i] = PixelCoeffs<T>{
        in[i * 5 + 0], in[i * 5 + 1], in[i * 5 + 2], in[i * 5 + 3], in[i * 5 + 4]};
  }
  red_black_half_step_buffer(
      F.data(), B.data(), image.data(), alpha.data(), tmp.data(), h, w, color);
}

template <int C, typename T>
inline void resize_nearest_py(
    std::conditional_t<C == 1, MutableAlpha<T>, MutableImage<T>> dst,
    std::conditional_t<C == 1, ConstAlpha<T>, ConstImage<T>> src
) {
  resize_nearest_buffer<C>(
      dst.data(),
      src.data(),
      static_cast<int>(src.shape(0)),
      static_cast<int>(src.shape(1)),
      static_cast<int>(dst.shape(0)),
      static_cast<int>(dst.shape(1)));
}

template <typename T>
inline void bind_typed(nb::module_ &m, const char *estimate_name) {
  m.def(
      estimate_name,
      &estimate_multilevel<T>,
      nb::arg("foreground_out"),
      nb::arg("background_out"),
      nb::arg("input_image"),
      nb::arg("input_alpha"),
      nb::arg("regularization"),
      nb::arg("gradient_weight"),
      nb::arg("n_small_iterations"),
      nb::arg("n_big_iterations"),
      nb::arg("small_size"));
  m.def(
      "_build_level_coefficients",
      &build_level_coefficients_py<T>,
      nb::arg("alpha"),
      nb::arg("regularization"),
      nb::arg("gradient_weight"),
      nb::arg("coeffs_out"));
  m.def(
      "_red_black_half_step",
      &red_black_half_step_py<T>,
      nb::arg("foreground"),
      nb::arg("background"),
      nb::arg("image"),
      nb::arg("alpha"),
      nb::arg("coeffs"),
      nb::arg("color"));
  m.def(
      "_resize_nearest_rgb",
      &resize_nearest_py<kChannels, T>,
      nb::arg("dst"),
      nb::arg("src"));
  m.def(
      "_resize_nearest_scalar",
      &resize_nearest_py<1, T>,
      nb::arg("dst"),
      nb::arg("src"));
}

}  // namespace detail

NB_MODULE(_cpu_impl, m) {
  detail::bind_typed<float>(m, "estimate_multilevel_f32");
  detail::bind_typed<double>(m, "estimate_multilevel_f64");
  m.def(
      "_build_multilevel_shapes_flat",
      &build_multilevel_shapes_flat,
      nb::arg("height"),
      nb::arg("width"),
      nb::arg("small_size"),
      nb::arg("n_small_iterations"),
      nb::arg("n_big_iterations"));
}
