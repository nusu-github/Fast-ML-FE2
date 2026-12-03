# Paper Summary

A condensed mathematical overview of Germer et al.,
"Fast Multi-Level Foreground Estimation" (ICPR 2020,
[arXiv:2006.14970](https://arxiv.org/abs/2006.14970),
[DOI:10.1109/ICPR48806.2021.9412408](https://doi.org/10.1109/ICPR48806.2021.9412408)),
mapped directly to the 10-module **Fast-ML-FE2** Lean 4 formalization (exact real theory +
IEEE 754 floating-point verification).

---

## 1. Problem Statement

Given an observed color image $I$ and an alpha matte $\alpha \in [0, 1]$, recover foreground $F$
and background $B$ satisfying the **compositing equation**:

$$I = \alpha F + (1 - \alpha) B$$

A naive composite $I^{\text{new}} = \alpha I + (1 - \alpha) B^{\text{new}}$ bleeds the original
background through semi-transparent pixels ($0 < \alpha < 1$).

> **Lean:** [`FastMLFE2/LocalEquation.lean`](../FastMLFE2/LocalEquation.lean) defines
> `compose α F B = α * F + (1 - α) * B` and algebraic difference identities (`compose_sub`),
> with `abs_compose_sub_le` in [`FastMLFE2/MeanResidual.lean`](../FastMLFE2/MeanResidual.lean).

## 2. Per-Pixel Local Cost Function

Instead of solving Levin et al.'s $2n \times 2n$ global sparse system, Germer et al. minimize a
**per-pixel local quadratic cost** over four-connected neighbors $j \in N_i$:

$$\mathcal{L}_{\text{local}}(F_i^c, B_i^c) = (\alpha_i F_i^c + (1 - \alpha_i) B_i^c - I_i^c)^2 + \sum_{j \in N_i} w_j \left[(F_i^c - F_j^c)^2 + (B_i^c - B_j^c)^2\right] + \lambda_a \left[(F_i^c - F_i^0)^2 + (B_i^c - B_i^0)^2\right]$$

where $w_j = \varepsilon_r + \omega |\alpha_i - \alpha_j| > 0$ ($\varepsilon_r > 0$, $\omega \ge 0$),
and $\lambda_a \ge 0$ is an optional anchor weight ($\lambda_a = 0$ recovers the paper's unanchored
objective).

> **Lean:** [`FastMLFE2/LocalEquation.lean`](../FastMLFE2/LocalEquation.lean) defines
> `LocalContext`, `localCost`, `normalMatrix`, `rhs`, `SolvesNormalEquation`, and
> `IsCostStationary` (via genuine `HasDerivAt`), and proves:
> - `isCostStationary_iff_solvesNormalEquation`
> - `closedFormSolution_solvesNormalEquation` and `solvesNormalEquation_unique`
> - `closedFormSolution_strict_global_minimizer`
> - [`FastMLFE2/Grid.lean`](../FastMLFE2/Grid.lean) proves R/G/B channel independence and
>   iteration invariance via `SameWeightData`

## 3. Normal Matrix, Rank-1 Conditioning, and Sherman-Morrison Form

With total effective weight $s = \sum_{j \in N_i} w_j + \lambda_a > 0$ and
$u = [\alpha_i,\; 1 - \alpha_i]^T$, the $2 \times 2$ normal matrix is a rank-1 update of $s I_2$:

$$M = s I_2 + u u^T = \begin{bmatrix} \alpha_i^2 + s & \alpha_i (1 - \alpha_i) \\ \alpha_i (1 - \alpha_i) & (1 - \alpha_i)^2 + s \end{bmatrix}$$

Its exact eigenvalues are $s$ and $s + q(\alpha_i)$ where
$q(\alpha) = \alpha^2 + (1 - \alpha)^2 \in [1/2, 1]$, giving determinant
$\det(M) = s (s + q(\alpha_i)) > 0$ and Euclidean condition number:

$$\kappa_2(M) = 1 + \frac{q(\alpha_i)}{s} \xrightarrow{s \to 0^+} \infty$$

### Mean-Residual (Sherman-Morrison) Reformulation

Let $\bar{F}, \bar{B}$ be the $w$-weighted neighbor (and anchor) means, and define the
**factored compositing residual**:

$$r = \alpha_i (I_i - \bar{F}) + (1 - \alpha_i)(I_i - \bar{B}) = I_i - \bigl(\alpha_i \bar{F} + (1 - \alpha_i)\bar{B}\bigr)$$

Applying the Sherman-Morrison identity to $(s I_2 + u u^T)^{-1}$ eliminates the $s$-division
entirely:

$$F^* = \bar{F} + \frac{\alpha_i}{s + q(\alpha_i)} r, \qquad B^* = \bar{B} + \frac{1 - \alpha_i}{s + q(\alpha_i)} r$$

Because $s + q(\alpha_i) \ge 1/2$ for all $\alpha_i \in [0, 1]$ and $s > 0$, this form is
**uniformly well-conditioned as $s \to 0^+$** — exposing the $\kappa_2(M) \to \infty$ blowup as
an artifact of explicitly inverting $M$ by Cramer's rule.

> **Lean:**
> - [`FastMLFE2/LocalEquation.lean`](../FastMLFE2/LocalEquation.lean): `det_normalMatrix_eq`,
>   `det_normalMatrix_pos`.
> - [`FastMLFE2/MeanResidual.lean`](../FastMLFE2/MeanResidual.lean):
>   `conditionNumber_eq`, `closedFormSolution_eq_meanResidualSolution`,
>   `meanResidual_eq_factored` (constant-field preservation $r = 0$),
>   `abs_closedForm_sub_mean_le`, `compositingResidual_closedForm`,
>   `nearBinary_low_proxy_error`, and `nearBinary_high_proxy_error`.

## 4. Clamping, Iteration, Grid Geometry, and Multilevel Pyramid

1. **Clamping & Box Bounds** ([`FastMLFE2/Clamping.lean`](../FastMLFE2/Clamping.lean)):
   Clamping $F, B$ to $[0, 1]$ inside each iteration is non-expansive (`clamp01_nonexpansive`) and
   differs strictly from end-only clamping (`clampPlacement_inside_ne_end`); unanchored
   clamped fixed points are non-unique at $\alpha = 0$ (`unanchored_alpha_zero_fixedPoint_continuum`),
   whereas $\lambda_a > 0$ pins them uniquely (`anchored_alpha_zero_fixedPoint_iff`).
2. **Contraction & Binary $\alpha$** ([`FastMLFE2/MeanResidual.lean`](../FastMLFE2/MeanResidual.lean), [`FastMLFE2/Iteration.lean`](../FastMLFE2/Iteration.lean)):
   Binary $\alpha \in \{0, 1\}$ degenerates $M$ to diagonal (`normalMatrix_alpha_zero`,
   `normalMatrix_alpha_one`); local Jacobi contracts strictly with spectral radius
   $\rho < 1$ (`jacobiSpectralRadius_lt_one`, `jacobiStep_two_contraction`).
3. **2D Grid & Red-Black Gauss-Seidel** ([`FastMLFE2/Grid.lean`](../FastMLFE2/Grid.lean)):
   Models `Fin h × Fin w` clamped 4-neighbor stencils, proves checkerboard data-race freedom
   (`clampedNeighbor_opposite_color`), exact fixed-point equivalence between Red-Black
   Gauss-Seidel and simultaneous clamped Jacobi (`redBlackStep_fixedPoint_iff_clampedGridStep`),
   and the $k$-hop propagation radius theorem (`gridStep_iterate_eq_on`).
4. **Multilevel Schedule & Stability** ([`FastMLFE2/Multilevel.lean`](../FastMLFE2/Multilevel.lean)):
   Formalizes the coarse-to-fine pyramid schedule $w_l = \text{round}(\hat{w}^{l/n_l})$,
   nearest-neighbor transfer non-expansiveness (`gridSupDist_resize_le`), and **uniform-in-$\varepsilon_r$
   $5/4$-Lipschitz single-step stability** (`gridSupDist_clampedGridStep_le`).

## 5. IEEE 754 Floating-Point Verification

Naive IEEE 754 implementations of Germer et al.'s $2 \times 2$ Cramer formula fail catastrophically
across valid finite parameter ranges. The second pillar of **Fast-ML-FE2** formally proves both the
failure modes and the certified remedy:

- **Format & Rounding Model** ([`FastMLFE2/IEEE754/Model.lean`](../FastMLFE2/IEEE754/Model.lean)):
  Parametric IEEE 754 binary formats (`fp16`, `bf16`, `fp32`, `fp64`), exact rounding axioms
  including idempotence and subnormal safety, and convex-hull-preserving `flFma_lerp_convex_hull`.
- **Six Machine-Checked Pathologies** ([`FastMLFE2/IEEE754/Pathologies.lean`](../FastMLFE2/IEEE754/Pathologies.lean)):
  1. Quadratic overflow $s^2 > \Omega$ in Cramer's determinant (`cramer_diag_mul_overflow`)
  2. Determinant absorption $\mathrm{fl}(s + \alpha^2) = \alpha^2 \implies \det = 0$ (`cramer_absorption_zero_det`)
  3. Cramer $O(1 / \varepsilon_r)$ cancellation blowup as $s \to 0^+$ (`cramerDetCancelCond_eq`)
  4. Subnormal weight reciprocal overflow $1 / W > \Omega$ (`unscaled_inv_weight_overflow`)
  5. Unscaled weight-sum overflow (`unscaled_weight_sum_overflow`)
  6. Constant-field drift from unfactored $I - (\alpha \bar{F} + (1-\alpha)\bar{B})$ when
     $\alpha + \mathrm{fl}(1 - \alpha) \ne 1$ (`unfactored_residual_const_drift`)
- **Certified Safe Solver** ([`FastMLFE2/IEEE754/SafeSolver.lean`](../FastMLFE2/IEEE754/SafeSolver.lean)):
  Max-scaled signed-ratio 3-lerp tree (`flLerpTree4`) + factored residual (`flFactoredResidual`) +
  dual-regime Sherman-Morrison gains (`flGains`). Proves zero overflow/NaN, exact constant-field
  preservation (`flSafeStep_const`), strict convex-hull containment (`flLerpTree4_convex_hull`),
  **uniform-in-$\varepsilon_r$ $O(u)$ single-step forward error** (`flSafeStep_end_to_end_error`),
  and multi-iteration / pyramid error transfer (`grid_multi_iter_ieee754_error`,
  `pyramid_transfer_and_solve_ieee754_error`).
