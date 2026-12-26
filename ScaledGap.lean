module

public import ScaledBox

/-!
# The Born gap in sheared box coordinates

Changing coordinates in both the linear and quadratic terms gives a uniform
bound for the quadratic term. The slope constraint controls the horizontal
coefficient even when the box has very different horizontal and vertical radii.
-/

@[expose] public section
noncomputable section

namespace Projective.Chart

open Project Shift

variable {K : Type} [RCLike K] {e : Frame} {x s t : Site K} {r u w d : ℝ} {o : Flag K}

private theorem scaled_linear (o : Flag K) (hu : 0 < u) (hr : 0 < r) (P Q : K) :
    P * (a e t - a e s) + Q * (b e t - b e s) =
      (u : K) * (P + Q * o.c) * (Y e o u t - Y e o u s) +
      (r : K) * Q * (Z e o r t - Z e o r s) := by
  have hy : (u : K) * (Y e o u t - Y e o u s) = a e t - a e s := by
    rw [Y, Y, ← sub_div, mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr hu.ne'),
      sub_sub_sub_cancel_right]
  have hz : (r : K) * (Z e o r t - Z e o r s) =
      b e t - o.c * a e t - (b e s - o.c * a e s) := by
    rw [Z, Z, ← sub_div, mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr hr.ne'),
      sub_sub_sub_cancel_right]
  calc
    _ = (P + Q * o.c) * ((u : K) * (Y e o u t - Y e o u s)) +
        Q * ((r : K) * (Z e o r t - Z e o r s)) := by rw [hy, hz]; ring
    _ = _ := by ring

private theorem scaled_quadratic {P Q : K} (y z : K) (hp : ‖P‖ ≤ r) (hq : ‖Q‖ ≤ r) :
    ‖P * y + Q * z‖ ^ 2 ≤ 2 * r ^ 2 * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  calc
    _ ≤ (r * ‖y‖ + r * ‖z‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply norm_add_le_of_le
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    _ ≤ 2 * ((r * ‖y‖) ^ 2 + (r * ‖z‖) ^ 2) := add_sq_le
    _ = _ := by ring

private theorem scale_inequality {l q : ℝ} (hr : 0 < r)
    (h : d ^ 2 ≤ 2 * l + 2 * r ^ 2 * q) :
    (d / r) ^ 2 - 10 * q ≤ 10 / r ^ 2 * l := by
  apply (mul_le_mul_iff_of_pos_right (pow_pos hr 2)).mp
  rw [div_pow, div_mul_eq_mul_div, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne'),
    div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  linarith only [sq_nonneg d, h]

theorem scaled_gap (h : Small e r x s) (ht : InChart e t) (hr : 0 < r)
    (hu : 0 < u) (huw : u * w = r) (hb : InBox o u w r (flag e x s))
    (hg : born x s + d ^ 2 < born x t) :
    (d / r) ^ 2 - 10 * (‖Y e o u t - Y e o u s‖ ^ 2 + ‖Z e o r t - Z e o r s‖ ^ 2) ≤
      RCLike.re (((10 / r ^ 2 : ℝ) : K) * G e o u x s * (Y e o u t - Y e o u s) +
        ((10 / r ^ 2 : ℝ) : K) * L e r x s * (Z e o r t - Z e o r s)) := by
  rw [mul_assoc _ (G e o u x s), mul_assoc _ (L e r x s), ← mul_add, RCLike.re_ofReal_mul]
  apply scale_inequality hr
  have hgap := cost_gap h.site ht hg
  rw [scaled_linear o hu hr (U e x s), scaled_linear o hu hr (A e x)] at hgap
  refine (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans (hgap.trans ?_)
  exact add_le_add le_rfl (scaled_quadratic _ _ (tangent h hu huw hb)
    (by rw [norm_mul, RCLike.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le (norm_B_le e x)))

end Projective.Chart
