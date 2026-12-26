module

public import ScaledBox

/-!
# Horizontal coefficient in a sheared box

The displacement along the central slope nearly annihilates the affine
covector. Its contribution and the correction from normalization are both
quadratic in the amplitude scale.
-/

@[expose] public section
namespace Projective.Chart

open scoped ComplexConjugate

theorem bound_G {K : Type} [RCLike K] {e : Project.Frame} {x s : Site K}
    {r u w : ℝ} {o : Shift.Flag K} (h : Small e r x s) (hr : 0 < r) (hu : 0 < u)
    (hu' : u ≤ 1) (hw' : w ≤ 1) (huw : u * w = r)
    (hb : Shift.InBox o u w r (flag e x s)) : ‖G e o u x s‖ ≤ 32 * r ^ 2 := by
  have hc : ‖o.c‖ ≤ 6 := by
    have ht := norm_sub_norm_le o.c (flag e x s).c
    rw [norm_sub_rev] at ht
    linarith only [ht, h.slope, hb.2.1, hw']
  have hs : ‖(u : K) * (conj (a e s) + conj (b e s) * o.c)‖ ≤ 7 := by
    rw [norm_mul, RCLike.norm_of_nonneg hu.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) hu').trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    linarith only [norm_a_le h.site, hc, mul_le_of_le_one_left (norm_nonneg o.c) (norm_b_le h.site)]
  have he : G e o u x s =
      conj (H e x s) * ((u : K) * (A e x + B e x * o.c)) -
        ((amp x s ^ 2 : ℝ) : K) * ((u : K) * (conj (a e s) + conj (b e s) * o.c)) := by
    unfold G U V
    ring
  have hh : ‖H e x s‖ ≤ 4 * r := by linarith only [norm_H_le x h.site, h.high]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul ((amp x s ^ 2 : ℝ) : K), RCLike.norm_conj,
    RCLike.norm_of_nonneg (sq_nonneg _)]
  have h₁ := mul_le_mul hh (tangent h hu huw hb) (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (Nets.amp_nonneg x s) h.high.le 2) hs
    (norm_nonneg _) (sq_nonneg _)
  linarith only [h₁, h₂]

end Projective.Chart
