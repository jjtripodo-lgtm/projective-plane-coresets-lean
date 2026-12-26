module

public import ChartCost
public import PairPack

/-!
# Packing away from zero amplitude

For amplitude m, the transverse part of the unit query has length
q = √(1 - m²). The unit norm also bounds the quadratic error by q²
times the squared displacement. This allows us to divide the linear
part by q even as m approaches one.
-/

noncomputable section
namespace Projective

open Chart Nets

variable {K : Type} [RCLike K]

private theorem chart_cauchy (e : Project.Frame) (x : Site K) (u v : K) :
    ‖A e x * u + B e x * v‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hx : ‖A e x‖ ^ 2 + ‖B e x‖ ^ 2 + ‖D e x‖ ^ 2 = 1 := by
    simp only [A, B, D, RCLike.norm_conj]
    have h := x.property
    rw [← Equiv.sum_comp e (fun i => ‖x.val i‖ ^ 2), Fin.sum_univ_three] at h
    exact h
  have hab : ‖A e x‖ ^ 2 + ‖B e x‖ ^ 2 ≤ 1 := by
    linarith only [hx, sq_nonneg ‖D e x‖]
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A e x * u) (B e x * v)) 2
  rw [norm_mul, norm_mul] at ht
  have h := mul_le_of_le_one_left (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖)) hab
  linarith only [ht, h, sq_nonneg (‖A e x‖ * ‖v‖ - ‖B e x‖ * ‖u‖)]

private theorem rescale_gap {d m q c S T L : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (hsq : q ^ 2 = 1 - m ^ 2) (hc : c * q = 200)
    (hS : 0 ≤ S) (hT : T ≤ S) (h : d ^ 2 + m ^ 2 * S ≤ 2 * L + T) :
    d ^ 2 - 100 * S ≤ c * L := by
  have hg : d ^ 2 ≤ 2 * L + q ^ 2 * S := by
    rw [hsq]
    linarith only [h, hT]
  apply (mul_le_mul_iff_left₀ hq).mp
  rw [mul_right_comm c L, hc]
  have hs := mul_le_mul_of_nonneg_right (pow_le_of_le_one hq.le hq' (by decide : 2 ≠ 0)) hS
  linarith only [hg, hs, sq_nonneg d, mul_le_of_le_one_right (sq_nonneg d) hq']

/-- A strict Born gap above a fixed positive amplitude gives a packing in
one fewer real dimension than the chart. -/
public theorem away {n : ℕ} (hp : PairPack K n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (s x : ι → Site K) (e : Project.Frame)
      (d : ℝ), 0 < d → d ≤ 1 → (∀ i, Project.InChart e (s i)) →
      (∀ i, 1 / 100 ≤ amp (x i) (s i)) →
      (∀ i j, i ≠ j → born (x i) (s i) + d ^ 2 < born (x i) (s j)) →
      (Fintype.card ι : ℝ) ≤ C * (1 / d) ^ n := by
  obtain ⟨C, hC, hpack⟩ := hp 1 400 100
  refine ⟨max C 1, hC.trans_le (le_max_left _ _), ?_⟩
  intro ι _ s x e d hd hd' hs hm hgap
  rcases subsingleton_or_nontrivial ι with hι | hι
  · exact (Nat.cast_le_one.mpr (Fintype.card_le_one_iff_subsingleton.mpr hι)).trans
      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ ((one_le_div hd).mpr hd')))
  have hlt (i : ι) : 0 < 1 - amp (x i) (s i) ^ 2 := by
    obtain ⟨j, hj⟩ := exists_ne i
    have h := hgap i j hj.symm
    unfold born at h
    linarith only [h, sq_nonneg d, pow_le_pow_left₀ (amp_nonneg _ _) (amp_le_one (x i) (s j)) 2]
  let q (i : ι) := Real.sqrt (1 - amp (x i) (s i) ^ 2)
  let c (i : ι) := 200 / q i
  have hq (i : ι) : 0 < q i := Real.sqrt_pos.mpr (hlt i)
  have hq' (i : ι) : q i ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hsq (i : ι) : q i ^ 2 = 1 - amp (x i) (s i) ^ 2 := Real.sq_sqrt (hlt i).le
  have hc (i : ι) : c i * q i = 200 := div_mul_cancel₀ _ (hq i).ne'
  have hc' (i : ι) : 0 ≤ c i := div_nonneg (by norm_num) (hq i).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  refine hpack ι (fun i => a e (s i)) (fun i => b e (s i))
    (fun i => (c i : K) * U e (x i) (s i)) (fun i => (c i : K) * V e (x i) (s i))
    d hd hd' (fun i => ⟨norm_a_le (hs i), norm_b_le (hs i)⟩) ?_ ?_ ?_
  · intro i
    have bound (z : K) (hz : ‖z‖ ≤ 2 * q i) : ‖(c i : K) * z‖ ≤ 400 := by
      rw [norm_mul, RCLike.norm_of_nonneg (hc' i)]
      linarith only [mul_le_mul_of_nonneg_left hz (hc' i), hc i]
    exact ⟨bound _ (norm_U_le _ (hs i)), bound _ (norm_V_le _ (hs i))⟩
  · intro i
    rw [norm_mul, norm_mul, RCLike.norm_of_nonneg (hc' i), mul_pow, mul_pow, ← mul_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower_UV (x i) (hs i)) (sq_nonneg (c i)))
    rw [← hsq i, show c i ^ 2 * (amp (x i) (s i) ^ 2 * q i ^ 2 / 3) =
      amp (x i) (s i) ^ 2 * 200 ^ 2 / 3 by rw [← hc i]; ring]
    linarith only [pow_le_pow_left₀ (by norm_num) (hm i) 2]
  · intro i j hij
    rw [mul_assoc, mul_assoc, ← mul_add, RCLike.re_ofReal_mul]
    exact rescale_gap (hq i) (hq' i) (hsq i) (hc i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (chart_cauchy e (x i) _ _) (cost_gap (hs i) (hs j) (hgap i j hij))

end Projective
