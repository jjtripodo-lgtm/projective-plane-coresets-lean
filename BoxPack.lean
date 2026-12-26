module

public import ScaledGap
public import Gbound
public import PairPack

@[expose] public section
noncomputable section
namespace Projective.Chart
open Project Shift
open scoped ComplexConjugate

variable {K : Type} [RCLike K] {e : Frame} {x s : Site K} {r : ℝ}

theorem bound_L (h : Small e r x s) (hr : 0 < r) (hr' : r ≤ 1/100) :
    r^2 / 10 ≤ ‖L e r x s‖ ∧ ‖L e r x s‖ ≤ 32 * r^2 := by
  have h1 : r * (1/5) ≤ ‖conj (H e x s) * B e x‖ ∧
      ‖conj (H e x s) * B e x‖ ≤ 4 * r := by
    rw [norm_mul, RCLike.norm_conj]
    exact ⟨mul_le_mul (h.low.trans (amp_le_norm_H x h.site)) h.vertical (by norm_num)
      (norm_nonneg _), (mul_le_of_le_one_right (norm_nonneg _) (norm_B_le e x)).trans
      (by linarith only [norm_H_le x h.site, h.high])⟩
  have h2 : ‖((amp x s ^ 2 : ℝ) : K) * conj (b e s)‖ ≤ (2*r)^2 := by
    rw [norm_mul, RCLike.norm_of_nonneg (sq_nonneg _), RCLike.norm_conj]
    exact (mul_le_of_le_one_right (sq_nonneg _) (norm_b_le h.site)).trans
      (pow_le_pow_left₀ (Nets.amp_nonneg _ _) h.high.le _)
  have hlo : r / 10 ≤ ‖V e x s‖ := by
    unfold V
    apply le_trans _ (norm_sub_norm_le _ _)
    nlinarith only [h1.1, h2, hr, mul_le_mul_of_nonneg_right hr' hr.le]
  have hhi : ‖V e x s‖ ≤ 32 * r := by
    unfold V
    apply le_trans (norm_sub_le _ _) _
    nlinarith only [h1.2, h2, hr, mul_le_mul_of_nonneg_right hr' hr.le]
  rw [L, norm_mul, RCLike.norm_of_nonneg hr.le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hlo hr.le,
    mul_le_mul_of_nonneg_left hhi hr.le]

/-- A single packing constant works for every aspect ratio and every band. -/
theorem pack_boxes {n : ℕ} (hp : PairPack K n) :
    ∃ P : ℝ, 0 < P ∧ ∀ (ι : Type) [Fintype ι] (s x : ι → Site K)
      (e : Frame) (d r : ℝ), 0 < d → d ≤ r → r ≤ 1 / 100 →
      (∀ i, Small e r (x i) (s i)) →
      (∀ i j, i ≠ j → born (x i) (s i) + d ^ 2 < born (x i) (s j)) →
      ∀ (o : Flag K) (u w : ℝ), 0 < u → 0 < w → u ≤ 1 → w ≤ 1 → u*w = r →
      ((occupants (fun i => flag e (x i) (s i)) o u w r).card : ℝ) ≤ P * (1 / (d/r)) ^ n := by
  classical
  obtain ⟨P, hP, count⟩ := hp 1 320 10
  refine ⟨P, hP, ?_⟩
  intro ι _ s x e d r hd hdr hr' h hg o u w hu _ hu' hw' huw
  let I := occupants (fun i => flag e (x i) (s i)) o u w r
  have hb (i : I) : InBox o u w r (flag e (x i) (s i)) := (Finset.mem_filter.mp i.property).2
  have hr := hd.trans_le hdr
  let c := 10 / r^2
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c * r^2 = 10 := div_mul_cancel₀ _ (by positivity)
  have normed (v : K) (hv : ‖v‖ ≤ 32 * r^2) : ‖(c : K) * v‖ ≤ 320 := by
    rw [norm_mul, RCLike.norm_of_nonneg hc]
    linarith only [he, mul_le_mul_of_nonneg_left hv hc]
  rw [← Fintype.card_coe I]
  refine count I (fun i => Y e o u (s i)) (fun i => Z e o r (s i))
    (fun i => (c : K) * G e o u (x i) (s i)) (fun i => (c : K) * L e r (x i) (s i))
    (d/r) (div_pos hd hr) ((div_le_one hr).mpr hdr) (fun i => coords hu hr (hb i)) ?_ ?_ ?_
  · intro i
    exact ⟨normed _ (bound_G (h i) hr hu hu' hw' huw (hb i)),
      normed _ (bound_L (h i) hr hr').2⟩
  · intro i
    have hl : 1 ≤ ‖(c : K) * L e r (x i) (s i)‖ := by
      rw [norm_mul, RCLike.norm_of_nonneg hc]
      linarith only [he, mul_le_mul_of_nonneg_left (bound_L (h i) hr hr').1 hc]
    exact (one_le_pow₀ hl).trans (le_add_of_nonneg_left (sq_nonneg _))
  · intro i j hij
    exact scaled_gap (h i) (h j).site hr hu huw (hb i)
      (hg i j (fun hh => hij (Subtype.ext hh)))

end Projective.Chart
