module

public import CM
public import Shift

/-!
# Normalization of the CM flags

The chosen sign of the covector makes its evaluation equal the scaled CM
residual. Its norm is at least one and strictly less than two.
-/

@[expose] public section
noncomputable section

namespace Projective.CM

open scoped ComplexConjugate

/-- The vertical gap before making the covector unit length. -/
def scaleGap (M : ℝ) (d : ℕ) : ℝ := 1 / (4 ^ (d - 1) * M ^ (2 * d))

theorem scaleGap_pos {M : ℝ} (hM : 0 < M) (d : ℕ) : 0 < scaleGap M d :=
  div_pos one_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos hM _))

theorem scaleGap_sq (M : ℝ) (d : ℕ) :
    scaleGap M d ^ 2 = 1 / (16 ^ (d - 1) * M ^ (4 * d)) := by
  unfold scaleGap
  rw [div_pow, one_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (d - 1) 2,
    pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num, show 2 * d * 2 = 4 * d by omega]

/-- The raw line has slope conj y / M and passes through the rescaled point. -/
def raw (M : ℝ) (y a : ℂ) : Shift.NormalFlag ℂ :=
  ⟨y / (M : ℂ), height conj y a / (M : ℂ) ^ 2, conj y / (M : ℂ), -1⟩

theorem raw_eval (M : ℝ) (y a z b : ℂ) :
    Shift.evaluate (raw M y a) (raw M z b) = scaledResidual M y a z b := by
  simp only [Shift.evaluate, raw, scaledResidual]
  ring

theorem raw_box {M : ℝ} (hM : 0 < M) {y a : ℂ}
    (hy : Complex.normSq y ≤ M ^ 2) (ha : Complex.normSq a ≤ M ^ 4) :
    ‖(raw M y a).x‖ ≤ 1 ∧ ‖(raw M y a).y‖ ≤ 1 := by
  have hh := height_bound hy ha
  rw [Complex.normSq_eq_norm_sq] at hy hh
  constructor
  · change ‖y / (M : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_of_nonneg hM.le, div_le_iff₀ hM, one_mul]
    exact le_of_sq_le_sq hy hM.le
  · change ‖height conj y a / (M : ℂ) ^ 2‖ ≤ 1
    rw [norm_div, norm_pow, Complex.norm_of_nonneg hM.le, div_le_iff₀ (pow_pos hM _), one_mul]
    apply le_of_sq_le_sq _ (sq_nonneg M)
    rw [← pow_mul]
    exact hh

theorem raw_length {M : ℝ} (hM : 0 < M) {y : ℂ} (a : ℂ)
    (hy : Complex.normSq y ≤ M ^ 2) :
    0 < Shift.length (raw M y a) ∧ Shift.length (raw M y a) < 2 := by
  have hA : ‖conj y / (M : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hM.le, div_le_iff₀ hM, one_mul]
    exact le_of_sq_le_sq ((Complex.sq_norm y).trans_le hy) hM.le
  change 0 < √(‖conj y / (M : ℂ)‖ ^ 2 + ‖(-1 : ℂ)‖ ^ 2) ∧
    √(‖conj y / (M : ℂ)‖ ^ 2 + ‖(-1 : ℂ)‖ ^ 2) < 2
  rw [norm_neg, norm_one, one_pow]
  have h₀ := norm_nonneg (conj y / (M : ℂ))
  have hpos := add_pos_of_nonneg_of_pos (sq_nonneg (‖conj y / (M : ℂ)‖)) one_pos
  exact ⟨Real.sqrt_pos.mpr hpos, by
    nlinarith only [Real.sq_sqrt hpos.le, pow_le_pow_left₀ h₀ hA 2]⟩

theorem norm_eval_normalize (p q : Shift.NormalFlag ℂ) :
    ‖Shift.evaluate (Shift.normalize p) (Shift.normalize q)‖ =
      ‖Shift.evaluate p q‖ / Shift.length p := by
  simp only [Shift.evaluate, Shift.normalize, div_mul_eq_mul_div, ← add_div, norm_div,
    RCLike.norm_of_nonneg (show 0 ≤ Shift.length p from Real.sqrt_nonneg _)]

/-- Dividing the normal by its length yields a strict gap of half the
guaranteed vertical gap. -/
theorem normal_gap {M : ℝ} (hM : 0 < M) {d : ℕ} {y a z b : ℂ}
    (hy : Complex.normSq y ≤ M ^ 2)
    (hg : 1 / (16 ^ (d - 1) * M ^ (4 * d)) ≤ Complex.normSq (scaledResidual M y a z b)) :
    scaleGap M d / 2 <
      ‖Shift.evaluate (Shift.normalize (raw M y a)) (Shift.normalize (raw M z b))‖ := by
  have hl := raw_length hM a hy
  rw [norm_eval_normalize, raw_eval, lt_div_iff₀ hl.1]
  rw [← scaleGap_sq, Complex.normSq_eq_norm_sq] at hg
  have hge := le_of_sq_le_sq hg (norm_nonneg _)
  have hlt := mul_lt_mul_of_pos_left hl.2 (scaleGap_pos hM d)
  linarith only [hge, hlt]

variable {E ι α : Type*} [Field E] [Fintype ι]

/-- Any injectively indexed family of bounded even parameters of common trace
gives an equally large family of unit flags. The norm integrality input is a
property of the ambient subring. No counting hypothesis is imposed. -/
theorem unit_family (bar : E → E) (σ : ι → E →+* ℂ) (j : ι)
    (hbar : ∀ i x, σ i (bar x) = conj (σ i x))
    (O : Subring E) (hO : ∀ x ∈ O, bar x ∈ O)
    (hN : ∀ x ∈ O, ∃ m : ℕ, ∏ i, Complex.normSq (σ i x) = (m : ℝ))
    (y a : α → E) (hinj : Function.Injective (fun k => (y k, a k)))
    (ey : ∀ k, Twice O (y k)) (ea : ∀ k, Twice O (a k))
    (htr : ∀ k l, ∑ i, (σ i (a k)).re = ∑ i, (σ i (a l)).re)
    {M : ℝ} (hM : 0 < M)
    (hy : ∀ k i, Complex.normSq (σ i (y k)) ≤ M ^ 2)
    (ha : ∀ k i, Complex.normSq (σ i (a k)) ≤ M ^ 4) :
    Shift.UnitFamily (fun k => Shift.normalize (raw M (σ j (y k)) (σ j (a k))))
      (scaleGap M (Fintype.card ι) / 2) := by
  constructor
  · intro k
    apply Shift.normalize_unit
    right
    exact neg_ne_zero.mpr one_ne_zero
  · intro k
    exact raw_box hM (hy k j) (ha k j)
  · intro k l hkl
    have hd : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
    have hne : (y k, a k) ≠ (y l, a l) := fun h => hkl (hinj h)
    have h := order_bound bar σ j hbar O hO hN (ey k) (ea k) (ey l) (ea l)
      (htr k l) hne hM (hy k) (ha k) (hy l) (ha l)
    rw [map_residual bar (σ j) (hbar j)] at h
    exact normal_gap hM (hy k j) (scaled_gap _ hd h)

#print axioms scaleGap_sq
#print axioms raw_box
#print axioms normal_gap
#print axioms unit_family

end Projective.CM
