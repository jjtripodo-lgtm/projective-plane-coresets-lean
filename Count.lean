module

public import CMFlags
public import Lower

/-!
# From a CM order and an equal-trace count to the complex lower exponent

The arithmetic input at degree d consists of one conjugation-stable subring
with integral norm products and bounded even parameters of equal trace.
Both the count constant and the starting scale may depend on d. We choose
the degree before the scale, and allow the box parameter M to be real.
-/

@[expose] public section
noncomputable section

namespace Projective.CM

open scoped ComplexConjugate

/-- Arithmetic hypotheses for one degree. The d complex embeddings represent
the conjugate pairs. There is no geometric separation condition in this input. -/
def CountAtDegree (d : ℕ) : Prop :=
  ∃ (E : Type) (_inst : Field E) (bar : E → E) (σ : Fin d → E →+* ℂ) (O : Subring E),
    (∀ i x, σ i (bar x) = conj (σ i x)) ∧
    (∀ x ∈ O, bar x ∈ O) ∧
    (∀ x ∈ O, ∃ m : ℕ, ∏ i, Complex.normSq (σ i x) = (m : ℝ)) ∧
    ∃ c M₀ : ℝ, 0 < c ∧ 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∃ (n : ℕ) (y a : Fin n → E), Function.Injective (fun k => (y k, a k)) ∧
        (∀ k, Twice O (y k)) ∧ (∀ k, Twice O (a k)) ∧
        (∀ k l, ∑ i, (σ i (a k)).re = ∑ i, (σ i (a l)).re) ∧
        (∀ k i, Complex.normSq (σ i (y k)) ≤ M ^ 2) ∧
        (∀ k i, Complex.normSq (σ i (a k)) ≤ M ^ 4) ∧
        c * M ^ (6 * d - 2) ≤ (n : ℝ)

/-- Degrees need only be unbounded. -/
def UnboundedCounts : Prop := ∀ N : ℕ, ∃ d : ℕ, N < d ∧ CountAtDegree d

/-- The CM construction keeps the parameter count at its explicit gap. -/
theorem CountAtDegree.flags {d : ℕ} (h : CountAtDegree d) (hd : 0 < d) :
    ∃ c M₀ : ℝ, 0 < c ∧ 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∃ (n : ℕ) (z : Fin n → Shift.NormalFlag ℂ),
        Shift.UnitFamily z (scaleGap M d / 2) ∧ c * M ^ (6 * d - 2) ≤ (n : ℝ) := by
  obtain ⟨E, inst, bar, σ, O, hbar, hO, hN, c, M₀, hc, hM₀, hcount⟩ := h
  refine ⟨c, M₀, hc, hM₀, ?_⟩
  intro M hM
  obtain ⟨n, y, a, hinj, ey, ea, htr, hy, ha, hn⟩ := hcount M hM
  have hf := unit_family bar σ ⟨0, hd⟩ hbar O hO hN y a hinj ey ea htr
    (lt_of_lt_of_le hM₀ hM) hy ha
  rw [Fintype.card_fin] at hf
  exact ⟨n, _, hf, hn⟩

/-- The spare power of M absorbs the constants. This also covers η ≥ 3. -/
theorem count_power {M C c η : ℝ} {d : ℕ}
    (hd : 0 < d) (hη : 2 < d * η)
    (hC : 0 < C) (hc : 0 < c) (hM : 1 ≤ M) (hlarge : C ^ (3 - η) / c ≤ M) :
    (C * M ^ (2 * d)) ^ (3 - η) ≤ c * M ^ (6 * d - 2) := by
  have hM' := lt_of_lt_of_le zero_lt_one hM
  have he : 1 + ((2 * d : ℕ) : ℝ) * (3 - η) ≤ ((6 * d - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 2 ≤ 6 * d by omega)]
    push_cast
    linarith only [hη]
  have hfac : C ^ (3 - η) ≤ c * M := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hlarge
  calc
    _ = C ^ (3 - η) * (M ^ (2 * d)) ^ (3 - η) :=
      Real.mul_rpow hC.le (pow_nonneg hM'.le _)
    _ ≤ c * M * (M ^ (2 * d)) ^ (3 - η) :=
      mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (pow_nonneg hM'.le _) _)
    _ = c * M ^ (1 + ((2 * d : ℕ) : ℝ) * (3 - η)) := by
      rw [Real.rpow_add hM', Real.rpow_one, Real.rpow_natCast_mul hM'.le, mul_assoc]
    _ ≤ c * M ^ ((6 * d - 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM he) hc.le
    _ = _ := by rw [Real.rpow_natCast]

/-- Exact scale selection for every sufficiently small positive δ. -/
theorem choose_parameter {d : ℕ} (hd : 0 < d) {C L δ : ℝ} (hC : 0 < C)
    (hδ : 0 < δ) (hsmall : δ < 1 / (C * L ^ (2 * d))) :
    ∃ M : ℝ, L < M ∧ 1 / δ = C * M ^ (2 * d) := by
  let x := (1 / δ) / C
  have hx : 0 < x := div_pos (one_div_pos.mpr hδ) hC
  let M := x ^ (((2 * d : ℕ) : ℝ)⁻¹)
  have hM : 0 < M := Real.rpow_pos_of_pos hx _
  have hpow : M ^ (2 * d) = x := Real.rpow_inv_natCast_pow hx.le (by omega)
  have hinv := one_div_lt_one_div_of_lt hδ hsmall
  rw [one_div_one_div] at hinv
  refine ⟨M, ?_, ?_⟩
  · by_contra! hle
    have hp := pow_le_pow_left₀ hM.le hle (2 * d)
    rw [hpow] at hp
    have hlt : L ^ (2 * d) < x := (lt_div_iff₀ hC).mpr ((mul_comm _ _).trans_lt hinv)
    exact (not_lt_of_ge hp) hlt
  · rw [hpow]
    exact (mul_div_cancel₀ _ hC.ne').symm

/-- The degree is chosen once for each exponent slack. The lattice estimate
is then used at every real parameter above a fixed threshold in that degree. -/
theorem UnboundedCounts.flagLower (h : UnboundedCounts) : FlagLower ℂ 3 := by
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
  obtain ⟨d, hNd, hdcount⟩ := h N
  have hd : 0 < d := by omega
  have hηd : 2 < d * η := (div_lt_iff₀ hη).mp (hN.trans (Nat.cast_lt.mpr hNd))
  obtain ⟨c, M₀, hc, hM₀, hflags⟩ := hdcount.flags hd
  let C := 2 * (4 : ℝ) ^ (d - 1)
  have hC : 0 < C := mul_pos zero_lt_two (pow_pos (by norm_num) _)
  let L := max M₀ (max 1 (C ^ (3 - η) / c))
  have hL : 0 < L := lt_of_lt_of_le hM₀ (le_max_left _ _)
  refine ⟨1 / (C * L ^ (2 * d)), one_div_pos.mpr (mul_pos hC (pow_pos hL _)), ?_⟩
  intro δ hδ hsmall
  obtain ⟨M, hM, hscale⟩ := choose_parameter hd hC hδ hsmall
  obtain ⟨h₀, hr⟩ := max_le_iff.mp hM.le
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hr
  obtain ⟨n, z, hz, hn⟩ := hflags M h₀
  have hgap : scaleGap M d / 2 = δ := by
    rw [scaleGap, div_div, mul_comm _ (2 : ℝ), ← mul_assoc,
      show 2 * (4 : ℝ) ^ (d - 1) = C from rfl, ← hscale, one_div_one_div]
  rw [hgap] at hz
  refine ⟨n, z, hz, ?_⟩
  rw [hscale]
  exact (count_power hd hηd hC hc h₁ h₂).trans hn

#print axioms CountAtDegree.flags
#print axioms count_power
#print axioms choose_parameter
#print axioms UnboundedCounts.flagLower

end Projective.CM
