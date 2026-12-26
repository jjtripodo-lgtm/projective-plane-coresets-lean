module

public import Shift
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transferring the exponent from shifted tests to separated flags

The analytic estimate is an explicit hypothesis. Only its bounded case with
one index per box and both residual constants equal to four is needed here.
-/

@[expose] public section

namespace Projective

/-- The quantitative estimate for the test data used in the flag reduction.
The constants and the small-scale threshold are uniform over the input lists. -/
def TestUpper (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r < r₀ →
    ∀ (ι : Type) [Fintype ι] (x : ι → Shift.Flag K) (d : ι → K),
      Shift.Bounded x → Shift.TestData x d r →
      (Fintype.card ι : ℝ) ≤ C * (1 / r) ^ (p + ζ)

/-- Uniform upper exponent for separated affine flags with unit normals. -/
def FlagUpper (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (n : ℕ) (z : Fin n → Shift.NormalFlag K), Shift.UnitFamily z δ →
      (n : ℝ) ≤ (1 / δ) ^ (p + η)

/-- A fixed positive factor costs at most an arbitrarily small extra exponent
below an explicit threshold. The initial exponent q may have either sign. -/
theorem absorb_factor {A a δ : ℝ} (q : ℝ) (hA : 0 < A) (ha : 0 < a)
    (hδ : 0 < δ) (hsmall : δ < 1 / (A ^ a⁻¹)) :
    A * (1 / δ) ^ q ≤ (1 / δ) ^ (q + a) := by
  have hinv := one_div_lt_one_div_of_lt hδ hsmall
  rw [one_div_one_div] at hinv
  have hbound := Real.rpow_le_rpow (Real.rpow_nonneg hA.le _) hinv.le ha.le
  rw [Real.rpow_inv_rpow hA.le ha.ne'] at hbound
  rw [Real.rpow_add (one_div_pos.mpr hδ), mul_comm A]
  exact mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (one_div_pos.mpr hδ).le _)

/-- The half selection costs two and the radius change costs eight to the
power p + η/2. The remaining η/2 absorbs both factors and the input constant. -/
theorem flag_upper_of_test_upper {K : Type*} [RCLike K] {p : ℝ}
    (h : TestUpper K p) : FlagUpper K p := by
  intro η hη
  have ha := half_pos hη
  obtain ⟨C, r₀, hC, hr₀, ht⟩ := h (η / 2) ha
  let A := 2 * C * (8 : ℝ) ^ (p + η / 2)
  have hA : 0 < A :=
    mul_pos (mul_pos zero_lt_two hC) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨min 8 (min (8 * r₀) (1 / (A ^ (η / 2)⁻¹))), ?_, ?_⟩
  · exact lt_min (by norm_num) (lt_min (mul_pos (by norm_num) hr₀)
      (one_div_pos.mpr (Real.rpow_pos_of_pos hA _)))
  intro δ hδ hcut n z hz
  obtain ⟨hsmall, hrest⟩ := lt_min_iff.mp hcut
  obtain ⟨hr, hscale⟩ := lt_min_iff.mp hrest
  obtain ⟨s, swap, hcard, hb, _, hdata⟩ := Shift.unit_family_to_test hδ hsmall hz
  rw [Fintype.card_fin] at hcard
  have ht' := ht (δ / 8) (by linarith) (by linarith) s _ _ hb hdata
  rw [Fintype.card_coe] at ht'
  calc
    (n : ℝ) ≤ ((2 * s.card : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = 2 * (s.card : ℝ) := by push_cast; rfl
    _ ≤ 2 * (C * (1 / (δ / 8)) ^ (p + η / 2)) :=
      mul_le_mul_of_nonneg_left ht' zero_le_two
    _ = A * (1 / δ) ^ (p + η / 2) := by
      have hratio : 1 / (δ / 8) = 8 * (1 / δ) := by
        rw [div_div_eq_mul_div, one_mul, mul_one_div]
      rw [hratio, Real.mul_rpow (by norm_num) (one_div_pos.mpr hδ).le]
      unfold A
      ring
    _ ≤ (1 / δ) ^ (p + η / 2 + η / 2) := absorb_factor _ hA ha hδ hscale
    _ = (1 / δ) ^ (p + η) := by rw [add_assoc, add_halves]

#print axioms Projective.absorb_factor
#print axioms Projective.flag_upper_of_test_upper

end Projective
