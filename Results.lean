module

public import RealLower
public import ComplexResults

/-!
# Main statements and exact proof boundary

The three numbered definitions are the numerical targets in the manuscript.
The proof of the equivalence below establishes exactly what remains to be
proved. It does not supply either of the two upper estimates.
-/

@[expose] public section
namespace Projective

theorem real_flags_lower : FlagLower ℝ (3 / 2) := RealLower.flagLower

theorem real_catalogue_lower :
    Lower (Keeps (@far ℝ _)) (3 / 2) ∧ Lower (Keeps (@amp ℝ _)) (3 / 2) ∧
    Lower (Keeps (@affine ℝ _)) (3 / 2) ∧ Lower (@KeepsZero ℝ _) (3 / 4) ∧
    Lower (Keeps (@born ℝ _)) (3 / 4) := by
  rw [show (3 : ℝ) / 4 = 3 / 2 / 2 by norm_num]
  exact ⟨(lower_linear real_flags_lower).2, (lower_linear real_flags_lower).1,
    affine_lower_of_flags real_flags_lower, lower_squared real_flags_lower⟩

/-- Theorem 1, for one field with proposed exponent p. -/
def Queries (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  Sharp (Keeps (@far K _)) p ∧ Sharp (Keeps (@amp K _)) p ∧ Sharp (Keeps (@affine K _)) p

/-- Theorem 7, for one field with proposed probability exponent q. -/
def Probability (K : Type*) [RCLike K] (q : ℝ) : Prop :=
  Sharp (@KeepsZero K _) q ∧ Sharp (Keeps (@born K _)) q

def Theorem1 : Prop := Queries ℝ (3 / ((2 : ℕ) : ℝ)) ∧ Queries ℂ 3

def Theorem2 : Prop := FlagExponent ℝ (3 / ((2 : ℕ) : ℝ)) ∧ FlagExponent ℂ 3

def Theorem7 : Prop := Probability ℝ (3 / 4) ∧ Probability ℂ (3 / ((2 : ℕ) : ℝ))

theorem queries_iff_flags (K : Type*) [RCLike K] (p : ℝ) :
    Queries K p ↔ FlagExponent K p := by
  exact ⟨fun h => (flags_iff_farthest K p).mpr h.1,
    fun h => ⟨(flags_iff_farthest K p).mp h, (flags_iff_amplitude K p).mp h,
      affine_of_flags K p h⟩⟩

theorem projective_equivalence : Theorem1 ↔ Theorem2 :=
  and_congr (queries_iff_flags _ _) (queries_iff_flags _ _)

theorem flags_reduction :
    Theorem2 ↔ FlagUpper ℝ (3 / 2) ∧ FlagUpper ℂ 3 :=
  ⟨fun h => ⟨h.1.1, h.2.1⟩,
    fun h => ⟨⟨h.1, real_flags_lower⟩, ⟨h.2, complex_flags_lower⟩⟩⟩

theorem probability_reduction : Theorem7 ↔
    Theorem2 ∧ PositiveBandBound ℝ (3 / 2) ∧ PositiveBandBound ℂ 3 := by
  unfold Theorem7 Probability Theorem2
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
  rw [show (3 : ℝ) / 4 = 3 / 2 / 2 by norm_num, ← flags_bands_iff_probability,
    ← flags_bands_iff_probability]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

/-- This sufficient condition uses the shifted-test version of Lemma 3. -/
theorem from_incidence_and_bands
    (hr : TestUpper ℝ (3 / 2)) (hc : TestUpper ℂ 3)
    (br : PositiveBandBound ℝ (3 / 2)) (bc : PositiveBandBound ℂ 3) :
    Theorem1 ∧ Theorem2 ∧ Theorem7 := by
  have hf := flags_reduction.mpr ⟨flag_upper_of_test_upper hr, flag_upper_of_test_upper hc⟩
  exact ⟨projective_equivalence.mpr hf, hf, probability_reduction.mpr ⟨hf, br, bc⟩⟩

#print axioms from_incidence_and_bands

end Projective
