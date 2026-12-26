module

public import CMField
public import Cyclo
public import Equivalence

/-!
# Numerical lower bounds over the complex field

No input estimate is used. The upper bounds are separate.
-/

@[expose] public section
namespace Projective

theorem complex_flags_lower : FlagLower ℂ 3 := by
  apply CM.UnboundedBases.flagLower
  intro N
  obtain ⟨d, hd, K, inst, num, cm, hr⟩ := CM.cyclo_unbounded N
  exact ⟨d, hd, CM.field_basis K hr⟩

theorem complex_catalogue_lower :
    Lower (Keeps (@far ℂ _)) 3 ∧ Lower (Keeps (@amp ℂ _)) 3 ∧
    Lower (Keeps (@affine ℂ _)) 3 ∧ Lower (@KeepsZero ℂ _) (3 / 2) ∧
    Lower (Keeps (@born ℂ _)) (3 / 2) :=
  ⟨(lower_linear complex_flags_lower).2, (lower_linear complex_flags_lower).1,
    affine_lower_of_flags complex_flags_lower, lower_squared complex_flags_lower⟩

#print axioms complex_flags_lower
#print axioms complex_catalogue_lower

end Projective
