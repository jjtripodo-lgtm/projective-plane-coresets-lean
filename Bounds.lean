module

public import Coarse
public import Rough

/-!
# Unconditional bounds

Using only point coordinates at the fine scale proves upper exponents 2 and
4 for affine flags, and 1 and 2 for minimum probabilities. The lower bounds
are sharper than these elementary upper estimates. Closing this gap requires
an improved incidence estimate.
-/

@[expose] public section
namespace Projective

theorem real_upper_bounds : UpperBounds ℝ 2 :=
  upper_bounds real_sparse_rough real_pairPack (by norm_num)

theorem complex_upper_bounds : UpperBounds ℂ 4 :=
  upper_bounds complex_sparse_rough complex_pairPack (by norm_num)

#print axioms real_upper_bounds
#print axioms complex_upper_bounds

end Projective
