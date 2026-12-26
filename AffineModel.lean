module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace Projective

abbrev Point (K : Type*) [RCLike K] := {z : K × K // ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1}

/-- Phase chosen so that the constant coefficient is nonnegative real. -/
structure Line (K : Type*) [RCLike K] where
  A : K
  B : K
  t : ℝ
  unit : ‖A‖ ^ 2 + ‖B‖ ^ 2 = (1 : ℝ)
  offset : 0 ≤ t

/-- Subtracting the same number from all costs of a query preserves all
retained-subset inequalities. The unit normal gives Euclidean distances. -/
def affine {K : Type*} [RCLike K] (L : Line K) (z : Point K) : ℝ :=
  ‖L.A * z.val.1 + L.B * z.val.2 + (L.t : K)‖ - L.t

end Projective
