module

public import Sparse

/-!
# A finite lattice version of the remaining incidence question

For fixed N every admissible point, slope and intercept is in a finite grid.
The exclusion test at the original scale survives independent rounding in all
four coordinates. The asymmetric role of the test intercept is preserved.
-/

@[expose] public section
noncomputable section
namespace Projective.Mesh
open Shift

variable {K : Type} [RCLike K]

/-- A bounded lattice of mesh 1/N in either field. -/
def Grid (N : ℕ) (z : K) : Prop :=
  ∃ m n : ℤ, |m| ≤ 30 * (N : ℤ) ∧ |n| ≤ 30 * (N : ℤ) ∧
    z = (((m : ℝ) / N : ℝ) : K) + (((n : ℝ) / N : ℝ) : K) * RCLike.I

def Collision (N : ℕ) (p q : Flag K) : Prop :=
  ‖q.a - p.a‖ ≤ 1/((2 : ℕ) : ℝ) ∧ ‖q.c - p.c‖ ≤ 1/((2 : ℕ) : ℝ) ∧
  ‖Shift.residual p (intercept p) q‖ ≤ 1/(N : ℝ) ∧
  ‖Shift.residual q (intercept q) p‖ ≤ 1/(N : ℝ)

/-- Finite inputs at each integer N. The test intercepts must avoid even
their own paired points. All numerical constants are fixed. -/
def LatticeUpper (K : Type) [RCLike K] (p : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ (ι : Type) [Fintype ι] (x : ι → Flag K) (d : ι → K),
    (∀ i, Grid N (x i).a ∧ Grid N (x i).b ∧ Grid N (x i).c ∧ Grid N (d i)) →
    (∀ i, ‖d i - intercept (x i)‖ ≤ 5000 / (N : ℝ)) →
    (∀ i j, 1 / (N : ℝ) ≤ ‖Shift.residual (x i) (d i) (x j)‖) →
    (∀ i j, i ≠ j → ¬Collision N (x i) (x j)) →
    (Fintype.card ι : ℝ) ≤ C * (N : ℝ) ^ (p + ζ)

end Projective.Mesh
