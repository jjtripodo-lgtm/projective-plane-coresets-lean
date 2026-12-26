module

public import Incidence

/-!
# A fixed allowance in the residual gap

The occupancy and shift tests use the scale r. Each test line must miss
every point by at least r/H in absolute vertical residual.
-/

@[expose] public section
namespace Projective
open Shift

def IncidenceAt (K : Type) [RCLike K] (p H : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧
    ∀ r J : ℝ, 0 < r → r ≤ 1 → 0 < J →
    ∀ (ι : Type) [Fintype ι] (x : ι → Flag K) (d : ι → K),
    (∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 5) →
    (∀ i, ‖d i - intercept (x i)‖ ≤ 20 * r) →
    (∀ i j, r / H ≤ ‖Shift.residual (x i) (d i) (x j)‖) →
    (∀ (o : Flag K) (u w : ℝ), 0 < u → 0 < w → u ≤ 1 → w ≤ 1 → u * w = r →
      ((occupants x o u w r).card : ℝ) ≤ J) →
    (Fintype.card ι : ℝ) ≤ C * J * (1 / r) ^ (p + ζ)

end Projective
