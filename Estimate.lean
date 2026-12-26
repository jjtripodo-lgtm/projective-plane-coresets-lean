module

public import LineCount
public import Zoom

/-!
# A finite two-radius estimate in a form independent of the lattice

All bounds are fractions of the number of indices. Repetitions in
either marginal are allowed. The upper and lower radii need not be
powers of two. The endpoints of the admissible interval are included.
-/
@[expose] public section
namespace Projective.HighLow
open Finset Shift Cells

def Estimate (K : Type) [RCLike K] (H : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
    ∀ ρ t : ℝ, 0 < ρ → ρ < r₀ → ρ ≤ t → t ≤ 1 →
    ∀ (X A B : Type) [Fintype X] [Nonempty X] [Fintype A] [Fintype B]
      [DecidableEq A] [DecidableEq B] (x : X → Flag K) (d : X → K)
      (a : X → A) (b : X → B) (M : ℝ) (P Q : ℝ → ℝ),
      Zoom.Family x d ρ H → 0 < M →
      (∀ i j k, a i = a k → b j = b k → ‖Shift.residual (x j) (d j) (x i)‖ ≤ 100*t) →
      (∀ u w, ((univ.filter fun i => a i = u ∧ b i = w).card : ℝ) ≤ Fintype.card X * M) →
      (∀ v, ρ ≤ v → v ≤ t → 0 ≤ P v ∧ 0 ≤ Q v ∧
        PointBalls (fun i => (x i).a) (fun i => (x i).b) v (Fintype.card X * P v) ∧
        PointBalls (fun i => (x i).c) d v (Fintype.card X * Q v)) →
      ∃ v, ρ ≤ v ∧ v ≤ t ∧
        1 ≤ C * (1/ρ)^η * t^(dim K) * Fintype.card A * Fintype.card B * M *
          Real.sqrt (P v * Q v / v^(3*dim K))

end Projective.HighLow
