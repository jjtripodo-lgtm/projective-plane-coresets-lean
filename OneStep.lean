module

public import LineCount

@[expose] public section
namespace Projective.HighLow
open Finset Shift Cells

def OneStep (K : Type) [RCLike K] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : Type) [Fintype X] (x : X → Flag K) (d : X → K),
      (∀ i, ScalarRat (x i).a ∧ ScalarRat (x i).b ∧ ScalarRat (x i).c ∧ ScalarRat (d i)) →
      (∀ i, ‖(x i).a‖ ≤ 6 ∧ ‖(x i).b‖ ≤ 6 ∧ ‖(x i).c‖ ≤ 6 ∧ ‖d i‖ ≤ 30) →
      ∀ (w : ℚ), 0 < (w : ℝ) → (w : ℝ) ≤ 1 → ∀ m : ℕ,
        ∃ B : ℕ → X → X → ℝ, (∀ i j, 0 ≤ B 0 i j) ∧
          (∀ i j, ‖Shift.residual (x j) (d j) (x i)‖ ≤ 250 * (w : ℝ) →
            1 / (w : ℝ) ^ dim K ≤ B 0 i j) ∧
          (∀ i j, C * ((w : ℝ) / 2 ^ m) < ‖Shift.residual (x j) (d j) (x i)‖ → B m i j = 0) ∧
          ∀ k < m, ∀ (s : ℕ) (P Q : ℝ), 0 ≤ P → 0 ≤ Q →
            C < 2 ^ s * ((w : ℝ) / 2 ^ k) →
            PointBalls (fun i => (x i).a) (fun i => (x i).b) (C * ((w : ℝ) / 2 ^ k)) P →
            PointBalls (fun i => (x i).c) d (C * ((w : ℝ) / 2 ^ k)) Q →
            |(∑ i, ∑ j, B k i j) - (∑ i, ∑ j, B (k+1) i j)| ≤
              Real.sqrt (C * (Fintype.card X : ℝ) ^ 2 * s * P * Q /
                ((w : ℝ) / 2 ^ k) ^ (3 * dim K))

end Projective.HighLow
