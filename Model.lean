module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace Projective

/-- Unit representatives. All query costs below are invariant under scalar phase. -/
abbrev Site (K : Type*) [RCLike K] := {v : Fin 3 → K // ∑ i, ‖v i‖ ^ 2 = (1 : ℝ)}

variable {K : Type*} [RCLike K]

def amp (x s : Site K) : ℝ := ‖∑ i, star (x.val i) * s.val i‖
def far (x s : Site K) : ℝ := -Real.arccos (amp x s)
def born (x s : Site K) : ℝ := amp x s ^ 2

/-- All costs are minimized, so the distance has a minus sign. -/
def Keeps {Q S : Type*} (cost : Q → S → ℝ) (V T : Finset S) (ε : ℝ) : Prop :=
  T ⊆ V ∧ T.Nonempty ∧ ∀ x, ∀ s ∈ V, ∃ t ∈ T, cost x t ≤ cost x s + ε

def KeepsZero (V T : Finset (Site K)) (ε : ℝ) : Prop :=
  T ⊆ V ∧ T.Nonempty ∧ ∀ x, (∃ s ∈ V, amp x s = 0) → ∃ t ∈ T, born x t ≤ ε

/-- The two power inequalities are equivalent to the logarithmic exponent.
The hard input may depend on tolerance, but the upper bound is uniform in V. -/
def Sharp {S : Type*} (keeps : Finset S → Finset S → ℝ → Prop) (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ V : Finset S, V.Nonempty →
      ∃ T, keeps V T ε ∧ (T.card : ℝ) ≤ (1 / ε) ^ (p + η)) ∧
    (∃ V : Finset S, V.Nonempty ∧ ∀ T, keeps V T ε → (1 / ε) ^ (p - η) ≤ (T.card : ℝ))

end Projective
