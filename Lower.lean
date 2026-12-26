module

public import Lift
public import Scale
public import Forcing
public import Upper

@[expose] public section
namespace Projective

/-- Matching lower estimate for separated flags at every sufficiently small scale. -/
def FlagLower (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∃ (n : ℕ) (z : Fin n → Shift.NormalFlag K), Shift.UnitFamily z δ ∧
      (1 / δ) ^ (p - η) ≤ (n : ℝ)

def Lower {S : Type*} (keeps : Finset S → Finset S → ℝ → Prop) (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ V : Finset S, V.Nonempty ∧ ∀ T, keeps V T ε → (1 / ε) ^ (p - η) ≤ (T.card : ℝ)

theorem sharp_of_bounds {S : Type*} {keeps : Finset S → Finset S → ℝ → Prop} {p : ℝ}
    (hu : Upper keeps p) (hl : Lower keeps p) : Sharp keeps p := by
  intro η hη
  obtain ⟨u, hu', h⟩ := hu η hη
  obtain ⟨l, hl', g⟩ := hl η hη
  exact ⟨min u l, lt_min hu' hl', fun ε hε he =>
    ⟨h ε hε (lt_min_iff.mp he).1, g ε hε (lt_min_iff.mp he).2⟩⟩

end Projective
