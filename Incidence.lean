module

public import Scale

/-!
# The common incidence input

Only one set of numerical constants is needed. The two families (translated
exact flags, positive minima) use the same vertical error and exclusion bounds.
-/

@[expose] public section
namespace Projective
open Shift

/-- A bounded special case of manuscript Lemma 3, counting indices. -/
def Incidence (K : Type) [RCLike K] (p : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧
    ∀ r J : ℝ, 0 < r → r ≤ 1 → 0 < J →
    ∀ (ι : Type) [Fintype ι] (x : ι → Flag K) (d : ι → K),
    (∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 5) →
    (∀ i, ‖d i - intercept (x i)‖ ≤ 20 * r) →
    (∀ i j, r ≤ ‖residual (x i) (d i) (x j)‖) →
    (∀ (o : Flag K) (u w : ℝ), 0 < u → 0 < w → u ≤ 1 → w ≤ 1 → u * w = r →
      ((occupants x o u w r).card : ℝ) ≤ J) →
    (Fintype.card ι : ℝ) ≤ C * J * (1 / r) ^ (p + ζ)

theorem Incidence.test {K : Type} [RCLike K] {p : ℝ} (h : Incidence K p) :
    TestUpper K p := by
  intro ζ hζ
  obtain ⟨C, hC, bound⟩ := h ζ hζ
  refine ⟨C, 1, hC, one_pos, ?_⟩
  intro r hr hr' ι _ x d hb ht
  rw [← mul_one C]
  apply bound r 1 hr hr'.le one_pos ι x d
  · exact fun i => ⟨(hb i).1, (hb i).2.1, (hb i).2.2.trans (by norm_num)⟩
  · intro i
    rw [ht.shift i]
    linarith
  · intro i j
    linarith only [hr, ht.no_incidence i j]
  · intro o u w _ _ _ _ huw
    exact_mod_cast ht.sparse o u w huw

end Projective
