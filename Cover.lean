module

public import Greedy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# From a finite query net to a uniform cost bound

A net need only approximate each original cost to within ε/4. The proof compares
a retained site to any original site, so it uses this approximation twice.
Neither the query type nor the catalogue type needs a metric.
-/

@[expose] public section

namespace Projective.Cover

variable {Q S : Type*} [Nonempty Q]

/-- A bound on indexed families of isolated minimizers at margin ε/2 gives a
uniform additive ε approximation by a nonempty subset of the original catalogue. -/
theorem uniform_cover (cost : Q → S → ℝ) (V : Finset S) (U : Finset Q) {ε : ℝ} {M : ℕ}
    (hV : V.Nonempty)
    (hnet : ∀ x, ∃ q ∈ U, ∀ s ∈ V, |cost x s - cost q s| ≤ ε / 4)
    (hiso : ∀ A : Finset Q, ∀ f : Q → S, (∀ i ∈ A, f i ∈ V) →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → cost i (f i) + ε / 2 < cost i (f j)) → A.card ≤ M) :
    ∃ T : Finset S, T ⊆ V ∧ T.Nonempty ∧ T.card ≤ 2 * M * (Nat.log 2 U.card + 1) ∧
      ∀ x, ∀ s ∈ V, ∃ t ∈ T, cost x t ≤ cost x s + ε := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun q => V.exists_min_image (cost q) hV)
  let serves := fun (s : S) (q : Q) => cost q s ≤ cost q (f q) + ε / 2
  obtain ⟨x₀⟩ := ‹Nonempty Q›
  obtain ⟨q₀, hq₀, hnear⟩ := hnet x₀
  have hquarter : 0 ≤ ε / 4 := (abs_nonneg _).trans (hnear _ (hf q₀).1)
  have hself : ∀ q ∈ U, serves (f q) q := by
    intro q _
    exact le_add_of_nonneg_right (by linarith only [hquarter])
  have hbound : ∀ A : Finset Q, A ⊆ U →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ serves (f i) j) → A.card ≤ M := by
    intro A _ h
    apply hiso A f (fun i _ => (hf i).1)
    intro i hi j hj hij
    exact lt_of_not_ge (h j hj i hi hij.symm)
  obtain ⟨T, hchosen, hcard, hcover⟩ := Greedy.greedy_cover_log U f serves hself hbound
  have hsub : T ⊆ V := by
    intro t ht
    obtain ⟨q, _, rfl⟩ := hchosen t ht
    exact (hf q).1
  obtain ⟨t₀, ht₀, _⟩ := hcover q₀ hq₀
  refine ⟨T, hsub, ⟨t₀, ht₀⟩, hcard, ?_⟩
  intro x s hs
  obtain ⟨q, hq, hclose⟩ := hnet x
  obtain ⟨t, ht, hserve⟩ := hcover q hq
  refine ⟨t, ht, ?_⟩
  have hupper := (abs_le.mp (hclose t (hsub ht))).2
  have hlower := (abs_le.mp (hclose s hs)).1
  change cost q t ≤ cost q (f q) + ε / 2 at hserve
  linarith only [hupper, hlower, hserve, (hf q).2 s hs]

#print axioms uniform_cover

end Projective.Cover
