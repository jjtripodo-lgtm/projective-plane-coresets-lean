module

public import Shift

/-!
# Extracting a separated subfamily

A largest independent set covers all indices by its neighborhoods. Counting
the union gives a bound even when neighborhood sizes are controlled by a
real number.
-/

@[expose] public section
namespace Projective

open scoped Classical
open Finset

theorem thin {ι : Type} [Fintype ι] (R : ι → ι → Prop) (href : ∀ i, R i i)
    (hsym : ∀ i j, R i j → R j i) (B : ℝ)
    (hb : ∀ i, ((Finset.univ.filter (R i)).card : ℝ) ≤ B) :
    ∃ T : Finset ι, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ R i j) ∧
      (Fintype.card ι : ℝ) ≤ T.card * B := by
  let P (T : Finset ι) := ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ R i j
  let F := (univ : Finset ι).powerset.filter P
  have mem (T : Finset ι) : T ∈ F ↔ P T := by
    simp only [F, mem_filter, mem_powerset, subset_univ, true_and]
  obtain ⟨T, hT, hmax⟩ := exists_max_image F card ⟨∅, (mem _).mpr (by simp [P])⟩
  have hsep := (mem T).mp hT
  let N (i : ι) := univ.filter (R i)
  have cover : univ ⊆ T.biUnion N := by
    intro k _
    by_contra h
    have hfree (i : ι) (hi : i ∈ T) (hik : R i k) : False :=
      h (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hik⟩⟩)
    have hk : k ∉ T := fun hmem => hfree k hmem (href k)
    have hin : insert k T ∈ F := by
      apply (mem _).mpr
      intro i hi j hj hij hr
      rcases mem_insert.mp hi with rfl | hiT <;> rcases mem_insert.mp hj with rfl | hjT
      · exact hij rfl
      · exact hfree j hjT (hsym _ _ hr)
      · exact hfree i hiT hr
      · exact hsep i hiT j hjT hij hr
    have hle := hmax _ hin
    rw [card_insert_of_notMem hk] at hle
    exact Nat.not_succ_le_self _ hle
  refine ⟨T, hsep, ?_⟩
  have hcount := (card_le_card cover).trans card_biUnion_le
  rw [card_univ] at hcount
  refine (Nat.cast_le.mpr hcount).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun i _ => hb i)

end Projective
