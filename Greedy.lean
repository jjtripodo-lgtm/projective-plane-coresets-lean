module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log

/-!
# From private queries to a finite cover

For each query fix one optimizer that serves it. If at most M queries can be chosen
so that no chosen optimizer serves a different chosen query, there is a cover by at
most 2M times the binary length of the query count. Only designated optimizers are
used. The proof works with directed service and allows repeated optimizers.
-/

@[expose] public section

namespace Projective.Greedy

open Finset
open scoped Classical

variable {Q S : Type*}

/-- A bound on subsets of queries with no directed service between distinct members. -/
private def Packing (R : Q → Q → Prop) (U : Finset Q) (M : ℕ) : Prop :=
  ∀ A : Finset Q, A ⊆ U → (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ R i j) → A.card ≤ M

private theorem Packing.mono {R : Q → Q → Prop} {U V : Finset Q} {M : ℕ}
    (h : Packing R U M) (hs : V ⊆ U) : Packing R V M :=
  fun A ha => h A (ha.trans hs)

/-- Double-count directed edges, including loops. Some vertex has in-degree
at most its out-degree. -/
private theorem low_incoming (R : Q → Q → Prop) (U : Finset Q) (hne : U.Nonempty) :
    ∃ i ∈ U, (U.filter (fun j => R j i)).card ≤ (U.filter (R i)).card := by
  apply Finset.exists_le_of_sum_le hne
  simp only [Finset.card_filter]
  exact (Finset.sum_comm).le

/-- Delete a vertex together with its in- and out-neighbors. Every independent
set left over can be extended by that vertex. -/
private theorem mass_bound (R : Q → Q → Prop) (U : Finset Q) {M b : ℕ}
    (hself : ∀ i ∈ U, R i i) (hpack : Packing R U M)
    (hout : ∀ i ∈ U, (U.filter (R i)).card ≤ b) :
    U.card ≤ (2 * M) * b := by
  induction M generalizing U with
  | zero =>
    by_cases h : U.Nonempty
    · obtain ⟨i, hi⟩ := h
      have hsingle : ({i} : Finset Q).card ≤ 0 :=
        hpack {i} (singleton_subset_iff.mpr hi) (by simp)
      simp at hsingle
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  | succ M ih =>
    by_cases h : U.Nonempty
    · obtain ⟨i, hi, hdeg⟩ := low_incoming R U h
      let D := U.filter (R i) ∪ U.filter (fun j => R j i)
      have hD : D ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
      have hsize : D.card ≤ b + b :=
        (card_union_le _ _).trans (add_le_add (hout i hi) (hdeg.trans (hout i hi)))
      have hleft : U \ D ⊆ U := sdiff_subset
      have hnext : Packing R (U \ D) M := by
        intro A ha hind
        have hA := ha.trans hleft
        have hoff : ∀ j ∈ A, ¬ R i j ∧ ¬ R j i := by
          intro j hj
          have hn := (mem_sdiff.mp (ha hj)).2
          exact ⟨fun h1 => hn (mem_union.mpr (.inl (mem_filter.mpr ⟨hA hj, h1⟩))),
            fun h2 => hn (mem_union.mpr (.inr (mem_filter.mpr ⟨hA hj, h2⟩)))⟩
        have hnot : i ∉ A := fun hmem => (hoff i hmem).1 (hself i hi)
        have hstep : (insert i A).card ≤ M + 1 := by
          apply hpack _ (insert_subset hi hA)
          intro j hj k hk hjk
          rcases mem_insert.mp hj with hji | hja <;> rcases mem_insert.mp hk with hki | hka
          · exact (hjk (hji.trans hki.symm)).elim
          · rw [hji]
            exact (hoff k hka).1
          · rw [hki]
            exact (hoff j hja).2
          · exact hind j hja k hka hjk
        rw [card_insert_of_notMem hnot] at hstep
        exact Nat.le_of_succ_le_succ hstep
      have hsmall := ih (U \ D) (fun j hj => hself j (hleft hj)) hnext
        (fun j hj => (card_le_card (filter_subset_filter _ hleft)).trans (hout j (hleft hj)))
      rw [← card_sdiff_add_card_eq_card hD, Nat.mul_succ, Nat.add_mul, two_mul b]
      exact add_le_add hsmall hsize
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- A budget of t selections can drive the uncovered count below n whenever
the scaled initial excess is less than n times t. -/
private theorem thin (R : Q → Q → Prop) (U : Finset Q) {M n : ℕ}
    (hself : ∀ i ∈ U, R i i) (hpack : Packing R U M) (hn : 0 < n)
    (t : ℕ) (hbudget : 2 * M * U.card < 2 * M * n + n * t) :
    ∃ T W : Finset Q, T ⊆ U ∧ T.card ≤ t ∧ W ⊆ U ∧ W.card < n ∧
      ∀ q ∈ U, q ∈ W ∨ ∃ i ∈ T, R i q := by
  induction t generalizing U with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero] at hbudget
    exact ⟨∅, U, empty_subset _, le_rfl, Subset.rfl,
      Nat.lt_of_mul_lt_mul_left hbudget, fun _ hq => .inl hq⟩
  | succ t ih =>
    by_cases hsmall : U.card < n
    · exact ⟨∅, U, empty_subset _, Nat.zero_le _, Subset.rfl, hsmall, fun _ hq => .inl hq⟩
    have hlarge : n ≤ U.card := le_of_not_gt hsmall
    have hne := card_pos.mp (hn.trans_le hlarge)
    obtain ⟨i, hi, hmax⟩ := U.exists_max_image (fun j => (U.filter (R j)).card) hne
    let D := U.filter (R i)
    have hD : D ⊆ U := filter_subset _ _
    have htake : n ≤ 2 * M * D.card := hlarge.trans (mass_bound R U hself hpack hmax)
    have hnext : 2 * M * (U \ D).card < 2 * M * n + n * t := by
      have heq := congrArg (fun z => 2 * M * z) (card_sdiff_add_card_eq_card hD)
      simp only [Nat.mul_add] at heq
      rw [Nat.mul_succ] at hbudget
      omega
    obtain ⟨T, W, hT, ht, hW, hw, hc⟩ := ih (U \ D)
      (fun j hj => hself j (sdiff_subset hj)) (hpack.mono sdiff_subset) hnext
    refine ⟨insert i T, W, insert_subset hi (hT.trans sdiff_subset),
      (card_insert_le _ _).trans (Nat.succ_le_succ ht), hW.trans sdiff_subset, hw, ?_⟩
    intro q hq
    by_cases hmem : q ∈ D
    · exact .inr ⟨i, mem_insert_self _ _, (mem_filter.mp hmem).2⟩
    rcases hc q (mem_sdiff.mpr ⟨hq, hmem⟩) with h | ⟨j, hj, hjq⟩
    · exact .inl h
    · exact .inr ⟨j, mem_insert_of_mem hj, hjq⟩

/-- At most 2M greedy choices suffice to pass from fewer than 2n queries
to fewer than n queries. Iterate on the binary length. -/
private theorem cover_indices (R : Q → Q → Prop) (U : Finset Q) {M k : ℕ}
    (hself : ∀ i ∈ U, R i i) (hpack : Packing R U M) (hk : U.card < 2 ^ k) :
    ∃ T : Finset Q, T ⊆ U ∧ T.card ≤ 2 * M * k ∧ ∀ q ∈ U, ∃ i ∈ T, R i q := by
  induction k generalizing U with
  | zero =>
    have hempty : U = ∅ := card_eq_zero.mp (by rw [pow_zero] at hk; omega)
    exact ⟨∅, empty_subset _, Nat.zero_le _, by simp [hempty]⟩
  | succ k ih =>
    by_cases hm : M = 0
    · have hempty : U = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨i, hi⟩
        have hsingle := hpack {i} (singleton_subset_iff.mpr hi) (by simp)
        simp [hm] at hsingle
      exact ⟨∅, empty_subset _, Nat.zero_le _, by simp [hempty]⟩
    have hbudget : 2 * M * U.card < 2 * M * 2 ^ k + 2 ^ k * (2 * M) := by
      rw [Nat.mul_comm (2 ^ k), ← Nat.mul_add]
      rw [pow_succ, Nat.mul_two] at hk
      exact Nat.mul_lt_mul_of_pos_left hk (by omega)
    obtain ⟨T, W, hT, ht, hW, hw, hc⟩ := thin R U hself hpack
      (Nat.pow_pos (by decide : 0 < (2 : ℕ))) (2 * M) hbudget
    obtain ⟨T', hT', ht', hc'⟩ := ih W (fun j hj => hself j (hW hj)) (hpack.mono hW) hw
    refine ⟨T' ∪ T, union_subset (hT'.trans hW) hT, ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact (card_union_le _ _).trans (add_le_add ht' ht)
    · intro q hq
      rcases hc q hq with h | ⟨i, hi, hiq⟩
      · obtain ⟨i, hi, hiq⟩ := hc' q h
        exact ⟨i, mem_union.mpr (.inl hi), hiq⟩
      · exact ⟨i, mem_union.mpr (.inr hi), hiq⟩

/-- Select only original optimizers. Multiple queries may designate the same
optimizer. For distinct jointly unserved queries this is impossible by hself. -/
theorem greedy_cover (U : Finset Q) (opt : Q → S) (serves : S → Q → Prop) {M k : ℕ}
    (hself : ∀ q ∈ U, serves (opt q) q)
    (hbound : ∀ A : Finset Q, A ⊆ U →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ serves (opt i) j) → A.card ≤ M)
    (hk : U.card < 2 ^ k) :
    ∃ T : Finset S, (∀ s ∈ T, ∃ q ∈ U, s = opt q) ∧ T.card ≤ 2 * M * k ∧
      ∀ q ∈ U, ∃ s ∈ T, serves s q := by
  obtain ⟨A, hA, ha, hc⟩ := cover_indices (fun i => serves (opt i)) U hself hbound hk
  refine ⟨A.image opt, ?_, card_image_le.trans ha, ?_⟩
  · intro s hs
    obtain ⟨q, hq, heq⟩ := mem_image.mp hs
    exact ⟨q, hA hq, heq.symm⟩
  · intro q hq
    obtain ⟨i, hi, hserve⟩ := hc q hq
    exact ⟨opt i, mem_image_of_mem opt hi, hserve⟩

/-- Logarithmic cover bound for every finite input, including the empty set. -/
theorem greedy_cover_log (U : Finset Q) (opt : Q → S) (serves : S → Q → Prop) {M : ℕ}
    (hself : ∀ q ∈ U, serves (opt q) q)
    (hbound : ∀ A : Finset Q, A ⊆ U →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ serves (opt i) j) → A.card ≤ M) :
    ∃ T : Finset S, (∀ s ∈ T, ∃ q ∈ U, s = opt q) ∧
      T.card ≤ 2 * M * (Nat.log 2 U.card + 1) ∧ ∀ q ∈ U, ∃ s ∈ T, serves s q :=
  greedy_cover U opt serves hself hbound (Nat.lt_pow_succ_log_self (by decide) U.card)

#print axioms greedy_cover
#print axioms greedy_cover_log

end Projective.Greedy
