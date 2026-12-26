module

public import Shift

/-!
# Selecting one coarse cell at all refinement scales

Subtract a normalized count of incidences from the mass of each coarse cell.
At least half of the total mass remains. A cell with at least the mean of
this difference has both large mass and controlled counts at every index.
-/

@[expose] public section
noncomputable section

namespace Projective.Branching

open Finset
open scoped Classical

variable {L Q : Type*} [Fintype L] [Fintype Q]

private theorem select_score (m S : L → ℝ) {R : ℝ}
    (hm : ∑ l, m l = 1) (hS : ∀ l, 0 ≤ S l) (ht : ∑ l, S l ≤ R) :
    ∃ l, 1 / (2 * (Fintype.card L : ℝ)) ≤ m l ∧ S l ≤ 2 * R * m l := by
  obtain ⟨l₀, _, _⟩ := exists_ne_zero_of_sum_ne_zero (hm.trans_ne one_ne_zero)
  have : Nonempty L := ⟨l₀⟩
  have hL : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have hR : 0 ≤ R := (sum_nonneg fun l _ => hS l).trans ht
  have hcost : ∑ l, S l / (2 * R) ≤ 1 / 2 := by
    have he : ∑ l, S l / (2 * R) = (∑ l, S l) / (2 * R) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [he]
    rcases hR.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have havg : ∑ _l : L, 1 / (2 * (Fintype.card L : ℝ)) ≤ ∑ l, (m l - S l / (2 * R)) := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← div_div, mul_div_cancel₀ _ hL.ne', sum_sub_distrib, hm]
    linarith only [hcost]
  obtain ⟨l, _, hl⟩ := exists_le_of_sum_le univ_nonempty havg
  have hm' : 1 / (2 * (Fintype.card L : ℝ)) ≤ m l :=
    hl.trans (sub_le_self _ (div_nonneg (hS l) (by positivity)))
  refine ⟨l, hm', ?_⟩
  rcases hR.eq_or_lt with h | h
  · have hs : S l ≤ R := (single_le_sum (f := S) (fun i _ => hS i) (mem_univ l)).trans ht
    rw [← h] at hs ⊢
    simpa using hs
  · apply (div_le_iff₀' (by positivity : 0 < 2 * R)).mp
    linarith only [hl, show 0 < 1 / (2 * (Fintype.card L : ℝ)) by positivity]

/-- Per-index counts are bounded relative to the selected mass itself.
The index type may be empty. -/
theorem select_relative (m : L → ℝ) (k : L → Q → ℝ) (N : Q → ℝ) {C : ℝ}
    (hm : ∑ l, m l = 1) (hk : ∀ l q, 0 ≤ k l q) (hN : ∀ q, 0 < N q)
    (hcount : ∀ q, ∑ l, k l q ≤ C * N q) :
    ∃ l, 1 / (2 * (Fintype.card L : ℝ)) ≤ m l ∧
      ∀ q, k l q ≤ 2 * C * Fintype.card Q * m l * N q := by
  let S (l : L) := ∑ q, k l q / N q
  have hk' (l : L) (q : Q) := div_nonneg (hk l q) (hN q).le
  have hS (l : L) : 0 ≤ S l := sum_nonneg fun q _ => hk' l q
  have ht : ∑ l, S l ≤ C * Fintype.card Q := by
    unfold S
    rw [sum_comm, mul_comm, ← card_univ, ← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro q _
    have h := (div_le_iff₀ (hN q)).mpr (hcount q)
    simpa only [div_eq_mul_inv, Finset.sum_mul] using h
  obtain ⟨l, hm', hl⟩ := select_score m S hm hS ht
  refine ⟨l, hm', fun q => ?_⟩
  rw [mul_assoc 2 C]
  apply (div_le_iff₀ (hN q)).mp
  exact (single_le_sum (f := fun i => k l i / N i)
    (fun i _ => hk' l i) (mem_univ q)).trans hl

/-- Select one cell with mass at least half the mean and simultaneous
bounds on the counts of finer cells for every index. -/
theorem select_cell (m : L → ℝ) (k : L → Q → ℝ) (N : Q → ℝ) {C D : ℝ}
    (hm : ∑ l, m l = 1) (hmass : ∀ l, m l ≤ D / Fintype.card L)
    (hk : ∀ l q, 0 ≤ k l q) (hN : ∀ q, 0 < N q) (hC : 0 < C)
    (hcount : ∀ q, ∑ l, k l q ≤ C * N q) :
    ∃ l, 1 / (2 * (Fintype.card L : ℝ)) ≤ m l ∧
      ∀ q, k l q ≤ 2 * C * Fintype.card Q * D * N q / Fintype.card L := by
  obtain ⟨l, hl, hb⟩ := select_relative m k N hm hk hN hcount
  refine ⟨l, hl, fun q => (hb q).trans ?_⟩
  rw [mul_div_right_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hmass l) (by positivity)) (hN q).le

variable {Y P J : Type*} [Fintype Y] [Fintype P] [Fintype J]

/-- Labels of cells of the second partition that meet the first cell. -/
def touching (f : Y → L) (g : Y → P) (l : L) : Finset P :=
  univ.filter fun p => ∃ y, f y = l ∧ g y = p

/-- Fraction of the original indices assigned to a label. -/
def mass (f : Y → L) (l : L) : ℝ :=
  ((univ.filter fun y => f y = l).card : ℝ) / Fintype.card Y

theorem mass_sum [Nonempty Y] (f : Y → L) : ∑ l, mass f l = 1 := by
  have h : ∑ l, (univ.filter fun y => f y = l).card = Fintype.card Y := by
    simpa only [mem_univ, filter_true, card_univ] using
      sum_card_fiberwise_eq_card_filter univ univ f
  simp only [mass, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, h]
  exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := Y)))

theorem touching_sum (f : Y → L) (g : Y → P) {C : ℝ}
    (h : ∀ p, ((touching g f p).card : ℝ) ≤ C) :
    ∑ l, ((touching f g l).card : ℝ) ≤ C * Fintype.card P := by
  have he : ∑ l, (touching f g l).card = ∑ p, (touching g f p).card := by
    simp only [touching, card_filter]
    rw [sum_comm]
    simp only [and_comm]
  rw [← Nat.cast_sum, he, Nat.cast_sum, mul_comm, ← card_univ, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun p _ => h p)

omit [Fintype L] in
private theorem touches (f : Y → L) (g : Y → P) (y : Y) : g y ∈ touching f g (f y) :=
  mem_filter.mpr ⟨mem_univ _, y, rfl, rfl⟩

omit [Fintype L] in
theorem mass_cover (f : Y → L) (j : Y → J) {D : ℝ}
    (hj : ∀ a, mass j a ≤ D / Fintype.card J) (l : L) :
    mass f l ≤ (touching f j l).card * (D / Fintype.card J) := by
  let cell := fun a => univ.filter fun y => j y = a
  have hsub : (univ.filter fun y => f y = l) ⊆ (touching f j l).biUnion cell := by
    intro y hy
    exact mem_biUnion.mpr ⟨j y, mem_filter.mpr ⟨mem_univ _, y, (mem_filter.mp hy).2, rfl⟩,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  calc
    mass f l ≤ ((∑ a ∈ touching f j l, (cell a).card : ℕ) : ℝ) / Fintype.card Y :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)) (by positivity)
    _ = ∑ a ∈ touching f j l, mass j a := by
      simp only [mass, cell, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun a _ => hj a)

omit [Fintype L] in
private theorem join_cover (f : Y → L) (p : Y → P) (q : Y → Q) (j : Y → J) {H : ℝ}
    (h : ∀ z, ((touching (fun y => (p y, q y)) j z).card : ℝ) ≤ H) (l : L) :
    ((touching f j l).card : ℝ) ≤ ((touching f p l).card : ℝ) * (touching f q l).card * H := by
  let T := touching f p l ×ˢ touching f q l
  have hsub : touching f j l ⊆ T.biUnion (touching (fun y => (p y, q y)) j) := by
    intro a ha
    obtain ⟨y, hy, ha'⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨(p y, q y), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, y, hy, rfl⟩, mem_filter.mpr ⟨mem_univ _, y, hy, rfl⟩⟩,
      ha' ▸ touches (fun y => (p y, q y)) j y⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ H (fun z _ => h z)).trans ?_
  unfold T
  rw [nsmul_eq_mul, card_product, Nat.cast_mul]

omit [Fintype Y] in
private theorem hcard [Nonempty Y] (a : Y → L) : 0 < (Fintype.card L : ℝ) := by
  have : Nonempty L := Nonempty.map a inferInstance
  exact_mod_cast Fintype.card_pos

/-- One coarse cell works simultaneously for a finite family of partitions.
The target label types can vary with the index. -/
theorem select_partition [Nonempty Y] {B : Q → Type*} [∀ i, Fintype (B i)]
    (f : Y → L) (g : ∀ i, Y → B i) {C D : ℝ} (hC : 0 < C)
    (hf : ∀ l, mass f l ≤ D / Fintype.card L)
    (hg : ∀ i b, ((touching (g i) f b).card : ℝ) ≤ C) :
    ∃ l, 1 / (2 * (Fintype.card L : ℝ)) ≤ mass f l ∧
      ∀ i, ((touching f (g i) l).card : ℝ) ≤
        2 * C * Fintype.card Q * D * Fintype.card (B i) / Fintype.card L :=
  select_cell (mass f) (fun l i => ((touching f (g i) l).card : ℝ))
    (fun i => (Fintype.card (B i) : ℝ)) (mass_sum f) hf
    (fun _ _ => Nat.cast_nonneg _) (fun i => hcard (g i)) hC
    (fun i => touching_sum f (g i) (hg i))

/-- Finite submodularity up to bounded overlaps. Each p- or q-cell meets
at most C coarse cells, and each intersection meets at most H join cells.
The relative count estimate saves one power of the mass constant D. -/
theorem submodularity [Nonempty Y] (f : Y → L) (p : Y → P) (q : Y → Q) (j : Y → J)
    {C D H : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hf : ∀ l, mass f l ≤ D / Fintype.card L) (hj : ∀ a, mass j a ≤ D / Fintype.card J)
    (hp : ∀ u, ((touching p f u).card : ℝ) ≤ C)
    (hq : ∀ v, ((touching q f v).card : ℝ) ≤ C)
    (hjoin : ∀ z, ((touching (fun y => (p y, q y)) j z).card : ℝ) ≤ H) :
    (Fintype.card J : ℝ) * Fintype.card L ≤
      16 * H * C ^ 2 * D ^ 2 * Fintype.card P * Fintype.card Q := by
  have hL := hcard f
  have hJ := hcard j
  let k : L → Bool → ℝ := fun l b =>
    if b then ((touching f p l).card : ℝ) else ((touching f q l).card : ℝ)
  let N : Bool → ℝ := fun b =>
    if b then (Fintype.card P : ℝ) else (Fintype.card Q : ℝ)
  have hk (l : L) (b : Bool) : 0 ≤ k l b := by cases b <;> simp [k]
  have hN (b : Bool) : 0 < N b := by
    cases b
    · exact hcard q
    · exact hcard p
  have hcount (b : Bool) : ∑ l, k l b ≤ C * N b := by
    cases b
    · exact touching_sum f q hq
    · exact touching_sum f p hp
  obtain ⟨l, hl, ht⟩ := select_relative (mass f) k N (mass_sum f) hk hN hcount
  have hm : 0 < mass f l := lt_of_lt_of_le (by positivity) hl
  have hu : ((touching f p l).card : ℝ) ≤ 4 * C * mass f l * Fintype.card P := by
    have h := ht true
    norm_num [k, N] at h
    linarith only [h]
  have hv : ((touching f q l).card : ℝ) ≤ 4 * C * mass f l * Fintype.card Q := by
    have h := ht false
    norm_num [k, N] at h
    linarith only [h]
  have hsum := (join_cover f p q j hjoin l).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hu hv (by positivity) (by positivity)) hH)
  have hmj := (mass_cover f j hj l).trans (mul_le_mul_of_nonneg_right hsum (by positivity))
  have hml := (le_div_iff₀ hL).mp (hf l)
  apply (mul_le_mul_iff_of_pos_left hm).mp
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hmj (mul_nonneg hJ.le hL.le)
    _ = (16 * H * C ^ 2 * D * Fintype.card P * Fintype.card Q * mass f l) *
        (mass f l * Fintype.card L) := by
      rw [← mul_assoc _ (Fintype.card J : ℝ), mul_assoc _ (D / Fintype.card J),
        div_mul_cancel₀ _ hJ.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hml (by positivity)
    _ = _ := by ring

end Projective.Branching
