module

public import Cells
public import Select

/-!
# Occupied counts for sheared partitions

Use only the labels occupied by the chosen family. The resulting finite
types may vary with the width triple. The metric estimates supply both
directions of the count comparison and the overlap hypotheses for the
finite submodularity and selection arguments.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells
open Finset Shift

variable {K : Type*} [RCLike K] {Y : Type*} [Fintype Y]

/-- Occupied sheared labels as a finite type. -/
abbrev Bins (x : Y → Flag K) (p : Widths) := ↥(occupied univ x p)

/-- Each index belongs to its occupied label. -/
def lab (x : Y → Flag K) (p : Widths) (i : Y) : Bins x p :=
  ⟨label p (x i), mem_image_of_mem _ (mem_univ _)⟩

/-- Uniform upper bound on the mass of one occupied label. -/
def Balanced (x : Y → Flag K) (p : Widths) (D : ℝ) : Prop :=
  ∀ l, Branching.mass (lab x p) l ≤ D / Fintype.card (Bins x p)

omit [Fintype Y] in
/-- Compare occupied counts, allowing a change of coordinates. -/
theorem compare_counts (s : Finset Y) (x y : Y → Flag K) (p t : Widths) {C : ℝ}
    (h : ∀ S ⊆ s, (∀ i ∈ S, ∀ j ∈ S, label p (x i) = label p (x j)) →
      ((occupied S y t).card : ℝ) ≤ C) :
    ((occupied s y t).card : ℝ) ≤ (occupied s x p).card * C := by
  let T (l : Label) := s.filter (fun i => label p (x i) = l)
  have hsub : occupied s y t ⊆ (occupied s x p).biUnion (fun l => occupied (T l) y t) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨label p (x i), mem_image_of_mem _ hi,
      mem_image_of_mem _ (mem_filter.mpr ⟨hi, rfl⟩)⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro l _
  exact h _ (filter_subset _ _) fun _ hi _ hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

/-- The two count inequalities before taking logarithms. -/
theorem increments (x : Y → Flag K) {p t : Widths} (ht : Refines t p) :
    (Fintype.card (Bins x p) : ℝ) ≤ Fintype.card (Bins x t) * overlap K ∧
    (Fintype.card (Bins x t) : ℝ) ≤ Fintype.card (Bins x p) *
      (overlap K * ratio p t ^ dim K) := by
  simp only [Bins, Fintype.card_coe]
  exact ⟨compare_counts univ x x t p fun S _ => count_coarser S x ht,
    compare_counts univ x x p t fun S _ => count_finer S x ht⟩

/-- Both directions of the ratio estimate for a nonempty family. -/
theorem ratio_bounds [Nonempty Y] (x : Y → Flag K) {p t : Widths} (ht : Refines t p) :
    1 / overlap K ≤ (Fintype.card (Bins x t) : ℝ) / Fintype.card (Bins x p) ∧
    (Fintype.card (Bins x t) : ℝ) / Fintype.card (Bins x p) ≤ overlap K * ratio p t ^ dim K := by
  have : Nonempty (Bins x p) := Nonempty.map (lab x p) inferInstance
  have hp : 0 < (Fintype.card (Bins x p) : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨h₁,h₂⟩ := increments x ht
  rw [div_le_div_iff₀ (overlap_pos K) hp, one_mul, div_le_iff₀' hp]
  exact ⟨h₁, h₂⟩

open scoped Classical in
private theorem mem_touch {L M : Type*} [Fintype M] {f : Y → L} {g : Y → M} {l : L} {m : M} :
    m ∈ Branching.touching f g l ↔ ∃ y, f y = l ∧ g y = m := by
  simp only [Branching.touching, mem_filter, mem_univ, true_and]

theorem touching_eq (x : Y → Flag K) (p : Widths) {L : Type*} [DecidableEq L] (f : Y → L) (l : L) :
    (Branching.touching f (lab x p) l).card =
      (occupied (univ.filter fun i => f i = l) x p).card := by
  rw [← card_image_of_injective _ (Subtype.val_injective (p := fun a => a ∈ occupied univ x p))]
  congr 1
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    obtain ⟨i, hi, rfl⟩ := mem_touch.mp hb
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  · intro ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨lab x p i, mem_touch.mpr
      ⟨i, (mem_filter.mp hi).2, rfl⟩, rfl⟩

/-- A fine label is incident with a bounded number of coarse labels. -/
theorem touching_coarser (x : Y → Flag K) {p t : Widths}
    (ht : Refines t p) (l : Bins x t) :
    ((Branching.touching (lab x t) (lab x p) l).card : ℝ) ≤ overlap K := by
  rw [touching_eq]
  apply count_coarser _ _ ht
  intro i hi j hj
  exact congrArg Subtype.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

/-- A coarse label has at most the refinement bound many fine labels. -/
theorem touching_finer (x : Y → Flag K) {p t : Widths}
    (ht : Refines t p) (l : Bins x p) :
    ((Branching.touching (lab x p) (lab x t) l).card : ℝ) ≤
      overlap K * ratio p t ^ dim K := by
  rw [touching_eq]
  apply count_finer _ _ ht
  intro i hi j hj
  exact congrArg Subtype.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

/-- An intersection of two labels is incident with a bounded number of join labels. -/
theorem touching_join (x : Y → Flag K) (p q : Widths) (l : Bins x p × Bins x q) :
    ((Branching.touching (fun i => (lab x p i, lab x q i))
      (lab x (join p q)) l).card : ℝ) ≤ overlap K := by
  classical
  rw [touching_eq]
  apply count_join
  · intro i hi j hj
    exact congrArg (fun z => z.1.val) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · intro i hi j hj
    exact congrArg (fun z => z.2.val) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

/-- The meet may be any admissible coarsening of both indices. -/
theorem submodularity [Nonempty Y] (x : Y → Flag K) {l p q : Widths} {D : ℝ}
    (hp : Refines p l) (hq : Refines q l) (hD : 0 ≤ D)
    (hl : Balanced x l D) (hj : Balanced x (join p q) D) :
    (Fintype.card (Bins x (join p q)) : ℝ) * Fintype.card (Bins x l) ≤
      16 * overlap K * overlap K ^ 2 * D ^ 2 * Fintype.card (Bins x p) *
        Fintype.card (Bins x q) :=
  Branching.submodularity (lab x l) (lab x p) (lab x q) (lab x (join p q))
    (overlap_pos K) hD (overlap_pos K).le hl hj
    (touching_coarser x hp) (touching_coarser x hq) (touching_join x p q)

/-- Select a large label simultaneously for a finite list of refinements. -/
theorem select [Nonempty Y] (x : Y → Flag K) (p : Widths) {Q : Type*} [Fintype Q]
    (t : Q → Widths) {D : ℝ} (hp : Balanced x p D) (ht : ∀ i, Refines (t i) p) :
    ∃ l, 1 / (2 * (Fintype.card (Bins x p) : ℝ)) ≤ Branching.mass (lab x p) l ∧
      ∀ i, ((Branching.touching (lab x p) (lab x (t i)) l).card : ℝ) ≤
        2 * overlap K * Fintype.card Q * D * Fintype.card (Bins x (t i)) /
          Fintype.card (Bins x p) :=
  Branching.select_partition (lab x p) (fun i => lab x (t i)) (overlap_pos K) hp
    (fun i => touching_coarser x (ht i))

end Projective.Cells
