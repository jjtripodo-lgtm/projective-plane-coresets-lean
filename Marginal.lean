module

public import Shift

/-!
# Lower bound from occupied pairs of marginal cells

Remove indices in small fibers of either label map. Each surviving index
certifies a full rectangle in the original incidence matrix. A matrix entry
occurs in at most as many rectangles as the size of its joint label class.
-/

noncomputable section
namespace Projective.HighLow

open Finset

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

private def fiber (a : ι → α) (k : ι) : Finset ι :=
  univ.filter fun i => a i = a k

private def small (a : ι → α) : Finset ι :=
  univ.filter fun k => 4 * Fintype.card α * (fiber a k).card < Fintype.card ι

private theorem small_card (a : ι → α) (hi : Nonempty ι) : 4 * (small a).card ≤ Fintype.card ι := by
  let _ : Nonempty α := hi.map a
  have bound (x : α) :
      Fintype.card α * (4 * ((small a).filter fun i => a i = x).card) ≤ Fintype.card ι := by
    by_cases h : ((small a).filter fun i => a i = x).Nonempty
    · obtain ⟨k, hk⟩ := h
      obtain ⟨hk', he⟩ := mem_filter.mp hk
      have hsub : ((small a).filter fun i => a i = x) ⊆ fiber a k := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans he.symm⟩
      rw [mul_left_comm, ← mul_assoc]
      exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans (mem_filter.mp hk').2.le
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hs := sum_le_card_nsmul univ _ _ (fun x _ => bound x)
  rw [← mul_sum, ← mul_sum, sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem (fun i _ => mem_univ (a i)), card_univ, smul_eq_mul] at hs
  exact Nat.le_of_mul_le_mul_left hs Fintype.card_pos

private def rectangle (a : ι → α) (b : ι → β) (B : ι → ι → ℝ) (k : ι) : ℝ :=
  ∑ i ∈ fiber a k, ∑ j ∈ fiber b k, B i j

omit [Fintype α] [Fintype β] in
private theorem rectangle_sum (a : ι → α) (b : ι → β) (B : ι → ι → ℝ)
    (M : ℝ) (hb : ∀ i j, 0 ≤ B i j)
    (hj : ∀ x y, ((univ.filter (fun i => a i = x ∧ b i = y)).card : ℝ) ≤ M) :
    ∑ k, rectangle a b B k ≤ M * (∑ i, ∑ j, B i j) := by
  calc
    _ = ∑ k, ∑ i, ∑ j, if a k = a i ∧ b k = b j then B i j else 0 := by
      simp only [rectangle, fiber, sum_filter, ite_and, sum_ite_irrel, sum_const_zero, eq_comm]
    _ = ∑ i, ∑ j, ∑ k, if a k = a i ∧ b k = b j then B i j else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hj _ _) (hb i j)

/-- If the two labels of some index occur, the corresponding rectangle
contributes at least L per entry. The two marginal fibers are unrestricted. -/
public theorem marginal_lower (a : ι → α) (b : ι → β) (B : ι → ι → ℝ)
    (L M : ℝ) (hL : 0 ≤ L) (hM : 0 < M) (hb : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i j k, a i = a k → b j = b k → L ≤ B i j)
    (hj : ∀ x y, ((univ.filter (fun i => a i = x ∧ b i = y)).card : ℝ) ≤ M) :
    L * (Fintype.card ι : ℝ) ^ 3 ≤
      32 * (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * M * (∑ i, ∑ j, B i j) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | hι
  · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ => hb i j)
  let G := univ \ (small a ∪ small b)
  have hG : (Fintype.card ι : ℝ) ≤ 2 * G.card := by
    have hc := card_sdiff_add_card_eq_card (subset_univ (small a ∪ small b))
    rw [card_univ] at hc
    have h : Fintype.card ι ≤ 2 * G.card := by
      have hu := card_union_le (small a) (small b)
      have ha := small_card a hι
      have hb' := small_card b hι
      unfold G
      omega
    exact_mod_cast h
  let C := 16 * (Fintype.card α : ℝ) * (Fintype.card β : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  have lower (k : ι) (hk : k ∈ G) :
      L * (Fintype.card ι : ℝ) ^ 2 ≤ C * rectangle a b B k := by
    have hv := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hk).2)
    have ha : Fintype.card ι ≤ 4 * Fintype.card α * (fiber a k).card :=
      le_of_not_gt fun h => hv.1 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hb' : Fintype.card ι ≤ 4 * Fintype.card β * (fiber b k).card :=
      le_of_not_gt fun h => hv.2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hprod : (Fintype.card ι : ℝ) ^ 2 ≤
        (4 * (Fintype.card α : ℝ) * (fiber a k).card) *
        (4 * (Fintype.card β : ℝ) * (fiber b k).card) := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul ha hb'
    refine (mul_le_mul_of_nonneg_left hprod hL).trans ?_
    calc
      _ = C * (∑ _i ∈ fiber a k, ∑ _j ∈ fiber b k, L) := by
        simp only [sum_const, nsmul_eq_mul, C]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
          hs i j k (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hc : ∑ k ∈ G, rectangle a b B k ≤ M * (∑ i, ∑ j, B i j) := by
    refine le_trans ?_ (rectangle_sum a b B M hb hj)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
      sum_nonneg fun i _ => sum_nonneg fun j _ => hb i j
  calc
    _ = (Fintype.card ι : ℝ) * (L * (Fintype.card ι : ℝ) ^ 2) := by ring
    _ ≤ 2 * G.card * (L * (Fintype.card ι : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hG (by positivity)
    _ = 2 * (∑ _k ∈ G, L * (Fintype.card ι : ℝ) ^ 2) := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ 2 * (∑ k ∈ G, C * rectangle a b B k) :=
      mul_le_mul_of_nonneg_left (sum_le_sum lower) zero_le_two
    _ ≤ 2 * (C * (M * (∑ i, ∑ j, B i j))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hC) zero_le_two
    _ = _ := by unfold C; ring

end Projective.HighLow
