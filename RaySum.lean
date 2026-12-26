module

public import Shift

/-!
# Simultaneous averaging over horizontal translates

The finite set is an index set, so repeated step sizes are allowed.
At each insertion, average every previous test function over the new
integer translate. This implements independent uniform sampling without
introducing a probability space.
-/

@[expose] public section
noncomputable section
namespace Projective.Ray
open Finset

theorem horizontal_sum {V : Type*} [DecidableEq V] (S : Finset V)
    (t : V → ℝ) {T : ℝ}
    {N : ℕ} (hN : 0 < (N : ℝ))
    (ht : ∀ v ∈ S, 0 ≤ t v ∧ t v ≤ T)
    (g : V → ℝ → ℝ)
    (hg : ∀ v ∈ S, ∀ x : ℝ, 0 ≤ x → x ≤ N * (S.card : ℝ) * T →
      -1 ≤ g v x ∧ g v x ≤ 2) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ N * (S.card : ℝ) * T ∧
      (N : ℝ) * ∑ v ∈ S, (g v x - g v (x + t v)) ≤ 3 * S.card := by
  induction S using Finset.induction_on generalizing g with
  | empty => exact ⟨0, le_rfl, by simp, by simp⟩
  | @insert a S ha ih =>
    have ta := ht a (mem_insert_self _ _)
    have hx' (x : ℝ) (x₁ : 0 ≤ x) (x₂ : x ≤ N * (S.card : ℝ) * T)
        (i : ℕ) (hi : i ≤ N) :
        0 ≤ x + i * t a ∧ x + i * t a ≤ N * ((insert a S).card : ℝ) * T := by
      refine ⟨add_nonneg x₁ (mul_nonneg (Nat.cast_nonneg _) ta.1), ?_⟩
      rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hh := mul_le_mul (Nat.cast_le.mpr hi : (i : ℝ) ≤ N) ta.2 ta.1 hN.le
      linarith only [x₂, hh]
    let G (v : V) (x : ℝ) := (∑ i ∈ range N, g v (x + i * t a)) / (N : ℝ)
    have hG (v : V) (hv : v ∈ S) (x : ℝ) (x₁ : 0 ≤ x)
        (x₂ : x ≤ N * (S.card : ℝ) * T) : -1 ≤ G v x ∧ G v x ≤ 2 := by
      have hb (i : ℕ) (hi : i ∈ range N) :=
        let h := hx' x x₁ x₂ i (mem_range.mp hi).le
        hg v (mem_insert_of_mem hv) _ h.1 h.2
      constructor
      · apply (le_div_iff₀ hN).mpr
        have hh := sum_le_sum fun i hi => (hb i hi).1
        simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm (-1 : ℝ)] using hh
      · apply (div_le_iff₀ hN).mpr
        have hh := sum_le_sum fun i hi => (hb i hi).2
        simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm (2 : ℝ)] using hh
    obtain ⟨x, x₁, x₂, hx⟩ := ih (fun v hv => ht v (mem_insert_of_mem hv)) G hG
    let X (i : ℕ) := x + i * t a
    let d (i : ℕ) (v : V) := g v (X i) - g v (X i + t v)
    have hS : ∑ i ∈ range N, ∑ v ∈ S, d i v ≤ 3 * S.card := by
      rw [sum_comm]
      rw [mul_sum] at hx
      refine le_trans (le_of_eq (sum_congr rfl (fun v _ => ?_))) hx
      simp only [G, d, X, mul_sub, mul_div_cancel₀ _ hN.ne', sum_sub_distrib]
      simp only [add_right_comm x (t v)]
    have ha' : ∑ i ∈ range N, d i a ≤ 3 := by
      have htel : ∑ i ∈ range N, d i a = g a (X 0) - g a (X N) := by
        rw [← sum_range_sub' (fun i => g a (X i)) N]
        apply sum_congr rfl
        intro i _
        simp only [d, X, Nat.cast_succ, add_mul, one_mul, add_assoc]
      rw [htel]
      have hb (i : ℕ) (hi : i ≤ N) :=
        let h := hx' x x₁ x₂ i hi
        hg a (mem_insert_self _ _) _ h.1 h.2
      unfold X
      linarith only [(hb 0 (Nat.zero_le _)).2, (hb N le_rfl).1]
    have htot : ∑ i ∈ range N, (N : ℝ) * ∑ v ∈ insert a S, d i v ≤
        ∑ _i ∈ range N, 3 * ((insert a S).card : ℝ) := by
      rw [← mul_sum]
      simp only [sum_insert ha, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      apply mul_le_mul_of_nonneg_left _ hN.le
      linarith only [hS, ha']
    obtain ⟨i, hi, hb⟩ := exists_le_of_sum_le
      (nonempty_range_iff.mpr (Nat.cast_pos.mp hN).ne') htot
    have h := hx' x x₁ x₂ i (mem_range.mp hi).le
    exact ⟨X i, h.1, h.2, hb⟩

private theorem rectangle {N : ℕ} (g : ℕ → ℕ → ℝ)
    (hg : ∀ i ≤ N, ∀ j ≤ N, -1 ≤ g i j ∧ g i j ≤ 2)
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) :
    ∑ u ∈ range N ×ˢ range N,
      ((1+m) * (g u.1 (u.2+1) - g u.1 u.2) +
        m * (g u.1 u.2 - g (u.1+1) u.2)) ≤ 9 * N := by
  have h₁ : ∑ i ∈ range N, ∑ j ∈ range N, (g i (j+1) - g i j) ≤ (N : ℝ) * 3 := by
    apply (sum_le_card_nsmul _ _ 3 ?_).trans (by simp [nsmul_eq_mul])
    intro i hi
    rw [sum_range_sub]
    linarith only [(hg i (mem_range.mp hi).le N le_rfl).2,
      (hg i (mem_range.mp hi).le 0 (Nat.zero_le _)).1]
  have h₂ : ∑ i ∈ range N, ∑ j ∈ range N, (g i j - g (i+1) j) ≤ (N : ℝ) * 3 := by
    rw [sum_comm]
    apply (sum_le_card_nsmul _ _ 3 ?_).trans (by simp [nsmul_eq_mul])
    intro j hj
    rw [sum_range_sub' (fun i => g i j)]
    linarith only [(hg 0 (Nat.zero_le _) j (mem_range.mp hj).le).2,
      (hg N le_rfl j (mem_range.mp hj).le).1]
  rw [sum_product]
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 1+m),
    mul_le_mul_of_nonneg_left h₂ hm,
    mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]

/-- One horizontal starting point and one pair of exponents work for all k.
The permitted error per triple is E. -/
theorem simultaneous {N K : ℕ} {m T E : ℝ} (hN : 0 < (N : ℝ))
    (hm : 0 ≤ m) (hm' : m ≤ 1)
    (t : ℕ → ℕ → ℕ → ℝ)
    (ht : ∀ i < N, ∀ j < N, ∀ k ≤ K, 0 ≤ t i j k ∧ t i j k ≤ T)
    (g c : ℝ → ℕ → ℕ → ℕ → ℝ)
    (hg : ∀ x : ℝ, 0 ≤ x → x ≤ N * ((N : ℝ) * N * (K+1 : ℝ)) * T →
      ∀ i ≤ N, ∀ j ≤ N, ∀ k ≤ K, -1 ≤ g x i j k ∧ g x i j k ≤ 2)
    (hc : ∀ x : ℝ, 0 ≤ x → x ≤ N * ((N : ℝ) * N * (K+1 : ℝ)) * T →
      ∀ i < N, ∀ j < N, ∀ k ≤ K, 0 ≤ c x i j k ∧
        c x i j k ≤ (1+m) * (g x i (j+1) k - g x i j k) +
          m * (g x i j k - g x (i+1) j k) +
          (g x i j k - g (x + t i j k) i j k) + E) :
    ∃ (x : ℝ) (i j : ℕ), 0 ≤ x ∧ x ≤ N * ((N : ℝ) * N * (K+1 : ℝ)) * T ∧
      i < N ∧ j < N ∧ ∀ k ≤ K, c x i j k ≤ (K+1 : ℝ) * (12 / N + E) := by
  let U := range N ×ˢ range N
  let S := U ×ˢ range (K+1)
  let t' (v : (ℕ × ℕ) × ℕ) := t v.1.1 v.1.2 v.2
  let g' (v : (ℕ × ℕ) × ℕ) (x : ℝ) := g x v.1.1 v.1.2 v.2
  have card : (S.card : ℝ) = (N : ℝ) * N * (K + 1 : ℝ) := by
    simp only [S, U, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have mem (v : (ℕ × ℕ) × ℕ) (hv : v ∈ S) : v.1.1 < N ∧ v.1.2 < N ∧ v.2 ≤ K := by
    simp only [S, U, mem_product, mem_range, Nat.lt_succ_iff] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩
  obtain ⟨x, hx₀, hx₁, hx⟩ := horizontal_sum S t' hN
    (fun v hv => ht _ (mem v hv).1 _ (mem v hv).2.1 _ (mem v hv).2.2) g'
    (fun v hv x hx₀ hx₁ => hg x hx₀ (hx₁.trans_eq (by rw [card]))
      _ (mem v hv).1.le _ (mem v hv).2.1.le _ (mem v hv).2.2)
  rw [card] at hx₁ hx
  let R (v : (ℕ × ℕ) × ℕ) :=
    (1+m) * (g x v.1.1 (v.1.2+1) v.2 - g' v x) +
      m * (g' v x - g x (v.1.1+1) v.1.2 v.2)
  have hr : ∑ v ∈ S, R v ≤ (K+1 : ℝ) * (9*N) := by
    unfold S
    rw [sum_product, sum_comm]
    apply (sum_le_card_nsmul _ _ (9*(N : ℝ)) ?_).trans
      (by simp [nsmul_eq_mul])
    intro k hk
    exact rectangle (fun i j => g x i j k)
      (fun i hi j hj => hg x hx₀ hx₁ i hi j hj k
        (Nat.lt_succ_iff.mp (mem_range.mp hk))) hm hm'
  have hc' (v : (ℕ × ℕ) × ℕ) (hv : v ∈ S) :=
    hc x hx₀ hx₁ _ (mem v hv).1 _ (mem v hv).2.1 _ (mem v hv).2.2
  have htot : ∑ u ∈ U, ∑ k ∈ range (K+1), c x u.1 u.2 k ≤
      ∑ _u ∈ U, (K+1 : ℝ) * (12 / N + E) := by
    have hcc : ∑ v ∈ S, c x v.1.1 v.1.2 v.2 ≤
        ∑ v ∈ S, (R v + (g' v x - g' v (x + t' v)) + E) :=
      sum_le_sum fun v hv => (hc' v hv).2
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card] at hcc
    unfold S at hcc
    rw [sum_product] at hcc
    refine hcc.trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hU : (U.card : ℝ) = (N : ℝ) * N := by simp [U]
    rw [hU]
    apply (mul_le_mul_iff_of_pos_left hN).mp
    have he : (N : ℝ) * (N * N * ((K + 1 : ℝ) * (12 / N + E))) =
        (N : ℝ) * N * (K+1 : ℝ) * (12 + N * E) := by
      rw [show (N : ℝ) * (N * N * ((K+1 : ℝ) * (12/N + E))) =
        (N : ℝ) * N * (K+1 : ℝ) * (N * (12 / N + E)) by ring,
        mul_add (N : ℝ), mul_div_cancel₀ _ hN.ne']
    linarith only [mul_le_mul_of_nonneg_left hr hN.le, hx, he]
  have hu : U.Nonempty := by
    have hn := nonempty_range_iff.mpr (Nat.cast_pos.mp hN).ne'
    exact hn.product hn
  obtain ⟨⟨i,j⟩, hj, h⟩ := exists_le_of_sum_le hu htot
  have h' := mem_product.mp hj
  refine ⟨x, i, j, hx₀, hx₁, mem_range.mp h'.1, mem_range.mp h'.2, fun k hk => ?_⟩
  exact (single_le_sum (f := c x i j)
    (fun k hk' => (hc' ((i,j),k) (mem_product.mpr ⟨hj, hk'⟩)).1)
    (mem_range.mpr (Nat.lt_succ_iff.mpr hk))).trans h

end Projective.Ray
