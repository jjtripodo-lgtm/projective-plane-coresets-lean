module

public import Shift

/-!
# Counting mutually close flags

Both directed residuals are small for a close pair, so the product of the
horizontal and slope differences is small. Dyadic widths then cover every
neighbor of a fixed flag by a short list of boxes with the same center.
-/

@[expose] public section
noncomputable section

namespace Projective.Shift

open scoped Classical

variable {K : Type} [RCLike K]

def Close (r : ℝ) (p q : Flag K) : Prop :=
  ‖q.a - p.a‖ ≤ 1 ∧ ‖q.c - p.c‖ ≤ 1 ∧
    ‖residual p (intercept p) q‖ ≤ r / ((4 : ℕ) : ℝ) ∧ ‖residual q (intercept q) p‖ ≤ r / ((4 : ℕ) : ℝ)

theorem Close.symm {p q : Flag K} {r : ℝ} (h : Close r p q) : Close r q p :=
  ⟨(norm_sub_rev _ _).trans_le h.1, (norm_sub_rev _ _).trans_le h.2.1,
    h.2.2.2, h.2.2.1⟩

theorem Close.product {p q : Flag K} {r : ℝ} (h : Close r p q) :
    ‖q.a - p.a‖ * ‖q.c - p.c‖ ≤ r / 2 := by
  have hid : (q.a - p.a) * (q.c - p.c) =
      residual p (intercept p) q + residual q (intercept q) p := by
    unfold Shift.residual intercept
    ring
  rw [← norm_mul, hid]
  exact (norm_add_le_of_le h.2.2.1 h.2.2.2).trans (by linarith)

private def boxWidth (r : ℝ) (n : ℕ) : ℝ := min 1 (2 ^ n * r)

private theorem width_bounds {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (n : ℕ) :
    r ≤ boxWidth r n ∧ boxWidth r n ≤ 1 := by
  exact ⟨le_min hr' (le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))), min_le_left _ _⟩

private theorem Close.box {p q : Flag K} {r : ℝ} {k : ℕ} (h : Close r p q)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : (2 : ℝ) ^ k ≤ 1 / r)
    (hk' : 1 / r < (2 : ℝ) ^ (k + 1)) :
    ∃ n < k + 2, InBox p (boxWidth r n) (r / boxWidth r n) r q := by
  have htop : ‖q.a - p.a‖ ≤ boxWidth r (k + 1) :=
    le_min h.1 (h.1.trans ((div_lt_iff₀ hr).mp hk').le)
  have hex : ∃ n, ‖q.a - p.a‖ ≤ boxWidth r n := ⟨k + 1, htop⟩
  have hmax := Nat.find_min' hex htop
  refine ⟨Nat.find hex, Nat.lt_succ_of_le hmax, Nat.find_spec hex, ?_,
    h.2.2.1.trans (by linarith)⟩
  apply (le_div_iff₀ (hr.trans_le (width_bounds hr hr' _).1)).mpr
  cases hn : Nat.find hex with
  | zero =>
    rw [boxWidth, pow_zero, one_mul, min_eq_right hr']
    exact mul_le_of_le_one_left hr.le h.2.1
  | succ n =>
    rw [hn] at hmax
    have hnk : n ≤ k := Nat.le_of_succ_le_succ hmax
    have hp : (2 : ℝ) ^ n * r ≤ 1 :=
      (le_div_iff₀ hr).mp ((pow_le_pow_right₀ (by norm_num) hnk).trans hk)
    have hprev : boxWidth r n < ‖q.a - p.a‖ :=
      lt_of_not_ge (Nat.find_min hex (by rw [hn]; exact Nat.lt_succ_self n))
    rw [boxWidth, min_eq_right hp] at hprev
    have hwidth : boxWidth r (n + 1) ≤ 2 * ‖q.a - p.a‖ := by
      apply (min_le_right _ _).trans
      rw [pow_succ]
      linarith only [hprev]
    linarith only [h.product, mul_le_mul_of_nonneg_left hwidth (norm_nonneg (q.c - p.c))]

theorem close_count {ι : Type} [Fintype ι] (x : ι → Flag K) {r J : ℝ} {k : ℕ}
    (hr : 0 < r) (hr' : r ≤ 1) (hk : (2 : ℝ) ^ k ≤ 1 / r)
    (hk' : 1 / r < (2 : ℝ) ^ (k + 1))
    (hb : ∀ (o : Flag K) (u w : ℝ), 0 < u → 0 < w → u ≤ 1 → w ≤ 1 → u * w = r →
      ((occupants x o u w r).card : ℝ) ≤ J) (i : ι) :
    ((Finset.univ.filter (fun j => Close r (x i) (x j))).card : ℝ) ≤ (k + 2 : ℝ) * J := by
  let B (n : ℕ) := occupants x (x i) (boxWidth r n) (r / boxWidth r n) r
  have hB (n : ℕ) : ((B n).card : ℝ) ≤ J := by
    have hw := width_bounds hr hr' n
    have hu := hr.trans_le hw.1
    exact hb _ _ _ hu (div_pos hr hu) hw.2 ((div_le_one hu).mpr hw.1)
      (mul_div_cancel₀ _ hu.ne')
  have hsub : Finset.univ.filter (fun j => Close r (x i) (x j)) ⊆
      (Finset.range (k + 2)).biUnion B := by
    intro j hj
    obtain ⟨n, hn, hjn⟩ := (Finset.mem_filter.mp hj).2.box hr hr' hk hk'
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn⟩⟩
  refine (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _ J (fun n _ => hB n)).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]

end Projective.Shift
