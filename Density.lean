module

public import Zoom
public import Bounds
public import RoughAt

/-!
# A finite stopping argument for the incidence exponent

Write n r^a for the density. A box that violates regularity contains a
rescaled family of strictly more than twice this density. The number of
indices never increases and the scale stays at most one, so this procedure
stops after finitely many steps. This avoids taking a supremum over boxes,
passing to a subsequence or handling a separate covering at the final scale.
-/

@[expose] public section
namespace Projective
open Shift Zoom

def Regular {K : Type} [RCLike K] {ι : Type} [Fintype ι]
    (x : ι → Flag K) (r a : ℝ) : Prop :=
  ∀ (o : Flag K) (u w : ℝ), 0 < u → 0 < w → u ≤ 1 → w ≤ 1 → r ≤ u*w →
    ((occupants x o u (5*w) (u*w)).card : ℝ) ≤ 2 * Fintype.card ι * (u*w)^a

/-- Existence of one small residual for a regular configuration.
There is no pairwise separation or sparsity hypothesis here. -/
def Touch (K : Type) [RCLike K] (p : ℝ) : Prop :=
  ∀ a : ℝ, p < a → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 → r < r₀ →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → Flag K) (d : ι → K),
      (∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 5) →
      (∀ i, ‖d i - intercept (x i)‖ ≤ 20*r) → Regular x r a →
      ∃ i j, ‖Shift.residual (x i) (d i) (x j)‖ < r

variable {K : Type} [RCLike K] {ι : Type} [Fintype ι]
  {x : ι → Flag K} {d : ι → K} {r a p q : ℝ}

theorem density_stop {H : ℝ} (h : Family x d r H) (ha : 0 ≤ a) (hi : Nonempty ι) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (y : J → Flag K) (g : J → K) (s : ℝ),
      Family y g s H ∧ Regular y s a ∧
      (Fintype.card ι : ℝ) * r^a ≤ (Fintype.card J : ℝ) * s^a := by
  classical
  have hp := h.pos
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / r ^ a) (one_lt_two : (1 : ℝ) < 2)
  have ht : 1 < (2:ℝ)^m * r^a := (div_lt_iff₀ (Real.rpow_pos_of_pos hp _)).mp hm
  clear hm
  induction m generalizing ι r with
  | zero =>
    rw [pow_zero, one_mul] at ht
    exact False.elim (ht.not_ge (Real.rpow_le_one hp.le h.upper ha))
  | succ m ih =>
    by_cases hb : Regular x r a
    · exact ⟨ι, inferInstance, hi, x, d, r, h, hb, le_rfl⟩
    unfold Regular at hb
    push Not at hb
    obtain ⟨o, u, w, hu, hw, hu', hw', hr, hh⟩ := hb
    let S := occupants x o u (5*w) (u*w)
    have hs (i : ι) (his : i ∈ S) : InBox o u (5*w) (u*w) (x i) :=
      (Finset.mem_filter.mp his).2
    have h' := h.restrict S hs hu hw hu' hw' hr
    have huw := mul_pos hu hw
    have hi' : Nonempty S := by
      have : 0 < (S.card : ℝ) := lt_of_le_of_lt (by positivity) hh
      exact (Finset.card_pos.mp (Nat.cast_pos.mp this)).to_subtype
    have gain : 2 * (Fintype.card ι : ℝ) * r^a <
        (Fintype.card S : ℝ) * (r/(u*w))^a := by
      rw [Fintype.card_coe, Real.div_rpow hp.le huw.le, ← mul_div_assoc,
        lt_div_iff₀ (Real.rpow_pos_of_pos huw _)]
      rw [mul_right_comm]
      exact mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hp _)
    have hm' : 1 < (2:ℝ)^m * (r/(u*w))^a := by
      have hcard : (Fintype.card S : ℝ) ≤ Fintype.card ι :=
        Nat.cast_le.mpr (Fintype.card_subtype_le _)
      have hz : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
      apply (mul_lt_mul_iff_right₀ hz).mp
      rw [pow_succ] at ht
      linarith only [mul_lt_mul_of_pos_left ht hz,
        mul_lt_mul_of_pos_left gain (pow_pos (by norm_num : (0:ℝ)<2) m),
        mul_le_mul_of_nonneg_right hcard (show 0 ≤ (2:ℝ)^m * (r/(u*w))^a by positivity)]
    obtain ⟨J, _, hhJ, y, g, s, hhf, hreg, hcount⟩ := ih h' hi' h'.pos hm'
    exact ⟨J, inferInstance, hhJ, y, g, s, hhf, hreg,
      (by linarith only [gain, hcount, show 0 ≤ (Fintype.card ι : ℝ) * r^a by positivity])⟩


theorem Touch.sparse (h : Touch K p) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (coarse : SparseUpper K q) : SparseUpper K p := by
  intro ζ hζ
  obtain ⟨s₀, hs₀, touch⟩ := h (p+ζ) (lt_add_of_pos_right _ hζ)
  obtain ⟨C, hC, rough⟩ := coarse 1 one_pos
  have ha : 0 ≤ p+ζ := by positivity
  refine ⟨C * (1/s₀)^(q+1), by positivity, ?_⟩
  intro r hr hr' I _ z e hb he hg ht
  rcases isEmpty_or_nonempty I with hi | hi
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  have hF : Family z e r 1 := ⟨hr, hr', hb, he, by simpa using hg, ht⟩
  obtain ⟨J, _, _, y, g, s, hf, hreg, hd⟩ := density_stop hF ha hi
  have hs : s₀ ≤ s := by
    by_contra! hs
    obtain ⟨i, j, hlt⟩ := touch s hf.pos hf.upper hs J y g hf.box hf.shift hreg
    exact hlt.not_ge (by simpa using hf.miss i j)
  have hc := rough s hf.pos hf.upper J y g hf.box hf.shift (by simpa using hf.miss) hf.sparse
  rw [Real.div_rpow zero_le_one hr.le, Real.one_rpow, ← mul_div_assoc, mul_one,
    le_div_iff₀ (Real.rpow_pos_of_pos hr _)]
  exact hd.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.rpow_le_one hf.pos.le hf.upper ha)).trans (hc.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (one_div_nonneg.mpr hf.pos.le)
        (one_div_le_one_div_of_le hs₀ hs) (by positivity)) hC.le)))

theorem Incidence.touch (h : Incidence K p) : Touch K p := by
  classical
  intro a ha
  let b := (a-p)/3
  have hhb : 0 < b := by unfold b; linarith
  obtain ⟨C, hC, count⟩ := h b hhb
  refine ⟨min 1 (1 / ((2*C)^b⁻¹)), by positivity, ?_⟩
  intro r hr hr' hcut I _ _ z e hb he hreg
  by_contra! hnone
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos (α := I)
  have hcount := count r (2*n*r^a) hr hr' (by positivity) I z e hb he
    (fun i j => hnone i j) (by
      intro o u w hu hw hu' hw' huw
      have hh := hreg o u w hu hw hu' hw' huw.ge
      rw [huw] at hh
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hh
      intro i hi
      obtain ⟨hi, ha', hc, hd⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi, ha', by linarith, hd⟩)
  obtain ⟨hl, hu⟩ := lt_min_iff.mp hcut
  have hlt : 2*C*(1/r)^(p+b) < (1/r)^a :=
    (absorb_factor (p+b) (by positivity) hhb hr hu).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div hr).mpr hl)
        (by unfold b; linarith))
  have heq : n * r^a * (1/r)^a = n := by
    rw [mul_assoc, ← Real.mul_rpow hr.le (by positivity), mul_one_div_cancel hr.ne',
      Real.one_rpow, mul_one]
  have hbad := mul_lt_mul_of_pos_left hlt (show 0 < n*r^a by positivity)
  change n ≤ _ at hcount
  linarith only [heq, hbad, hcount]

theorem real_incidence_iff : Incidence ℝ (3/2) ↔ Touch ℝ (3/2) :=
  ⟨Incidence.touch, fun h => (h.sparse (by norm_num) (by norm_num) real_sparse_rough).incidence⟩

theorem complex_incidence_iff : Incidence ℂ 3 ↔ Touch ℂ 3 :=
  ⟨Incidence.touch, fun h => (h.sparse (by norm_num) (by norm_num) complex_sparse_rough).incidence⟩

theorem from_touch (hr : Touch ℝ (3/2)) (hc : Touch ℂ 3) :
    Theorem1 ∧ Theorem2 ∧ Theorem7 :=
  from_incidence (real_incidence_iff.mpr hr) (complex_incidence_iff.mpr hc)

end Projective
