module

public import Scale
public import Nets

/-!
# From a private projective query to an affine line

Project the query covector orthogonally off its own site. The loss in absolute
overlap is at most the own amplitude. For the angular cost the useful extra
factor is the sine of the own angle, which controls the projected norm.
-/

@[expose] public section
noncomputable section

namespace Projective.Project

open Shift Nets
open scoped ComplexConjugate

variable {K : Type*} [RCLike K]

def dot (x s : Site K) : K := ∑ i, conj (x.val i) * s.val i

def proj (x s : Site K) (i : Fin 3) : K := conj (x.val i) - dot x s * conj (s.val i)

theorem self_dot (s : Site K) : dot s s = 1 := by
  unfold dot
  simp only [RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_sum,
    s.property, RCLike.ofReal_one]

theorem apply_proj (x s t : Site K) :
    ∑ k, proj x s k * t.val k = dot x t - dot x s * dot s t := by
  unfold proj dot
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem vanish (x s : Site K) : ∑ k, proj x s k * s.val k = 0 := by
  rw [apply_proj, self_dot, mul_one, sub_self]

theorem proj_sq (x s : Site K) : ∑ k, ‖proj x s k‖ ^ 2 = 1 - amp x s ^ 2 := by
  have hstar (i : Fin 3) : conj (proj x s i) =
      x.val i - conj (dot x s) * s.val i := by
    unfold proj
    rw [map_sub, map_mul, starRingEnd_self_apply, starRingEnd_self_apply]
  have hdot : dot s x = conj (dot x s) := by
    unfold dot
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_mul, starRingEnd_self_apply, mul_comm]
  apply RCLike.ofReal_injective (K := K)
  rw [RCLike.ofReal_sum, RCLike.ofReal_sub, RCLike.ofReal_one, RCLike.ofReal_pow]
  calc
    _ = ∑ i, proj x s i * conj (proj x s i) := by
      simp only [RCLike.mul_conj, RCLike.ofReal_pow]
    _ = (∑ i, proj x s i * x.val i) -
        conj (dot x s) * (∑ i, proj x s i * s.val i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hstar]
      ring
    _ = _ := by
      rw [vanish, mul_zero, sub_zero, apply_proj, self_dot, hdot, RCLike.mul_conj]
      rfl

theorem gap_proj (x s t : Site K) :
    amp x t - amp x s ≤ ‖∑ i, proj x s i * t.val i‖ := by
  rw [apply_proj]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_mul]
  exact sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg _) (amp_le_one s t)) _

/-- The common quantitative consequence of the two objective margins. -/
def Controls (cost : Site K → Site K → ℝ) : Prop :=
  ∀ (x s t : Site K) (ε : ℝ), 0 < ε → cost x s + ε / 2 < cost x t →
    ε / 16 * Real.sqrt (1 - amp x s ^ 2) < amp x t - amp x s

theorem amp_controls : Controls (@amp K _) := by
  intro x s t ε hε h
  have hs : Real.sqrt (1 - amp x s ^ 2) ≤ 1 :=
    (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [sq_nonneg (amp x s)]⟩)
  linarith only [h, hε, mul_le_mul_of_nonneg_left hs hε.le]

private theorem half_sine {u : ℝ} (hu : 0 ≤ u) (hp : u ≤ Real.pi / 2) :
    u / 2 ≤ Real.sin u := by
  have h : 1 / (2 : ℝ) ≤ 2 / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  linarith only [mul_le_mul_of_nonneg_right h hu, Real.mul_le_sin hu hp]

theorem far_controls : Controls (@far K _) := by
  intro x s t ε hε h
  let u := Real.arccos (amp x s)
  let v := Real.arccos (amp x t)
  have hv : 0 ≤ v := Real.arccos_nonneg _
  have hu : u ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (amp_nonneg x s)
  change -u + ε / 2 < -v at h
  have hu0 : 0 < u := by linarith
  have h₁ : u / 4 ≤ Real.sin ((u + v) / 2) :=
    (show u / 4 ≤ (u + v) / 2 / 2 by linarith).trans
      (half_sine (by linarith) (by linarith))
  have h₂ : ε / 8 < Real.sin ((u - v) / 2) :=
    (show ε / 8 < (u - v) / 2 / 2 by linarith).trans_le
      (half_sine (by linarith) (by linarith))
  have hprod := mul_lt_mul_of_pos_left h₂ (by linarith : 0 < u / 4)
  have hprod' := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ Real.sin ((u - v) / 2))
  have hsin : Real.sqrt (1 - amp x s ^ 2) ≤ u := by
    rw [← Real.sin_arccos]
    exact Real.sin_le hu0.le
  have hc : Real.cos u = amp x s :=
    Real.cos_arccos (by linarith [amp_nonneg x s]) (amp_le_one x s)
  have hd : Real.cos v = amp x t :=
    Real.cos_arccos (by linarith [amp_nonneg x t]) (amp_le_one x t)
  linarith only [mul_le_mul_of_nonneg_left hsin hε.le, hprod, hprod',
    Real.cos_sub_cos u v, hc, hd]

abbrev Frame := Equiv.Perm (Fin 3)

def InChart (e : Frame) (s : Site K) : Prop :=
  ∀ i, ‖s.val i‖ ≤ ‖s.val (e 2)‖

theorem chart_nonzero {e : Frame} {s : Site K} (h : InChart e s) : s.val (e 2) ≠ 0 := by
  intro hz
  have hzero (i : Fin 3) : s.val i = 0 := by
    have hi := h i
    rw [hz, norm_zero] at hi
    exact norm_eq_zero.mp (le_antisymm hi (norm_nonneg _))
  have hs := s.property
  simp [hzero] at hs

def raw (e : Frame) (x s : Site K) : NormalFlag K :=
  ⟨s.val (e 0) / s.val (e 2), s.val (e 1) / s.val (e 2),
    proj x s (e 0), proj x s (e 1)⟩

theorem raw_size (e : Frame) (x s : Site K) :
    Shift.length (raw e x s) ≤ Real.sqrt (1 - amp x s ^ 2) := by
  unfold Shift.length
  apply Real.sqrt_le_sqrt
  rw [← proj_sq, ← Equiv.sum_comp e (fun i => ‖proj x s i‖ ^ 2), Fin.sum_univ_three]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem raw_identity (e : Frame) (x s y t : Site K) (hs : InChart e s) (ht : InChart e t) :
    evaluate (raw e x s) (raw e y t) * t.val (e 2) = ∑ i, proj x s i * t.val i := by
  have hzero := vanish x s
  rw [← Equiv.sum_comp e (fun i => proj x s i * s.val i), Fin.sum_univ_three] at hzero
  rw [← Equiv.sum_comp e (fun i => proj x s i * t.val i), Fin.sum_univ_three]
  have hsum : proj x s (e 0) * (s.val (e 0) / s.val (e 2)) +
      proj x s (e 1) * (s.val (e 1) / s.val (e 2)) = -proj x s (e 2) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff (chart_nonzero hs),
      neg_mul]
    exact eq_neg_of_add_eq_zero_left hzero
  unfold evaluate raw
  dsimp
  rw [mul_sub, mul_sub, sub_add_sub_comm, hsum, sub_neg_eq_add, add_mul, add_mul,
    mul_assoc, mul_assoc (proj x s (e 1)), div_mul_cancel₀ _ (chart_nonzero ht),
    div_mul_cancel₀ _ (chart_nonzero ht)]

/-- If there are no other sites, the projected normal may vanish.
A fixed normal through the same point covers this degenerate case. -/
def guardNormal (p : NormalFlag K) : NormalFlag K := by
  classical
  exact if p.A ≠ 0 ∨ p.B ≠ 0 then p else ⟨p.x, p.y, 1, 0⟩

def line (p : NormalFlag K) : NormalFlag K := Shift.normalize (guardNormal p)

theorem line_point (p : NormalFlag K) : (line p).x = p.x ∧ (line p).y = p.y := by
  unfold line Shift.normalize guardNormal
  split <;> exact ⟨rfl, rfl⟩

theorem line_unit (p : NormalFlag K) : ‖(line p).A‖ ^ 2 + ‖(line p).B‖ ^ 2 = 1 := by
  apply normalize_unit
  unfold guardNormal
  split
  · assumption
  · exact Or.inl one_ne_zero

theorem line_gap (p q : NormalFlag K) {δ : ℝ} (hδ : 0 < δ)
    (h : δ * Shift.length p < ‖evaluate p q‖) :
    δ < ‖evaluate (line p) (line q)‖ := by
  have hp : p.A ≠ 0 ∨ p.B ≠ 0 := by
    by_contra! he
    have hpos : 0 < ‖evaluate p q‖ :=
      lt_of_le_of_lt (mul_nonneg hδ.le (Real.sqrt_nonneg _)) h
    simp [evaluate, he.1, he.2] at hpos
  have heq : evaluate (line p) (line q) = evaluate p q / (Shift.length p : K) := by
    rw [evaluate, (line_point q).1, (line_point q).2, line, guardNormal, ite_eq_left hp]
    change p.A / (Shift.length p : K) * (q.x - p.x) +
      p.B / (Shift.length p : K) * (q.y - p.y) = _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    rfl
  have hl : 0 < Shift.length p := Real.sqrt_pos.mpr (normal_sq_pos p hp)
  rw [heq, norm_div, RCLike.norm_of_nonneg hl.le, lt_div_iff₀ hl]
  exact h

theorem chart_family {cost : Site K → Site K → ℝ} (hc : Controls cost)
    {ε : ℝ} (hε : 0 < ε) {ι : Type*} (x s : ι → Site K)
    (e : Frame) (hchart : ∀ i, InChart e (s i))
    (hsep : ∀ i j, i ≠ j → cost (x i) (s i) + ε / 2 < cost (x i) (s j)) :
    UnitFamily (fun i => line (raw e (x i) (s i))) (ε / 16) := by
  refine ⟨fun i => line_unit _, fun i => ?_, fun i j hij => ?_⟩
  · rw [(line_point _).1, (line_point _).2]
    have hpos := norm_pos_iff.mpr (chart_nonzero (hchart i))
    constructor
    · change ‖(s i).val (e 0) / (s i).val (e 2)‖ ≤ 1
      rw [norm_div, div_le_iff₀ hpos, one_mul]
      exact hchart i _
    · change ‖(s i).val (e 1) / (s i).val (e 2)‖ ≤ 1
      rw [norm_div, div_le_iff₀ hpos, one_mul]
      exact hchart i _
  · have hδ : 0 < ε / 16 := by linarith
    apply line_gap _ _ hδ
    calc
      _ ≤ ε / 16 * Real.sqrt (1 - amp (x i) (s i) ^ 2) :=
        mul_le_mul_of_nonneg_left (raw_size _ _ _) hδ.le
      _ < amp (x i) (s j) - amp (x i) (s i) := hc _ _ _ _ hε (hsep i j hij)
      _ ≤ ‖∑ k, proj (x i) (s i) k * (s j).val k‖ := gap_proj _ _ _
      _ ≤ _ := by
        rw [← raw_identity e (x i) (s i) (x j) (s j) (hchart i) (hchart j), norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (coord_le _ _)

theorem choose_chart (s : Site K) :
    ∃ k : Fin 3, InChart (Equiv.swap 2 k) s := by
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun j => ‖s.val j‖) Finset.univ_nonempty
  refine ⟨k, fun i => ?_⟩
  rw [Equiv.swap_apply_left]
  exact hk i (Finset.mem_univ i)

theorem finite_transfer {cost : Site K → Site K → ℝ} (hc : Controls cost)
    {ε M : ℝ} (hε : 0 < ε)
    (hflag : ∀ n : ℕ, ∀ z : Fin n → NormalFlag K,
      UnitFamily z (ε / 16) → (n : ℝ) ≤ M)
    (A : Finset (Site K)) (f : Site K → Site K)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → cost i (f i) + ε / 2 < cost i (f j)) :
    (A.card : ℝ) ≤ 3 * M := by
  classical
  obtain ⟨c, hc'⟩ := Classical.axiomOfChoice (fun x => choose_chart (f x))
  let B (k : Fin 3) := A.filter (fun x => c x = k)
  have hB (k : Fin 3) : ((B k).card : ℝ) ≤ M := by
    let g := (B k).equivFin.symm
    let x := fun i => (g i).val
    have hi (i : Fin (B k).card) : x i ∈ A ∧ c (x i) = k :=
      Finset.mem_filter.mp (g i).property
    have hchart (i : Fin (B k).card) : InChart (Equiv.swap 2 k) (f (x i)) := by
      rw [← (hi i).2]
      exact hc' (x i)
    have hs (i j : Fin (B k).card) (hij : i ≠ j) :
        cost (x i) (f (x i)) + ε / 2 < cost (x i) (f (x j)) :=
      hsep _ (hi i).1 _ (hi j).1 (fun he => hij (g.injective (Subtype.ext he)))
    exact hflag _ _ (chart_family hc hε x (fun i => f (x i)) _ hchart hs)
  have hsum : ∑ k, (B k).card = A.card := by
    simpa only [Finset.mem_univ, Finset.filter_true] using
      Finset.sum_card_fiberwise_eq_card_filter A Finset.univ c
  rw [← hsum, Nat.cast_sum]
  calc
    _ ≤ ∑ _k : Fin 3, M := Finset.sum_le_sum (fun k _ => hB k)
    _ = 3 * M := by simp

/-- The three chart counts and the scale factor sixteen cost only η/2 in
the exponent, uniformly in the finite family. -/
theorem isolation_of_flags {cost : Site K → Site K → ℝ} {p : ℝ}
    (hc : Controls cost) (h : FlagUpper K p) : IsolationBound cost p := by
  intro η hη
  have ha := half_pos hη
  obtain ⟨δ₀, hδ₀, hflag⟩ := h (η / 2) ha
  let C := 3 * (16 : ℝ) ^ (p + η / 2)
  have hC : 0 < C := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨min (16 * δ₀) (1 / (C ^ (η / 2)⁻¹)), lt_min (mul_pos (by norm_num) hδ₀)
    (one_div_pos.mpr (Real.rpow_pos_of_pos hC _)), ?_⟩
  intro ε hε hcut A f hsep
  obtain ⟨hsmall, hscale⟩ := lt_min_iff.mp hcut
  have hbound := hflag (ε / 16) (by linarith) (by linarith)
  calc
    (A.card : ℝ) ≤ 3 * (1 / (ε / 16)) ^ (p + η / 2) :=
      finite_transfer hc hε hbound A f hsep
    _ = C * (1 / ε) ^ (p + η / 2) := by
      have hratio : 1 / (ε / 16) = 16 * (1 / ε) := by
        rw [div_div_eq_mul_div, one_mul, mul_one_div]
      rw [hratio, Real.mul_rpow (by norm_num) (one_div_pos.mpr hε).le, ← mul_assoc]
    _ ≤ (1 / ε) ^ (p + η / 2 + η / 2) := absorb_factor _ hC ha hε hscale
    _ = (1 / ε) ^ (p + η) := by rw [add_assoc, add_halves]

theorem site_nonempty : Nonempty (Site K) := by
  refine ⟨⟨![(1 : K), 0, 0], ?_⟩⟩
  rw [Fin.sum_univ_three]
  change ‖(1 : K)‖ ^ 2 + ‖(0 : K)‖ ^ 2 + ‖(0 : K)‖ ^ 2 = 1
  simp

end Projective.Project

namespace Projective

variable {K : Type*} [RCLike K] {p : ℝ}

theorem amp_isolation_of_flags (h : FlagUpper K p) : IsolationBound (@amp K _) p :=
  Project.isolation_of_flags Project.amp_controls h

theorem far_isolation_of_flags (h : FlagUpper K p) : IsolationBound (@far K _) p :=
  Project.isolation_of_flags Project.far_controls h

theorem amp_upper_of_flags (h : FlagUpper K p) : Upper (Keeps (@amp K _)) p := by
  have : Nonempty (Site K) := Project.site_nonempty
  exact upper_of_polynomial_nets _ _ (amp_polynomial_nets K) (amp_isolation_of_flags h)

theorem far_upper_of_flags (h : FlagUpper K p) : Upper (Keeps (@far K _)) p := by
  have : Nonempty (Site K) := Project.site_nonempty
  exact upper_of_polynomial_nets _ _ (far_polynomial_nets K) (far_isolation_of_flags h)

#print axioms Project.finite_transfer
#print axioms amp_isolation_of_flags
#print axioms far_isolation_of_flags
#print axioms amp_upper_of_flags
#print axioms far_upper_of_flags

end Projective
