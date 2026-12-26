module

public import Model
public import Shift

/-!
# From affine unit normals to projective unit representatives

The Hermitian query is the conjugate of the linear equation. Its pairing with
a homogenized point gives the original residual before normalization.
-/

@[expose] public section
noncomputable section

namespace Projective.Lift

open Shift
open scoped ComplexConjugate

variable {K : Type*} [RCLike K] {ι : Type*}

def sq (v : Fin 3 → K) : ℝ := ∑ k, ‖v k‖ ^ 2

def unit (v : Fin 3 → K) (hv : 0 < sq v) : Site K := by
  refine ⟨fun k => v k / (Real.sqrt (sq v) : K), ?_⟩
  rw [Fin.sum_univ_three]
  simp only [norm_div, RCLike.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, ← add_div]
  rw [Real.sq_sqrt hv.le]
  have hs : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 = sq v :=
    (Fin.sum_univ_three (fun k => ‖v k‖ ^ 2)).symm
  rw [hs, div_self hv.ne']

theorem amp_unit (u v : Fin 3 → K) (hu : 0 < sq u) (hv : 0 < sq v) :
    amp (unit u hu) (unit v hv) =
      ‖∑ k, star (u k) * v k‖ / (Real.sqrt (sq u) * Real.sqrt (sq v)) := by
  unfold amp unit
  simp only [Fin.sum_univ_three, RCLike.star_def, map_div₀, RCLike.conj_ofReal,
    div_mul_div_comm, ← add_div, norm_div, norm_mul, RCLike.norm_of_nonneg (Real.sqrt_nonneg _)]

def point (p : NormalFlag K) : Fin 3 → K := ![p.x, p.y, 1]

def query (p : NormalFlag K) : Fin 3 → K :=
  ![conj p.A, conj p.B, conj (-(p.A * p.x + p.B * p.y))]

theorem pairing (p q : NormalFlag K) :
    (∑ k, star (query p k) * point q k) = evaluate p q := by
  rw [Fin.sum_univ_three]
  change star (star p.A) * q.x + star (star p.B) * q.y +
    star (star (-(p.A * p.x + p.B * p.y))) * 1 = _
  rw [star_star, star_star, star_star]
  unfold evaluate
  ring

theorem point_bounds (p : NormalFlag K) (hbox : ‖p.x‖ ≤ 1 ∧ ‖p.y‖ ≤ 1) :
    0 < sq (point p) ∧ sq (point p) ≤ 3 := by
  have hs : sq (point p) = ‖p.x‖ ^ 2 + ‖p.y‖ ^ 2 + 1 := by
    unfold sq
    rw [Fin.sum_univ_three]
    change ‖p.x‖ ^ 2 + ‖p.y‖ ^ 2 + ‖(1 : K)‖ ^ 2 = _
    rw [norm_one, one_pow]
  rw [hs]
  constructor
  · linarith [sq_nonneg ‖p.x‖, sq_nonneg ‖p.y‖]
  · linarith [pow_le_pow_left₀ (norm_nonneg p.x) hbox.1 2,
      pow_le_pow_left₀ (norm_nonneg p.y) hbox.2 2]

theorem query_bounds (p : NormalFlag K) (hu : ‖p.A‖ ^ 2 + ‖p.B‖ ^ 2 = 1)
    (hbox : ‖p.x‖ ≤ 1 ∧ ‖p.y‖ ≤ 1) :
    0 < sq (query p) ∧ sq (query p) ≤ 3 := by
  have hb : ‖p.A * p.x + p.B * p.y‖ ≤ ‖p.A‖ + ‖p.B‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hbox.1)
      (mul_le_of_le_one_right (norm_nonneg _) hbox.2)
  have hs : sq (query p) = 1 + ‖p.A * p.x + p.B * p.y‖ ^ 2 := by
    unfold sq
    rw [Fin.sum_univ_three]
    change ‖conj p.A‖ ^ 2 + ‖conj p.B‖ ^ 2 + ‖conj (-(p.A * p.x + p.B * p.y))‖ ^ 2 = _
    rw [RCLike.norm_conj, RCLike.norm_conj, RCLike.norm_conj, norm_neg, hu]
  rw [hs]
  constructor
  · exact add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  · nlinarith only [hu, sq_nonneg (‖p.A‖ - ‖p.B‖), pow_le_pow_left₀ (norm_nonneg _) hb 2]

/-- The two normalization factors have product at most three. -/
theorem unit_family_to_sites_third {z : ι → NormalFlag K} {δ : ℝ}
    (h : UnitFamily z δ) (hδ : 0 < δ) :
    ∃ x s : ι → Site K, (∀ i, amp (x i) (s i) = 0) ∧
      ∀ i j, i ≠ j → δ / 3 < amp (x i) (s j) := by
  have hq (i : ι) := query_bounds (z i) (h.unit i) (h.box i)
  have hp (i : ι) := point_bounds (z i) (h.box i)
  refine ⟨fun i => unit (query (z i)) (hq i).1, fun i => unit (point (z i)) (hp i).1,
    fun i => ?_, fun i j hij => ?_⟩
  · rw [amp_unit, pairing]
    simp [evaluate]
  · rw [amp_unit, pairing]
    have hprod : Real.sqrt (sq (query (z i))) * Real.sqrt (sq (point (z j))) ≤ 3 := by
      nlinarith only [(hq i).2, (hp j).2, Real.sq_sqrt (hq i).1.le,
        Real.sq_sqrt (hp j).1.le, sq_nonneg
          (Real.sqrt (sq (query (z i))) - Real.sqrt (sq (point (z j))))]
    apply (lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (hq i).1)
      (Real.sqrt_pos.mpr (hp j).1))).mpr
    apply lt_of_le_of_lt _ (h.gap i j hij)
    exact (mul_le_mul_of_nonneg_left hprod (div_nonneg hδ.le (by norm_num))).trans_eq
      (div_mul_cancel₀ δ (by norm_num : (3 : ℝ) ≠ 0))

theorem unit_family_to_sites {z : ι → NormalFlag K} {δ : ℝ}
    (h : UnitFamily z δ) (hδ : 0 < δ) :
    ∃ x s : ι → Site K, (∀ i, amp (x i) (s i) = 0) ∧
      ∀ i j, i ≠ j → δ / 6 < amp (x i) (s j) := by
  obtain ⟨x, s, hzero, hgap⟩ := unit_family_to_sites_third h hδ
  exact ⟨x, s, hzero, fun i j hij => lt_trans (by linarith) (hgap i j hij)⟩

#print axioms Projective.Lift.pairing
#print axioms Projective.Lift.unit_family_to_sites_third
#print axioms Projective.Lift.unit_family_to_sites

end Projective.Lift
