module

public import BoxPack
public import Combine

/-!
# A single incidence estimate handles both objectives

A d² gap in probability at amplitude r costs at most a constant times
(r/d)^n occupants per product box. Here n is one for the real field and
three for the complex field. Since n ≤ p, this cost is paid for by
passing from the incidence scale r to the desired scale d.
-/

@[expose] public section
namespace Projective
open Chart

variable {K : Type} [RCLike K] {p : ℝ} {n : ℕ}

theorem Incidence.near (h : Incidence K p) (hp : PairPack K n) (hn : (n : ℝ) ≤ p) :
    Near K p := by
  intro ζ hζ
  obtain ⟨C, hC, count⟩ := h ζ hζ
  obtain ⟨P, hP, packed⟩ := pack_boxes hp
  refine ⟨C * P, mul_pos hC hP, ?_⟩
  intro ι _ s x e d r hd hdr hr' hs hb ha hg
  have hr := hd.trans_le hdr
  have small (i : ι) : Small e r (x i) (s i) :=
    ⟨hs i, hb i, (ha i).1, (ha i).2⟩
  have cross (i j : ι) : r ≤ amp (x i) (s j) := by
    by_cases hij : i = j
    · subst j
      exact (ha i).1
    · have he := hg i j hij
      unfold born at he
      apply (ha i).1.trans
      apply (sq_le_sq₀ (Nets.amp_nonneg _ _) (Nets.amp_nonneg _ _)).mp
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans he.le
  have hbound := count r (P * (1 / (d/r)) ^ n) hr (by linarith) (by positivity) ι
    (fun i => flag e (x i) (s i)) (fun i => line e (x i))
    (fun i => ⟨norm_a_le (hs i), norm_b_le (hs i), (small i).slope⟩)
    (fun i => (small i).shift)
    (fun i j => (small i).miss (x j) (hs j) (cross i j))
    (packed ι s x e d r hd hdr hr' small hg)
  have hpow : (1 / (d/r)) ^ n ≤ (1 / (d/r)) ^ (p + ζ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      ((one_le_div (div_pos hd hr)).mpr ((div_le_one hr).mpr hdr))
      (hn.trans (le_add_of_nonneg_right hζ.le))
  refine hbound.trans ?_
  rw [show 1/d = 1/(d/r) * (1/r) by field_simp, Real.mul_rpow (by positivity) (by positivity),
    ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

theorem Incidence.bands (h : Incidence K p) (hp : PairPack K n) (hn : (n : ℝ) ≤ p) :
    PositiveBandBound K p := bands_of_near hp hn (h.near hp hn)

/-- No independent positive-band hypothesis remains. -/
theorem from_incidence (hr : Incidence ℝ (3 / 2)) (hc : Incidence ℂ 3) :
    Theorem1 ∧ Theorem2 ∧ Theorem7 :=
  from_incidence_and_bands hr.test hc.test
    (hr.bands real_pairPack (by norm_num)) (hc.bands complex_pairPack (by norm_num))

#print axioms from_incidence

end Projective
