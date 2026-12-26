module

public import CellsN

/-!
# Logarithmic form of the two-radius count obstruction

The occupied-count factors at the starting and intermediate radii give
the negative of b+E after taking normalized logarithms. One power of the
scale loss absorbs the fixed constant, one covers the local radius, and
four cover the regularization factor.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells
open Shift

private theorem raw_log {r P t s n₀ p l j a b : ℝ} {d : ℕ}
    (hr : 0 < r) (hP : 0 < P) (h₀ : 0 < n₀) (hp : 0 < p) (hl : 0 < l)
    (hj : 0 < j) (ha : 0 < a) (hb : 0 < b)
    (h : 1 ≤ P * (r^t)^d * (p*l/(n₀*j)) *
      Real.sqrt ((n₀/a)*(n₀/b)/(r^s)^(3*d))) :
    0 ≤ Real.log P + d*(t*Real.log r) +
      (Real.log p + Real.log l - (Real.log n₀ + Real.log j)) +
      ((Real.log n₀ - Real.log a) + (Real.log n₀ - Real.log b) -
        3*d*(s*Real.log r)) / 2 := by
  have hh := Real.log_le_log zero_lt_one h
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hP.ne' (by positivity),
    Real.log_pow, Real.log_rpow hr, Real.log_div (by positivity) (by positivity),
    Real.log_mul hp.ne' hl.ne', Real.log_mul h₀.ne' hj.ne', Real.log_sqrt (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div h₀.ne' ha.ne', Real.log_div h₀.ne' hb.ne', Real.log_pow,
    Real.log_rpow hr, Nat.cast_mul, Nat.cast_ofNat] at hh
  exact hh

variable {K X : Type} [RCLike K] [Fintype X] [Nonempty X]

/-- Exact conversion of the starting and intermediate counts. An arbitrary
positive multiplicative factor appears once as a normalized log loss. -/
theorem log_obstruction (x : X → Flag K) {r P u v t s : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hP : 0 < P)
    (h : let n := N x r hr hr1
         1 ≤ P * (r^t)^dim K *
           (n (u+t) v (u+v+t) * n u (v+t) (u+v+t) /
             (n u v (u+v) * n (u+t) (v+t) (u+v+t))) *
           Real.sqrt ((n u v (u+v) / n (u+s) v (u+v+s)) *
             (n u v (u+v) / n u (v+s) (u+v+s)) / (r^s)^(3*dim K))) :
    Ray.b (ray x r hr hr1) u v t + Ray.E (ray x r hr hr1) u v s ≤ loss K r P := by
  have hn := N_pos x hr hr1
  have hlog := raw_log hr hP (hn u v (u+v)) (hn (u+t) v (u+v+t)) (hn u (v+t) (u+v+t))
    (hn (u+t) (v+t) (u+v+t)) (hn (u+s) v (u+v+s)) (hn u (v+s) (u+v+s)) h
  have hm := normalizer_pos K hr hr1
  unfold Ray.b Ray.E Ray.F loss
  rw [show u+t+v = u+v+t by ring, show u+(v+t) = u+v+t by ring,
    show u+s+v = u+v+s by ring, show u+(v+s) = u+v+s by ring]
  simp only [ray_log]
  apply (le_div_iff₀ hm).mpr
  rw [add_mul, div_mul_eq_mul_div]
  simp only [add_mul, sub_mul, mul_assoc (2 : ℝ), div_mul_cancel₀ _ hm.ne']
  simp only [normalizer, one_div, Real.log_inv]
  linarith only [hlog]

private theorem log_overhead {r C η u v : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hC : 0 < C) (hη : 0 < η) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcut : r < 1 / C^(η⁻¹)) :
    C * (1 / (r / (r^u*r^v)))^η * ((1/r)^η)^4 ≤ (1/r)^(6*η) := by
  have hru := Real.rpow_pos_of_pos hr u
  have hrv := Real.rpow_pos_of_pos hr v
  have hrho : r ≤ r / (r^u*r^v) :=
    le_div_iff₀ (mul_pos hru hrv) |>.mpr
      (mul_le_of_le_one_right hr.le ((mul_le_of_le_one_left hrv.le
        (Real.rpow_le_one hr.le hr1.le hu)).trans (Real.rpow_le_one hr.le hr1.le hv)))
  have hi := one_div_pos.mpr hr
  have hpow := Real.rpow_le_rpow (one_div_pos.mpr (hr.trans_le hrho)).le
    (one_div_le_one_div_of_le hr hrho) hη.le
  calc
    _ ≤ C * (1/r)^η * ((1/r)^η)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (by positivity)
    _ = C * (1/r)^(5*η) := by
      rw [mul_assoc, ← Real.rpow_mul_natCast hi.le, ← Real.rpow_add hi]
      rw [show η + η * ((4 : ℕ) : ℝ) = 5*η by norm_num; ring]
    _ ≤ (1/r)^(5*η+η) := absorb_factor _ hC hη hr hcut
    _ = _ := by rw [show 5*η+η = 6*η by ring]

/-- The raw two-radius inequality is incompatible with a branching margin
strictly greater than six times the chosen accuracy. Only nonnegativity
of the base coordinates is needed here. -/
theorem log_gap (x : X → Flag K) {r C η u v t s : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hC : 0 < C) (hη : 0 < η)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hcut : r < 1 / C^(η⁻¹))
    (h : let n := N x r hr hr1
         1 ≤ C * (1 / (r / (r^u*r^v)))^η * ((1/r)^η)^4 * (r^t)^dim K *
           (n (u+t) v (u+v+t) * n u (v+t) (u+v+t) /
             (n u v (u+v) * n (u+t) (v+t) (u+v+t))) *
           Real.sqrt ((n u v (u+v) / n (u+s) v (u+v+s)) *
             (n u v (u+v) / n u (v+s) (u+v+s)) / (r^s)^(3*dim K))) :
    Ray.b (ray x r hr hr1) u v t + Ray.E (ray x r hr hr1) u v s ≤ 6*η := by
  have hp : 0 < C * (1 / (r / (r^u*r^v)))^η * ((1/r)^η)^4 := by positivity
  refine (log_obstruction x hr hr1 hp h).trans
    ((loss_le_of_rpow K hr hr1 hp (log_overhead hr hr1 hC hη hu hv hcut)).trans ?_)
  exact (div_le_iff₀ (dim_pos K)).mpr (le_mul_of_one_le_right (by positivity) (dim_one_le K))

end Projective.Cells
