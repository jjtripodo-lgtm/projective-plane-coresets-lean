module

public import Shift

/-!
# Translating two residuals and estimating the resulting slope weight

A pair of residual shifts determines a translation in slope and intercept.
For the compactly supported squared positive part, the mixed difference of
two translations has a quadratic bound. This uses only real inequalities
and the two real coordinates of an RCLike scalar.
-/

@[expose] public section
noncomputable section
namespace Projective.HighLow

variable {K : Type*} [RCLike K]

def slopeShift (a a' u v : K) : K := (u - v) / (a - a')

def interceptShift (a a' u v : K) : K := u - slopeShift a a' u v * a

/-- Translating a line subtracts the prescribed shifts from its residuals
at two points with distinct horizontal coordinates. -/
theorem translate_residuals {a a' : K} (ha : a ≠ a') (b b' c d u v : K) :
    let w := slopeShift a a' u v
    let q := interceptShift a a' u v
    (b - (c + w) * a - (d + q) = b - c * a - d - u) ∧
      (b' - (c + w) * a' - (d + q) = b' - c * a' - d - v) := by
  have hw : slopeShift a a' u v * (a - a') = u - v :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ha)
  dsimp only [interceptShift]
  constructor
  · ring
  · calc
      _ = b' - c * a' - d - u + slopeShift a a' u v * (a - a') := by ring
      _ = _ := by rw [hw]; ring

/-- The two single shifts add to the simultaneous shift. -/
theorem shift_split (a a' u v : K) :
    slopeShift a a' u v = slopeShift a a' u 0 + slopeShift a a' 0 v ∧
    interceptShift a a' u v = interceptShift a a' u 0 + interceptShift a a' 0 v := by
  have hw : slopeShift a a' u v = slopeShift a a' u 0 + slopeShift a a' 0 v := by
    unfold slopeShift
    rw [← add_div, sub_zero, zero_sub, sub_eq_add_neg]
  refine ⟨hw, ?_⟩
  unfold interceptShift
  rw [hw]
  ring

theorem slopeShift_norm (a a' u v : K) :
    ‖slopeShift a a' u v‖ = ‖u - v‖ / ‖a - a'‖ := norm_div _ _

/-- The scalar error after taking the linear part is between zero and
the square of the increment, including crossings of the origin. -/
theorem positive_part_remainder (x y : ℝ) :
    0 ≤ (max 0 (x + y)) ^ 2 - (max 0 x) ^ 2 - 2 * max 0 x * y ∧
    (max 0 (x + y)) ^ 2 - (max 0 x) ^ 2 - 2 * max 0 x * y ≤ y ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx]
    rcases le_total 0 (x + y) with h | h
    · rw [max_eq_right h]
      constructor <;> linarith only [sq_nonneg y]
    · rw [max_eq_left h]
      constructor
      · linarith only [mul_nonpos_of_nonneg_of_nonpos hx h, sq_nonneg x]
      · linarith only [sq_nonneg (x + y)]
  · rw [max_eq_left hx]
    rcases le_total 0 (x + y) with h | h
    · rw [max_eq_right h]
      constructor
      · linarith only [sq_nonneg (x + y)]
      · linarith only [mul_nonpos_of_nonneg_of_nonpos h hx, sq_nonneg x]
    · rw [max_eq_left h]
      constructor <;> linarith only [sq_nonneg y]

def eta (D : ℝ) (c : K) : ℝ := (max 0 (D - ‖c‖ ^ 2)) ^ 2

theorem eta_nonneg (D : ℝ) (c : K) : 0 ≤ eta D c := sq_nonneg _

theorem eta_le {D : ℝ} (hD : 0 ≤ D) (c : K) : eta D c ≤ D ^ 2 := by
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le hD (sub_le_self _ (sq_nonneg _))) 2

theorem eta_zero {D : ℝ} {c : K} (h : D ≤ ‖c‖ ^ 2) : eta D c = 0 := by
  rw [eta, max_eq_left (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]

theorem one_le_eta {D : ℝ} {c : K} (h : ‖c‖ ^ 2 + 1 ≤ D) : 1 ≤ eta D c := by
  have h1 : 1 ≤ max 0 (D - ‖c‖ ^ 2) := le_trans (by linarith) (le_max_right _ _)
  simpa only [eta, one_pow] using pow_le_pow_left₀ zero_le_one h1 2

private def linearTerm (D : ℝ) (c w : K) : ℝ :=
  4 * max 0 (D - ‖c‖ ^ 2) *
    (RCLike.re c * RCLike.re w + RCLike.im c * RCLike.im w)

private theorem linearTerm_add (D : ℝ) (c w₁ w₂ : K) :
    linearTerm D c (w₁ + w₂) = linearTerm D c w₁ + linearTerm D c w₂ := by
  unfold linearTerm
  rw [map_add, map_add]
  ring

private theorem norm_increment (c w : K) :
    ‖c‖ ^ 2 - ‖c - w‖ ^ 2 =
      2 * (RCLike.re c * RCLike.re w + RCLike.im c * RCLike.im w) - ‖w‖ ^ 2 := by
  simp only [RCLike.norm_sq_eq_def, map_sub]
  ring

private theorem outside_cutoff {D : ℝ} {c : K} (hc : D + 1 ≤ ‖c‖) :
    D ≤ ‖c‖ ^ 2 := by
  linarith only [hc, sq_nonneg (‖c‖ - 1 / 2)]

/-- A uniform coefficient for the quadratic remainder on shifts of size
at most twice T. -/
def remainderCoeff (D T : ℝ) : ℝ := (2 * (D + 1 + 2 * T) + 2 * T) ^ 2 + 2 * D

theorem remainderCoeff_pos {D : ℝ} (hD : 0 < D) (T : ℝ) :
    0 < remainderCoeff D T := by
  unfold remainderCoeff
  positivity

private theorem eta_remainder {D T : ℝ} (hD : 0 < D) (c w : K) (hw : ‖w‖ ≤ 2 * T) :
    |eta D (c - w) - eta D c - linearTerm D c w| ≤ remainderCoeff D T * ‖w‖ ^ 2 := by
  rcases le_total ‖c‖ (D + 1 + 2 * T) with hc | hc
  · have hsum : ‖c‖ + ‖c - w‖ ≤ 2 * (D + 1 + 2 * T) + 2 * T := by
      linarith only [norm_sub_le c w, hc, hw]
    have hdiff : |‖c‖ - ‖c - w‖| ≤ ‖w‖ := by
      simpa only [sub_sub_cancel] using abs_norm_sub_norm_le c (c - w)
    have hy : (‖c‖ ^ 2 - ‖c - w‖ ^ 2) ^ 2 ≤
        (2 * (D + 1 + 2 * T) + 2 * T) ^ 2 * ‖w‖ ^ 2 := by
      rw [sq_sub_sq, ← mul_pow]
      apply sq_le_sq.mpr
      rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact (mul_le_mul hsum hdiff (abs_nonneg _)
        ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsum)).trans (le_abs_self _)
    have hp : max 0 (D - ‖c‖ ^ 2) ≤ D := max_le hD.le (sub_le_self _ (sq_nonneg _))
    have hrem := positive_part_remainder (D - ‖c‖ ^ 2) (‖c‖ ^ 2 - ‖c - w‖ ^ 2)
    rw [sub_add_sub_cancel] at hrem
    have heq : 2 * max 0 (D - ‖c‖ ^ 2) * (‖c‖ ^ 2 - ‖c - w‖ ^ 2) =
        linearTerm D c w - 2 * max 0 (D - ‖c‖ ^ 2) * ‖w‖ ^ 2 := by
      rw [norm_increment]
      unfold linearTerm
      ring
    rw [heq] at hrem
    unfold eta remainderCoeff
    apply abs_le.mpr
    constructor
    · linarith only [hrem.1, mul_le_mul_of_nonneg_right hp (sq_nonneg ‖w‖),
        mul_nonneg (sq_nonneg (2 * (D + 1 + 2 * T) + 2 * T)) (sq_nonneg ‖w‖)]
    · linarith only [hrem.2, hy, mul_nonneg (le_max_left 0 (D - ‖c‖ ^ 2)) (sq_nonneg ‖w‖),
        mul_nonneg hD.le (sq_nonneg ‖w‖)]
  · have hc₁ : D ≤ ‖c‖ ^ 2 := outside_cutoff (by linarith only [hc, hw, norm_nonneg w])
    have hc₂ : D ≤ ‖c - w‖ ^ 2 :=
      outside_cutoff (by linarith only [hc, hw, norm_le_norm_sub_add c w])
    rw [eta_zero hc₂, eta_zero hc₁, linearTerm, max_eq_left (sub_nonpos.mpr hc₁)]
    simp only [mul_zero, zero_mul, sub_zero, abs_zero]
    exact mul_nonneg (remainderCoeff_pos hD T).le (sq_nonneg _)

def cutoffCoeff (D T : ℝ) : ℝ := 6 * remainderCoeff D T

theorem cutoffCoeff_pos {D : ℝ} (hD : 0 < D) (T : ℝ) : 0 < cutoffCoeff D T :=
  mul_pos (by norm_num) (remainderCoeff_pos hD T)

/-- The two translations cancel the linear part of the slope weight.
The bound is uniform in the center, including near the boundary of support. -/
theorem eta_mixed_bound {D T s : ℝ} (hD : 0 < D) {w₁ w₂ : K} (c : K)
    (h₁ : ‖w₁‖ ≤ s) (h₂ : ‖w₂‖ ≤ s) (hs : s ≤ T) :
    |eta D (c - w₁ - w₂) - eta D (c - w₁) - eta D (c - w₂) + eta D c| ≤
      cutoffCoeff D T * s ^ 2 := by
  have hs₀ : 0 ≤ s := (norm_nonneg _).trans h₁
  have hs' : s ≤ 2 * T := by linarith
  have h₁₂ : ‖w₁ + w₂‖ ≤ 2 * s := by linarith only [norm_add_le w₁ w₂, h₁, h₂]
  have hc := (remainderCoeff_pos hD T).le
  have hmain := (eta_remainder hD c (w₁ + w₂) (h₁₂.trans (by linarith only [hs]))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁₂ 2) hc)
  have ha := (eta_remainder hD c w₁ (h₁.trans hs')).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) hc)
  have hb := (eta_remainder hD c w₂ (h₂.trans hs')).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) hc)
  rw [linearTerm_add, ← sub_sub c w₁ w₂] at hmain
  unfold cutoffCoeff
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hmain).1, (abs_le.mp ha).2, (abs_le.mp hb).2]
  · linarith only [(abs_le.mp hmain).2, (abs_le.mp ha).1, (abs_le.mp hb).1]

/-- If the residual shifts have size at most T times the radius, the slope
weight gains a factor of the squared radius over horizontal separation. -/
theorem eta_shift_bound {D T r : ℝ} (hD : 0 < D) (hT : 0 ≤ T) (hr : 0 < r)
    {a a' u v : K} (c : K) (ha : r ≤ ‖a - a'‖) (hu : ‖u‖ ≤ T * r)
    (hv : ‖v‖ ≤ T * r) :
    |eta D (c - slopeShift a a' u v) - eta D (c - slopeShift a a' u 0) -
      eta D (c - slopeShift a a' 0 v) + eta D c| ≤
      cutoffCoeff D T * T ^ 2 * (r / ‖a - a'‖) ^ 2 := by
  have hp := hr.trans_le ha
  have hs : T * (r / ‖a - a'‖) ≤ T :=
    mul_le_of_le_one_right hT ((div_le_one hp).mpr ha)
  rw [(shift_split a a' u v).1, ← sub_sub c, mul_assoc, ← mul_pow]
  apply eta_mixed_bound hD c _ _ hs
  · rw [slopeShift_norm, sub_zero, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu hp.le
  · rw [slopeShift_norm, zero_sub, norm_neg, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hv hp.le

#print axioms translate_residuals
#print axioms eta_mixed_bound
#print axioms eta_shift_bound

end Projective.HighLow
