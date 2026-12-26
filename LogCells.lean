module

public import ScaleCells

/-!
# From finite sheared cell counts to scale inequalities

Normalize logarithms by the scalar dimension and log (1/r). The branching
function keeps its additive constant at the origin. The increment and
submodularity inequalities are invariant under changing that constant.
Every error below is an explicit logarithm of a counting factor.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells
open Shift

def normalizer (K : Type) [RCLike K] (r : ℝ) : ℝ :=
  dim K * Real.log (1 / r)

def loss (K : Type) [RCLike K] (r C : ℝ) : ℝ :=
  Real.log C / normalizer K r

/-- The counting factor in the finite submodularity inequality. -/
def subFactor (K : Type) [RCLike K] (D : ℝ) : ℝ :=
  16 * overlap K * overlap K ^ 2 * D ^ 2

theorem dim_one_le (K : Type) [RCLike K] : 1 ≤ (dim K : ℝ) := by
  unfold dim
  split <;> norm_num

theorem dim_pos (K : Type) [RCLike K] : 0 < (dim K : ℝ) :=
  zero_lt_one.trans_le (dim_one_le K)

theorem normalizer_pos (K : Type) [RCLike K] {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 < normalizer K r := mul_pos (dim_pos K) (Real.log_pos ((one_lt_div hr).mpr hr1))

variable {K : Type} [RCLike K] {Y : Type} [Fintype Y]

/-- Uncentered normalized log count of occupied labels. -/
def branch (x : Y → Flag K) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (p : Index) : ℝ :=
  loss K r (Fintype.card (Bins x (p.grid r hr hr1)))

variable [Nonempty Y] (x : Y → Flag K) {r D a : ℝ} (hr : 0 < r) (hr1 : r < 1)

theorem bins_card_pos (p : Widths) : 0 < (Fintype.card (Bins x p) : ℝ) := by
  have : Nonempty (Bins x p) := Nonempty.map (lab x p) inferInstance
  exact_mod_cast Fintype.card_pos

/-- The upper error has coefficient one in front of the sum of the three
exponent changes. The same logarithmic error controls the possible drop. -/
theorem log_increment {p q : Index} (h : p ≤ q) :
    -loss K r (overlap K) ≤ branch x r hr hr1.le q - branch x r hr hr1.le p ∧
    branch x r hr hr1.le q - branch x r hr hr1.le p ≤ Index.step p q + loss K r (overlap K) := by
  have hm := normalizer_pos K hr hr1
  have hp := bins_card_pos x (p.grid r hr hr1.le)
  have hq := bins_card_pos x (q.grid r hr hr1.le)
  have ho := overlap_pos K
  obtain ⟨hl, hu⟩ := ratio_bounds x (Index.refines hr hr1.le h)
  have hl' := Real.log_le_log (one_div_pos.mpr ho) hl
  have hu' := Real.log_le_log (div_pos hq hp) hu
  rw [one_div, Real.log_inv, Real.log_div hq.ne' hp.ne'] at hl'
  rw [Real.log_div hq.ne' hp.ne', Real.log_mul ho.ne'
    (pow_pos (ratio_pos _ _) _).ne', Real.log_pow, Index.log_ratio] at hu'
  unfold branch loss
  rw [← sub_div, ← neg_div, div_le_div_iff_of_pos_right hm]
  refine ⟨hl', ?_⟩
  rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
  unfold normalizer
  linarith only [hu']

/-- Only the two indicated partitions need the upper mass hypothesis. -/
theorem log_submodularity {p q : Index}
    (h : min p.z q.z ≤ min p.x q.x + min p.y q.y) (hD : 0 < D)
    (hl : Balanced x ((Index.inf p q h).grid r hr hr1.le) D)
    (hj : Balanced x ((Index.sup p q).grid r hr hr1.le) D) :
    branch x r hr hr1.le (Index.sup p q) + branch x r hr hr1.le (Index.inf p q h) ≤
      branch x r hr hr1.le p + branch x r hr hr1.le q + loss K r (subFactor K D) := by
  rw [Index.grid_sup] at hj
  have hc := submodularity x (Index.refines hr hr1.le (Index.inf_le_left p q h))
    (Index.refines hr hr1.le (Index.inf_le_right p q h)) hD.le hl hj
  rw [← Index.grid_sup] at hc
  have hC : 0 < subFactor K D := by
    have ho := overlap_pos K
    unfold subFactor
    positivity
  have hp := bins_card_pos x (p.grid r hr hr1.le)
  have hq := bins_card_pos x (q.grid r hr hr1.le)
  have h₁ := bins_card_pos x ((Index.sup p q).grid r hr hr1.le)
  have h₂ := bins_card_pos x ((Index.inf p q h).grid r hr hr1.le)
  unfold subFactor at hC ⊢
  have hh := Real.log_le_log (mul_pos h₁ h₂) hc
  rw [Real.log_mul h₁.ne' h₂.ne', Real.log_mul (mul_pos hC hp).ne' hq.ne',
    Real.log_mul hC.ne' hp.ne'] at hh
  unfold branch loss
  rw [← add_div, ← add_div, ← add_div, div_le_div_iff_of_pos_right (normalizer_pos K hr hr1)]
  linarith only [hh]

/-- The product-scale lower slope is the density exponent divided by the
real dimension of the scalar field. -/
theorem log_product {p : Index} (hD : 0 < D) (h : p.z = p.x + p.y)
    (hc : 1 ≤ D * (p.toWidths r hr hr1.le).v ^ a *
      (Fintype.card (Bins x (p.grid r hr hr1.le)) : ℝ)) :
    a / (dim K : ℝ) * (p.x + p.y) - loss K r D ≤ branch x r hr hr1.le p := by
  have hp := bins_card_pos x (p.grid r hr hr1.le)
  have hm := normalizer_pos K hr hr1
  have hv := (p.toWidths r hr hr1.le).hv
  have hl := Real.log_le_log zero_lt_one hc
  rw [Real.log_one, Real.log_mul (mul_pos hD (Real.rpow_pos_of_pos hv a)).ne' hp.ne',
    Real.log_mul hD.ne' (Real.rpow_pos_of_pos hv a).ne', Real.log_rpow hv] at hl
  simp only [Index.toWidths, Real.log_rpow hr, h] at hl
  unfold branch loss
  rw [le_div_iff₀ hm, sub_mul, div_mul_cancel₀ _ hm.ne', normalizer, one_div,
    Real.log_inv, mul_right_comm (a / (dim K : ℝ)) (p.x + p.y), ← mul_assoc,
    div_mul_cancel₀ _ (dim_pos K).ne']
  linarith only [hl]

/-- Subtracting the normalized log count at the origin ensures f(0) = 0. -/
def centered (x : Y → Flag K) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (p : Index) : ℝ :=
  branch x r hr hr1 p - branch x r hr hr1 Index.origin

omit [Nonempty Y] in
/-- The unit horizontal and vertical bounds and slope bound five suffice
to absorb the count at the origin into the existing overlap constant. -/
theorem origin_count (hb : ∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 5) :
    (Fintype.card (Bins x (Index.origin.grid r hr hr1.le)) : ℝ) ≤ overlap K := by
  let o : Flag K := ⟨0,0,0⟩
  have hh : ∀ i ∈ Finset.univ, InBox o 1 5 1 (x i) := by
    intro i _
    simp only [InBox, o, Shift.residual, intercept, sub_zero, zero_mul]
    exact ⟨(hb i).1, (hb i).2.2, (hb i).2.1⟩
  simp only [Bins, Fintype.card_coe]
  refine (box_count _ _ _ zero_le_one (by norm_num) zero_le_one hh).trans ?_
  simp only [Index.grid, Index.toWidths, half, Index.origin, Real.rpow_zero, overlap]
  apply pow_le_pow_left₀ <;> norm_num

section
variable (K)

theorem subFactor_pos (hD : 0 < D) : 0 < subFactor K D := by
  have := overlap_pos K
  unfold subFactor
  positivity

include hr hr1 in
theorem loss_mono {A B : ℝ} (hA : 0 < A) (hle : A ≤ B) : loss K r A ≤ loss K r B :=
  div_le_div_of_nonneg_right (Real.log_le_log hA hle) (normalizer_pos K hr hr1).le

include hr hr1 in
theorem loss_le_of_rpow {b : ℝ} (hD : 0 < D) (h : D ≤ (1/r) ^ b) :
    loss K r D ≤ b / dim K := by
  have hi := one_div_pos.mpr hr
  have hl := Real.log_pos ((one_lt_div hr).mpr hr1)
  refine (loss_mono K hr hr1 hD h).trans ?_
  rw [loss, normalizer, Real.log_rpow hi, mul_div_mul_right _ _ hl.ne']

include hr hr1 in
theorem loss_bounds (hD : 1 ≤ D) :
    loss K r (overlap K) ≤ loss K r (subFactor K D) ∧
    loss K r D + loss K r (overlap K) ≤ loss K r (subFactor K D) := by
  have ho : 1 ≤ overlap K := one_le_pow₀ (by norm_num)
  have h₁ : D * overlap K ≤ subFactor K D := by
    have h₂ : 1 ≤ 16 * overlap K := one_le_mul_of_one_le_of_one_le (by norm_num) ho
    have h₃ : overlap K ≤ 16 * overlap K * overlap K ^ 2 :=
      (le_self_pow₀ ho (by decide : 2 ≠ 0)).trans (le_mul_of_one_le_left (by positivity) h₂)
    rw [mul_comm]
    exact mul_le_mul h₃ (le_self_pow₀ hD (by decide : 2 ≠ 0)) (by linarith only [hD])
      ((zero_le_one.trans ho).trans h₃)
  constructor
  · exact loss_mono K hr hr1 (overlap_pos K)
      ((le_mul_of_one_le_left (overlap_pos K).le hD).trans h₁)
  · have hDp := zero_lt_one.trans_le hD
    have h := loss_mono K hr hr1 (mul_pos hDp (overlap_pos K)) h₁
    rw [loss, Real.log_mul hDp.ne' (overlap_pos K).ne', add_div] at h
    exact h

end

/-- The lower bound survives centering, using the same error as submodularity. -/
theorem centered_product {p : Index} (hD : 1 ≤ D) (h : p.z = p.x + p.y)
    (hb : ∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 5)
    (hc : 1 ≤ D * (p.toWidths r hr hr1.le).v ^ a *
      (Fintype.card (Bins x (p.grid r hr hr1.le)) : ℝ)) :
    a / (dim K : ℝ) * (p.x + p.y) - loss K r (subFactor K D) ≤
      centered x r hr hr1.le p := by
  have h₁ := log_product x hr hr1 (zero_lt_one.trans_le hD) h hc
  have h₂ : branch x r hr hr1.le Index.origin ≤ loss K r (overlap K) :=
    loss_mono K hr hr1 (bins_card_pos x _) (origin_count x hr hr1 hb)
  unfold centered
  linarith only [h₁, h₂, (loss_bounds K hr hr1 hD).2]

/-- A single cutoff works for all smaller scales. It only depends on the
field and the target tolerance, independently of the finite list. -/
theorem loss_small (K : Type) [RCLike K] {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < 1 → r < r₀ →
      loss K r (subFactor K ((1/r) ^ (η/16))) ≤ η := by
  let C := 16 * overlap K * overlap K ^ 2
  have ho := overlap_pos K
  have hC : 0 < C := by unfold C; positivity
  refine ⟨1 / (C ^ (η/2)⁻¹), by positivity, ?_⟩
  intro s hs hs' hcut
  have hh := one_div_pos.mpr hs
  have h₁ := absorb_factor ((η / 16) * (2 : ℕ)) hC (half_pos hη) hs hcut
  rw [Real.rpow_mul_natCast hh.le] at h₁
  refine (loss_le_of_rpow K hs hs' (subFactor_pos K (by positivity)) h₁).trans ?_
  rw [div_le_iff₀ (dim_pos K)]
  have h₂ := mul_le_mul_of_nonneg_left (dim_one_le K) hη.le
  norm_num
  linarith only [hη, h₂]

end Projective.Cells
