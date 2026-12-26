module

public import Rich

/-!
# Localization in one sheared box

A ball of zoomed points or test lines pulls back to a bounded number of
global labels. The center of the latter box uses the test intercept. Its
vertical width includes the displacement from the exact line.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells
open Shift

variable {K ι : Type} [RCLike K] {U W v r : ℝ}

def pointWidths (hU : 0 < U) (hW : 0 < W) (hv : 0 < v) : Widths where
  u := U*v
  w := W
  v := U*W*v
  hu := mul_pos hU hv
  hw := hW
  shear := (mul_right_comm U v W).le

def lineWidths (hU : 0 < U) (hW : 0 < W) (hv : 0 < v) : Widths where
  u := U
  w := W*v
  v := U*W*v
  hu := hU
  hw := mul_pos hW hv
  shear := (mul_assoc U W v).symm.le

def localCost (K : Type) [RCLike K] : ℝ := (4851 : ℝ) ^ dim K

theorem localCost_pos (K : Type) [RCLike K] : 0 < localCost K := by
  unfold localCost
  positivity

private theorem undo_div {a z : K} (hU : 0 < U) (h : ‖z / (U : K) - a‖ ≤ v) :
    ‖z - a * (U : K)‖ ≤ U * v := by
  have hne : (U : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hU.ne'
  rw [show z - a * (U : K) = (z / (U : K) - a) * (U : K) by
    rw [sub_mul, div_mul_cancel₀ _ hne], norm_mul, RCLike.norm_of_nonneg hU.le, mul_comm U]
  exact mul_le_mul_of_nonneg_right h hU.le

private theorem local_count (Y : Finset ι) (x : ι → Flag K) (p : Widths) (o : Flag K)
    (hx : ∀ i ∈ Y, InBox o p.u p.w (22*p.v) (x i)) :
    ((occupied Y x (half p)).card : ℝ) ≤ localCost K := by
  have hu := p.hu
  have hw := p.hw
  have hv := p.hv
  refine (box_count Y x (half p) hu.le hw.le (by positivity) hx).trans ?_
  simp only [half, localCost]
  have hu' : p.u / (p.u/2) = 2 := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hu.ne']
  have hw' : p.w / (p.w/2) = 2 := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hw.ne']
  have hv' : (22*p.v + (p.w + 2*(p.w/2))*p.u) / (p.v/2) ≤ 48 :=
    (div_le_iff₀ (half_pos hv)).mpr (by linarith only [p.shear])
  rw [hu', hw']
  apply pow_le_pow_left₀ (by positivity)
  linarith only [hv']

/-- A sup norm ball in the zoomed point plane. -/
theorem point_ball_count (Y : Finset ι) (x : ι → Flag K) (o : Flag K)
    (hU : 0 < U) (hW : 0 < W) (hv : 0 < v)
    (hx : ∀ i ∈ Y, InBox o U W (U*W) (x i)) {A B : K}
    (ha : ∀ i ∈ Y, ‖(Zoom.flag o U W (x i)).a - A‖ ≤ v)
    (hb : ∀ i ∈ Y, ‖(Zoom.flag o U W (x i)).b - B‖ ≤ v) :
    ((occupied Y x (half (pointWidths hU hW hv))).card : ℝ) ≤ localCost K := by
  let p : Flag K := ⟨o.a + A*(U : K), o.b + o.c*(A*(U : K)) + B*((U*W : ℝ) : K), o.c⟩
  apply local_count Y x _ p
  intro i hi
  refine ⟨?_, (hx i hi).2.1, ?_⟩
  · change ‖(x i).a - (o.a + A*(U : K))‖ ≤ U*v
    rw [← sub_sub]
    exact undo_div hU (ha i hi)
  · have h := undo_div (z := Shift.residual o (intercept o) (x i)) (mul_pos hU hW) (hb i hi)
    rw [show Shift.residual p (intercept p) (x i) =
        Shift.residual o (intercept o) (x i) - B*((U*W : ℝ) : K) by
      simp only [p, Shift.residual, intercept]
      ring]
    exact h.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- A sup norm ball in the zoomed test-line plane. -/
theorem line_ball_count (Y : Finset ι) (x : ι → Flag K) (d : ι → K) (o : Flag K)
    (hU : 0 < U) (hW : 0 < W) (hv : 0 < v)
    (hx : ∀ i ∈ Y, InBox o U W (U*W) (x i))
    (hs : ∀ i ∈ Y, ‖d i - intercept (x i)‖ ≤ 20*r)
    (hr : r / (U*W) ≤ v) {A B : K}
    (hc : ∀ i ∈ Y, ‖(Zoom.flag o U W (x i)).c - A‖ ≤ v)
    (hd : ∀ i ∈ Y, ‖Zoom.line o U W (x i) (d i) - B‖ ≤ v) :
    ((occupied Y x (half (lineWidths hU hW hv))).card : ℝ) ≤ localCost K := by
  let p : Flag K := ⟨o.a, o.b + B*((U*W : ℝ) : K), o.c + A*(W : K)⟩
  apply local_count Y x _ p
  intro i hi
  have h₁ : ‖(x i).c - p.c‖ ≤ W*v := by
    change ‖(x i).c - (o.c + A*(W : K))‖ ≤ W*v
    rw [← sub_sub]
    exact undo_div hW (hc i hi)
  refine ⟨(hx i hi).1, h₁, ?_⟩
  have h₂ := undo_div (a := B) (z := d i + (x i).c * o.a - o.b)
    (mul_pos hU hW) (hd i hi)
  have h₃ : ‖((x i).c - p.c) * ((x i).a - o.a)‖ ≤ W*v*U := by
    rw [norm_mul]
    exact mul_le_mul h₁ (hx i hi).1 (norm_nonneg _) (by positivity)
  rw [show Shift.residual p (intercept p) (x i) =
    (intercept (x i) - d i) + (d i + (x i).c * o.a - o.b - B*((U*W : ℝ) : K)) +
      ((x i).c - p.c) * ((x i).a - o.a) by
    simp only [p, Shift.residual, intercept]
    ring]
  refine (norm_add_le_of_le (norm_add_le_of_le ((norm_sub_rev _ _).trans_le (hs i hi))
    h₂) h₃).trans ?_
  change 20*r + U*W*v + W*v*U ≤ 22*(U*W*v)
  linarith only [(div_le_iff₀ (mul_pos hU hW)).mp hr]

/-- A shared marginal pair forces the zoomed cross residual to be small.
The point, line and witness are indexed separately. -/
theorem cross_residual (o i j k : Flag K) (d : K) (hU : 0 < U) (hW : 0 < W)
    (hv : 0 < v) (hv' : v ≤ 1) (hs : ‖d - intercept j‖ ≤ 20*r) (hr : r/(U*W) ≤ v)
    (hp : label (half (pointWidths hU hW hv)) i = label (half (pointWidths hU hW hv)) k)
    (hl : label (half (lineWidths hU hW hv)) j = label (half (lineWidths hU hW hv)) k) :
    ‖Shift.residual (Zoom.flag o U W j) (Zoom.line o U W j d)
      (Zoom.flag o U W i)‖ ≤ 100*v := by
  have h₁ := same_cell _ hp.symm
  have h₂ := same_cell _ hl
  simp only [half, pointWidths, lineWidths, InBox] at h₁ h₂
  have h₃ : ‖(k.c-j.c)*(i.a-k.a)‖ ≤ 4*(W*v/2)*(4*(U*v/2)) := by
    rw [norm_mul]
    exact mul_le_mul h₂.2.1 h₁.1 (norm_nonneg _) (by positivity)
  rw [Zoom.rescale, norm_div, RCLike.norm_of_nonneg (mul_pos hU hW).le,
    div_le_iff₀ (mul_pos hU hW)]
  rw [show Shift.residual j d i = Shift.residual k (intercept k) i +
    Shift.residual j (intercept j) k + (k.c-j.c)*(i.a-k.a) + (intercept j - d) by
    unfold Shift.residual intercept
    ring]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h₁.2.2 h₂.2.2) h₃)
    ((norm_sub_rev _ _).trans_le hs)).trans ?_
  linarith only [(div_le_iff₀ (mul_pos hU hW)).mp hr, mul_pos (mul_pos hU hW) hv,
    mul_le_mul_of_nonneg_left hv' (mul_pos (mul_pos hU hW) hv).le]

end Projective.Cells
