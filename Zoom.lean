module

public import Sparse

/-!
# Zooming a finite configuration into one product box

The shift belongs to the line, so the change of intercept uses its own slope.
The horizontal and slope factors are independent. Both directed residuals
divide by their product. Pairwise exclusion therefore survives restriction
and rescaling without any loss in the scale parameter.
-/

@[expose] public section
noncomputable section

namespace Projective.Zoom
open Shift

variable {K : Type} [RCLike K] {ι : Type}

def flag (o : Flag K) (u w : ℝ) (x : Flag K) : Flag K :=
  ⟨(x.a - o.a) / (u : K), Shift.residual o (intercept o) x / ((u*w : ℝ) : K),
    (x.c - o.c) / (w : K)⟩

def line (o : Flag K) (u w : ℝ) (x : Flag K) (d : K) : K :=
  (d + x.c * o.a - o.b) / ((u*w : ℝ) : K)

variable {o x y : Flag K} {u w r : ℝ}

theorem rescale (o x y : Flag K) (d : K) (u w : ℝ) :
    Shift.residual (flag o u w x) (line o u w x d) (flag o u w y) =
      Shift.residual x d y / ((u*w : ℝ) : K) := by
  simp only [Shift.residual, intercept, flag, line, RCLike.ofReal_mul]
  rw [div_mul_div_comm, mul_comm (w : K), ← sub_div, ← sub_div]
  congr 1
  ring

theorem exact_line (o x : Flag K) (u w : ℝ) :
    intercept (flag o u w x) = line o u w x (intercept x) := by
  have he := rescale o x x (intercept x) u w
  change intercept (flag o u w x) - _ = (intercept x - intercept x) / _ at he
  rw [sub_self, zero_div] at he
  exact sub_eq_zero.mp he

theorem exact_norm (o x y : Flag K) (hu : 0 < u) (hw : 0 < w) :
    ‖Shift.residual (flag o u w x) (intercept (flag o u w x)) (flag o u w y)‖ =
      ‖Shift.residual x (intercept x) y‖ / (u*w) := by
  rw [exact_line, rescale, norm_div, RCLike.norm_of_nonneg (mul_pos hu hw).le]

theorem bounded (hu : 0 < u) (hw : 0 < w) (hx : InBox o u (5*w) (u*w) x) :
    ‖(flag o u w x).a‖ ≤ 1 ∧ ‖(flag o u w x).b‖ ≤ 1 ∧ ‖(flag o u w x).c‖ ≤ 5 := by
  simp only [flag, norm_div, RCLike.norm_of_nonneg hu.le, RCLike.norm_of_nonneg hw.le,
    RCLike.norm_of_nonneg (mul_pos hu hw).le, div_le_iff₀ hu, div_le_iff₀ hw,
    div_le_iff₀ (mul_pos hu hw), one_mul]
  exact ⟨hx.1, hx.2.2, hx.2.1⟩

private theorem proj_bound {z : K} {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1)
    (h : ‖z / (v : K)‖ ≤ 1) : ‖z‖ ≤ 1 := by
  rw [norm_div, RCLike.norm_of_nonneg hv.le, div_le_iff₀ hv, one_mul] at h
  exact h.trans hv'

theorem close_back (hu : 0 < u) (hw : 0 < w) (hu' : u ≤ 1) (hw' : w ≤ 1)
    (h : Close (r/(u*w)) (flag o u w x) (flag o u w y)) : Close r x y := by
  obtain ⟨ha, hc, hf, hb⟩ := h
  rw [exact_norm o x y hu hw] at hf
  rw [exact_norm o y x hu hw] at hb
  have hp := mul_pos hu hw
  rw [div_right_comm r, div_le_div_iff_of_pos_right hp] at hf hb
  simp only [flag, ← sub_div, sub_sub_sub_cancel_right] at ha hc
  exact ⟨proj_bound hu hu' ha, proj_bound hw hw' hc, hf, hb⟩

structure Family (x : ι → Flag K) (d : ι → K) (r B : ℝ) : Prop where
  pos : 0 < r
  upper : r ≤ 1
  box : ∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 5
  shift : ∀ i, ‖d i - intercept (x i)‖ ≤ 20*r
  miss : ∀ i j, r / B ≤ ‖Shift.residual (x i) (d i) (x j)‖
  sparse : ∀ i j, i ≠ j → ¬Close r (x i) (x j)

theorem Family.restrict {B : ℝ} {x : ι → Flag K} {d : ι → K} (h : Family x d r B)
    (S : Finset ι) (hs : ∀ i ∈ S, InBox o u (5*w) (u*w) (x i))
    (hu : 0 < u) (hw : 0 < w) (hu' : u ≤ 1) (hw' : w ≤ 1) (hr : r ≤ u*w) :
    Family (fun i : S => flag o u w (x i))
      (fun i : S => line o u w (x i) (d i)) (r/(u*w)) B := by
  have hp := mul_pos hu hw
  refine ⟨div_pos h.pos hp, (div_le_one hp).mpr hr,
    fun i => bounded hu hw (hs i i.property), ?_, ?_, ?_⟩
  · intro i
    rw [norm_sub_rev]
    change ‖Shift.residual (flag o u w (x i)) (line o u w (x i) (d i))
      (flag o u w (x i))‖ ≤ _
    rw [rescale, norm_div, RCLike.norm_of_nonneg hp.le, ← mul_div_assoc]
    have hi := h.shift i
    rw [norm_sub_rev] at hi
    exact div_le_div_of_nonneg_right hi hp.le
  · intro i j
    rw [rescale, norm_div, RCLike.norm_of_nonneg hp.le]
    rw [div_right_comm r]
    exact div_le_div_of_nonneg_right (h.miss i j) hp.le
  · intro i j hij hc
    exact h.sparse i j (fun hh => hij (Subtype.ext hh)) (close_back hu hw hu' hw' hc)

end Projective.Zoom
