module

public import ChartCost

/-!
# Affine test lines at small amplitude

Dividing the query equation by its second coefficient writes its zero set
as a graph. The chart value controls both the displacement of the line from
the chosen site and its distance from every tested point.
-/

@[expose] public section
noncomputable section

namespace Projective.Chart

open Project Shift

variable {K : Type} [RCLike K]

def flag (e : Frame) (x s : Site K) : Flag K :=
  ⟨a e s, b e s, -(A e x / B e x)⟩

def line (e : Frame) (x : Site K) : K := -(D e x / B e x)

structure Small (e : Frame) (r : ℝ) (x s : Site K) : Prop where
  site : InChart e s
  vertical : 1 / 5 ≤ ‖B e x‖
  low : r ≤ amp x s
  high : amp x s < 2 * r

variable {e : Frame} {x s t : Site K} {r : ℝ}

theorem Small.bpos (h : Small e r x s) : 0 < ‖B e x‖ :=
  lt_of_lt_of_le (by norm_num) h.vertical

theorem Small.slope (h : Small e r x s) : ‖(flag e x s).c‖ ≤ 5 := by
  change ‖-(A e x / B e x)‖ ≤ 5
  rw [norm_neg, norm_div, div_le_iff₀ h.bpos]
  linarith only [norm_A_le e x, h.vertical]

theorem Small.residual_eq (h : Small e r x s) (y t : Site K) :
    B e x * residual (flag e x s) (line e x) (flag e y t) = H e x t := by
  have hb := norm_pos_iff.mp h.bpos
  calc
    _ = B e x * (A e x / B e x) * a e t + B e x * b e t + B e x * (D e x / B e x) := by
      unfold Shift.residual flag Chart.line
      dsimp
      ring
    _ = _ := by rw [mul_div_cancel₀ _ hb, mul_div_cancel₀ _ hb, H]

theorem Small.shift (h : Small e r x s) :
    ‖line e x - intercept (flag e x s)‖ ≤ 20 * r := by
  rw [norm_sub_rev]
  change ‖residual (flag e x s) (line e x) (flag e x s)‖ ≤ _
  have hu := norm_H_le x h.site
  rw [← h.residual_eq x s, norm_mul] at hu
  linarith only [hu, h.high, mul_le_mul_of_nonneg_right h.vertical
    (norm_nonneg (residual (flag e x s) (line e x) (flag e x s)))]

theorem Small.miss (h : Small e r x s) (y : Site K) (ht : InChart e t) (ha : r ≤ amp x t) :
    r ≤ ‖residual (flag e x s) (line e x) (flag e y t)‖ := by
  refine (ha.trans (amp_le_norm_H x ht)).trans ?_
  rw [← h.residual_eq y t, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_B_le e x)

end Projective.Chart
