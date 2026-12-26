module

public import Project

/-!
# Born cost in a projective chart

The affine covector with coefficients `A`, `B` and constant `D` has value `H`.
The coefficients `U`, `V` keep track of the change of scale when we compare
the squared moduli at two different unit representatives.
-/

@[expose] public section
noncomputable section

namespace Projective.Chart

open Project Nets
open scoped ComplexConjugate

variable {K : Type*} [RCLike K]

def a (e : Frame) (s : Site K) : K := s.val (e 0) / s.val (e 2)
def b (e : Frame) (s : Site K) : K := s.val (e 1) / s.val (e 2)
def A (e : Frame) (x : Site K) : K := conj (x.val (e 0))
def B (e : Frame) (x : Site K) : K := conj (x.val (e 1))
def D (e : Frame) (x : Site K) : K := conj (x.val (e 2))
def H (e : Frame) (x s : Site K) : K := A e x * a e s + B e x * b e s + D e x
def U (e : Frame) (x s : Site K) : K :=
  conj (H e x s) * A e x - ((amp x s ^ 2 : ℝ) : K) * conj (a e s)
def V (e : Frame) (x s : Site K) : K :=
  conj (H e x s) * B e x - ((amp x s ^ 2 : ℝ) : K) * conj (b e s)

variable {e : Frame} {x s t : Site K} {d : ℝ}

theorem norm_a_le (hs : InChart e s) : ‖a e s‖ ≤ 1 := by
  rw [a, norm_div, div_le_iff₀ (norm_pos_iff.mpr (chart_nonzero hs)), one_mul]
  exact hs _

theorem norm_b_le (hs : InChart e s) : ‖b e s‖ ≤ 1 := by
  rw [b, norm_div, div_le_iff₀ (norm_pos_iff.mpr (chart_nonzero hs)), one_mul]
  exact hs _

theorem norm_A_le (e : Frame) (x : Site K) : ‖A e x‖ ≤ 1 := by
  rw [A, RCLike.norm_conj]
  exact coord_le _ _

theorem norm_B_le (e : Frame) (x : Site K) : ‖B e x‖ ≤ 1 := by
  rw [B, RCLike.norm_conj]
  exact coord_le _ _

theorem norm_D_le (e : Frame) (x : Site K) : ‖D e x‖ ≤ 1 := by
  rw [D, RCLike.norm_conj]
  exact coord_le _ _

theorem H_mul (x : Site K) (hs : InChart e s) : H e x s * s.val (e 2) = dot x s := by
  unfold H A B D a b dot
  rw [← Equiv.sum_comp e (fun i => conj (x.val i) * s.val i), Fin.sum_univ_three,
    add_mul, add_mul, mul_assoc, mul_assoc (conj (x.val (e 1))),
    div_mul_cancel₀ _ (chart_nonzero hs), div_mul_cancel₀ _ (chart_nonzero hs)]

theorem norm_H_sq (x : Site K) (hs : InChart e s) :
    ‖H e x s‖ ^ 2 = amp x s ^ 2 * (‖a e s‖ ^ 2 + ‖b e s‖ ^ 2 + 1) := by
  have hne := chart_nonzero hs
  have hscale : (‖a e s‖ ^ 2 + ‖b e s‖ ^ 2 + 1) * ‖s.val (e 2)‖ ^ 2 = 1 := by
    rw [add_mul, add_mul, one_mul, ← mul_pow, ← mul_pow, ← norm_mul, ← norm_mul,
      a, b, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]
    have h := s.property
    rw [← Equiv.sum_comp e (fun i => ‖s.val i‖ ^ 2), Fin.sum_univ_three] at h
    exact h
  apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  rw [mul_assoc, hscale, mul_one, ← mul_pow, ← norm_mul, H_mul x hs]
  rfl

theorem amp_le_norm_H (x : Site K) (hs : InChart e s) : amp x s ≤ ‖H e x s‖ := by
  change ‖dot x s‖ ≤ _
  rw [← H_mul x hs, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (coord_le _ _)

theorem norm_H_le (x : Site K) (hs : InChart e s) : ‖H e x s‖ ≤ 2 * amp x s := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (amp_nonneg x s))).mp
  rw [norm_H_sq x hs, mul_pow, mul_comm ((2 : ℝ) ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_a_le hs) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_b_le hs) 2]

theorem norm_H_pos (hs : InChart e s) (hm : 0 < amp x s) : 0 < ‖H e x s‖ :=
  hm.trans_le (amp_le_norm_H x hs)

/-- At small own amplitude at least one of the two affine coefficients is large. -/
theorem lower_AB (hs : InChart e s) (hm : amp x s ≤ 1 / 20) :
    1 / 5 ≤ ‖A e x‖ ∨ 1 / 5 ≤ ‖B e x‖ := by
  by_contra! h
  have hD : ‖D e x‖ ≤ 1 / 2 := by
    calc
      _ = ‖H e x s - (A e x * a e s + B e x * b e s)‖ := by rw [H, add_sub_cancel_left]
      _ ≤ ‖H e x s‖ + ‖A e x * a e s + B e x * b e s‖ := norm_sub_le _ _
      _ ≤ ‖H e x s‖ + (‖A e x‖ + ‖B e x‖) := by
        apply add_le_add_right
        apply norm_add_le_of_le
        · rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (norm_a_le hs)
        · rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (norm_b_le hs)
      _ ≤ _ := by linarith only [norm_H_le x hs, hm, h.1, h.2]
  have hunit : ‖A e x‖ ^ 2 + ‖B e x‖ ^ 2 + ‖D e x‖ ^ 2 = 1 := by
    simp only [A, B, D, RCLike.norm_conj]
    have hx := x.property
    rw [← Equiv.sum_comp e (fun i => ‖x.val i‖ ^ 2), Fin.sum_univ_three] at hx
    exact hx
  linarith only [hunit, pow_le_pow_left₀ (norm_nonneg _) h.1.le 2,
    pow_le_pow_left₀ (norm_nonneg _) h.2.le 2, pow_le_pow_left₀ (norm_nonneg _) hD 2]

private theorem proj_coeff (x : Site K) (hs : InChart e s) (i : Fin 3) :
    conj (H e x s) * conj (x.val i) -
      ((amp x s ^ 2 : ℝ) : K) * conj (s.val i / s.val (e 2)) =
      conj (H e x s) * proj x s i := by
  have hamp : ((amp x s ^ 2 : ℝ) : K) = conj (dot x s) * dot x s := by
    rw [RCLike.ofReal_pow, RCLike.conj_mul]
    rfl
  rw [proj, mul_sub, hamp, mul_right_comm (conj (dot x s)),
    ← map_mul (starRingEnd K) (dot x s), ← H_mul x hs,
    mul_assoc (H e x s), mul_div_cancel₀ _ (chart_nonzero hs), map_mul]
  ring

theorem U_eq_proj (x : Site K) (hs : InChart e s) :
    U e x s = conj (H e x s) * proj x s (e 0) := proj_coeff x hs _

theorem V_eq_proj (x : Site K) (hs : InChart e s) :
    V e x s = conj (H e x s) * proj x s (e 1) := proj_coeff x hs _

private theorem proj_coeff_le (x : Site K) (hs : InChart e s) (i : Fin 3) :
    ‖conj (H e x s) * proj x s i‖ ≤ 2 * Real.sqrt (1 - amp x s ^ 2) := by
  rw [norm_mul, RCLike.norm_conj]
  have hh : ‖H e x s‖ ≤ 2 := by linarith only [norm_H_le x hs, amp_le_one x s]
  refine mul_le_mul hh (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _) (by norm_num)
  rw [← proj_sq]
  exact Finset.single_le_sum (f := fun j => ‖proj x s j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem norm_U_le (x : Site K) (hs : InChart e s) :
    ‖U e x s‖ ≤ 2 * Real.sqrt (1 - amp x s ^ 2) := by
  rw [U_eq_proj x hs]
  exact proj_coeff_le x hs _

theorem norm_V_le (x : Site K) (hs : InChart e s) :
    ‖V e x s‖ ≤ 2 * Real.sqrt (1 - amp x s ^ 2) := by
  rw [V_eq_proj x hs]
  exact proj_coeff_le x hs _

/-- Vanishing on the site controls the missing component in the chart. -/
private theorem proj_last_le (x : Site K) (hs : InChart e s) :
    ‖proj x s (e 2)‖ ≤ ‖proj x s (e 0)‖ + ‖proj x s (e 1)‖ := by
  have hz := vanish x s
  rw [← Equiv.sum_comp e (fun i => proj x s i * s.val i), Fin.sum_univ_three] at hz
  have hv : proj x s (e 0) * a e s + proj x s (e 1) * b e s = -proj x s (e 2) := by
    rw [a, b, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff (chart_nonzero hs),
      neg_mul]
    exact eq_neg_of_add_eq_zero_left hz
  rw [← norm_neg (proj x s (e 2)), ← hv]
  apply norm_add_le_of_le
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_a_le hs)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_b_le hs)

theorem lower_UV (x : Site K) (hs : InChart e s) :
    amp x s ^ 2 * (1 - amp x s ^ 2) / 3 ≤ ‖U e x s‖ ^ 2 + ‖V e x s‖ ^ 2 := by
  have hsq := proj_sq x s
  rw [← Equiv.sum_comp e (fun i => ‖proj x s i‖ ^ 2), Fin.sum_univ_three] at hsq
  have hlast := (pow_le_pow_left₀ (norm_nonneg _) (proj_last_le x hs) 2).trans add_sq_le
  rw [U_eq_proj x hs, V_eq_proj x hs, norm_mul, norm_mul, RCLike.norm_conj,
    mul_pow, mul_pow, ← mul_add, mul_div_assoc]
  apply mul_le_mul (pow_le_pow_left₀ (amp_nonneg x s) (amp_le_norm_H x hs) 2) _
    (by rw [← hsq]; positivity) (sq_nonneg _)
  linarith only [hsq, hlast]

private theorem norm_sq_diff (u v : K) :
    ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * RCLike.re (conj u * (v - u)) + ‖v - u‖ ^ 2 := by
  simp only [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im, map_sub]
  ring

private theorem real_part (e : Frame) (x s : Site K) (p q : K) :
    RCLike.re (U e x s * p + V e x s * q) =
      RCLike.re (conj (H e x s) * (A e x * p + B e x * q)) -
        amp x s ^ 2 * (RCLike.re (conj (a e s) * p) + RCLike.re (conj (b e s) * q)) := by
  have h : U e x s * p + V e x s * q =
      conj (H e x s) * (A e x * p + B e x * q) -
        ((amp x s ^ 2 : ℝ) : K) * (conj (a e s) * p + conj (b e s) * q) := by
    unfold U V
    ring
  rw [h, map_sub, RCLike.re_ofReal_mul, map_add RCLike.re (conj (a e s) * p)]

/-- A positive Born gap forces a positive change in the affine quadratic,
even after paying for the change in normalization. -/
theorem cost_gap (hs : InChart e s) (ht : InChart e t)
    (h : born x s + d ^ 2 < born x t) :
    d ^ 2 + amp x s ^ 2 * (‖a e t - a e s‖ ^ 2 + ‖b e t - b e s‖ ^ 2) ≤
      2 * RCLike.re (U e x s * (a e t - a e s) + V e x s * (b e t - b e s)) +
        ‖A e x * (a e t - a e s) + B e x * (b e t - b e s)‖ ^ 2 := by
  have hgap : amp x s ^ 2 * (‖a e t‖ ^ 2 + ‖b e t‖ ^ 2 + 1) + d ^ 2 < ‖H e x t‖ ^ 2 := by
    rw [norm_H_sq x ht]
    unfold born at h
    have ht' : 1 ≤ ‖a e t‖ ^ 2 + ‖b e t‖ ^ 2 + 1 :=
      le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h' := mul_lt_mul_of_pos_right h (lt_of_lt_of_le zero_lt_one ht')
    linarith only [h', mul_le_mul_of_nonneg_left ht' (sq_nonneg d)]
  have hd : H e x t - H e x s =
      A e x * (a e t - a e s) + B e x * (b e t - b e s) := by
    unfold H
    ring
  rw [norm_sq_diff (a e s) (a e t), norm_sq_diff (b e s) (b e t),
    norm_sq_diff (H e x s) (H e x t), hd, norm_H_sq x hs] at hgap
  rw [real_part]
  linarith only [hgap]

end Projective.Chart
