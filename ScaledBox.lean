module

public import Small

/-!
# A small positive amplitude band in a product box

The normalized coordinates are the horizontal displacement divided by u
and the sheared vertical displacement divided by r. The scaled linear part
is bounded and its vertical component is bounded away from zero.
-/

@[expose] public section
noncomputable section
namespace Projective.Chart
open Project Shift
open scoped ComplexConjugate

variable {K : Type} [RCLike K] {e : Frame} {x s t : Site K} {r u w d : ℝ} {o : Flag K}

def Y (e : Frame) (o : Flag K) (u : ℝ) (s : Site K) := (a e s - o.a) / (u : K)
def Z (e : Frame) (o : Flag K) (r : ℝ) (s : Site K) :=
  (b e s - o.c * a e s - intercept o) / (r : K)

theorem coords (hu : 0 < u) (hr : 0 < r) (h : InBox o u w r (flag e x s)) :
    ‖Y e o u s‖ ≤ 1 ∧ ‖Z e o r s‖ ≤ 1 := by
  rw [Y, Z, norm_div, norm_div, RCLike.norm_of_nonneg hu.le, RCLike.norm_of_nonneg hr.le,
    div_le_iff₀ hu, div_le_iff₀ hr, one_mul, one_mul]
  exact ⟨h.1, h.2.2⟩

def G (e : Frame) (o : Flag K) (u : ℝ) (x s : Site K) :=
  (u : K) * (U e x s + V e x s * o.c)

def L (e : Frame) (r : ℝ) (x s : Site K) := (r : K) * V e x s

theorem tangent (h : Small e r x s) (hu : 0 < u) (huw : u * w = r)
    (hb : InBox o u w r (flag e x s)) :
    ‖(u : K) * (A e x + B e x * o.c)‖ ≤ r := by
  have hrew : A e x + B e x * o.c = B e x * (o.c - (flag e x s).c) := by
    simp only [flag, sub_neg_eq_add, mul_add, mul_div_cancel₀ _ (norm_pos_iff.mp h.bpos)]
    ring
  rw [norm_mul, hrew, norm_mul, RCLike.norm_of_nonneg hu.le, norm_sub_rev, ← huw]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_B_le e x)).trans hb.2.1) hu.le
