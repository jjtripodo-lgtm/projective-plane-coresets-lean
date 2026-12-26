module

public import Mesh

/-!
# Stability of residuals under lattice rounding

The test residual uses the independently rounded intercept. An exact line
through a flag instead uses two evaluations at intercept zero, one at the
target and one at its own point.
-/

@[expose] public section
noncomputable section

namespace Projective.Mesh

open Shift

variable {K : Type} [RCLike K]

structure Approx (N : ℕ) (x y : Flag K) : Prop where
  ha : ‖x.a‖ ≤ 1
  hc : ‖x.c‖ ≤ 5
  a : ‖y.a - x.a‖ ≤ 2 / (N : ℝ)
  b : ‖y.b - x.b‖ ≤ 2 / (N : ℝ)
  c : ‖y.c - x.c‖ ≤ 2 / (N : ℝ)

variable {x y z t : Flag K} {N : ℕ} {r : ℝ}

theorem Approx.res {d g : K} (h : Approx N x y) (h' : Approx N z t) (hN : 1 ≤ N)
    (hd : ‖g - d‖ ≤ 2 / (N : ℝ)) :
    ‖Shift.residual y g t - Shift.residual x d z‖ ≤ 20 / (N : ℝ) := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hδ : 2 / (N : ℝ) ≤ 2 := (div_le_iff₀ (zero_lt_one.trans_le hn)).mpr (by linarith)
  have ht : ‖t.a‖ ≤ 3 := by
    linarith only [norm_sub_norm_le t.a z.a, h'.ha, h'.a, hδ]
  have he : Shift.residual y g t - Shift.residual x d z =
      (t.b - z.b) - (y.c - x.c) * t.a - x.c * (t.a - z.a) - (g - d) := by
    unfold Shift.residual
    ring
  have h₁ : ‖(y.c - x.c) * t.a‖ ≤ 2 / (N : ℝ) * 3 := by
    rw [norm_mul]
    exact mul_le_mul h.c ht (norm_nonneg _) (by positivity)
  have h₂ : ‖x.c * (t.a - z.a)‖ ≤ 5 * (2 / (N : ℝ)) := by
    rw [norm_mul]
    exact mul_le_mul h.hc h'.a (norm_nonneg _) (by norm_num)
  rw [he]
  have h₃ := (norm_sub_le _ _).trans (add_le_add h'.b h₁)
  have h₄ := (norm_sub_le _ _).trans (add_le_add h₃ h₂)
  exact ((norm_sub_le _ _).trans (add_le_add h₄ hd)).trans (by ring_nf; exact le_rfl)

private theorem Approx.directed (h : Approx N x y) (h' : Approx N z t) (hN : 1 ≤ N)
    (hr : 200 / (N : ℝ) ≤ r) (hc : ‖Shift.residual y (intercept y) t‖ ≤ 1 / (N : ℝ)) :
    ‖Shift.residual x (intercept x) z‖ ≤ r / 4 := by
  have hzero : ‖(0 : K) - 0‖ ≤ 2 / (N : ℝ) := by
    rw [sub_self, norm_zero]
    positivity
  have he : Shift.residual y (intercept y) t - Shift.residual x (intercept x) z =
      (Shift.residual y 0 t - Shift.residual x 0 z) -
        (Shift.residual y 0 y - Shift.residual x 0 x) := by
    unfold Shift.residual intercept
    ring
  have hd : ‖Shift.residual x (intercept x) z - Shift.residual y (intercept y) t‖ ≤
      20 / (N : ℝ) + 20 / (N : ℝ) := by
    rw [norm_sub_rev, he]
    exact (norm_sub_le _ _).trans (add_le_add (h.res h' hN hzero) (h.res h hN hzero))
  have hh := (norm_sub_norm_le _ _).trans hd
  have hn : 0 ≤ (N : ℝ)⁻¹ := by positivity
  simp only [div_eq_mul_inv] at hr hc hh
  linarith only [hr, hc, hh, hn]

private theorem coord_bound {a b c d : K} (hN : 200 ≤ (N : ℝ))
    (ha : ‖b - a‖ ≤ 2 / (N : ℝ)) (hc : ‖d - c‖ ≤ 2 / (N : ℝ))
    (hd : ‖d - b‖ ≤ 1 / 2) : ‖c - a‖ ≤ 1 := by
  have hn : 0 < (N : ℝ) := by linarith
  have hδ : 2 / (N : ℝ) ≤ 1 / 4 := (div_le_iff₀ hn).mpr (by linarith)
  have he : c - a = d - b + (b - a) - (d - c) := by ring
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le_of_le hd ha) hc)).trans
    (by linarith only [hδ])

theorem Approx.close (h : Approx N x y) (h' : Approx N z t) (hN : 200 ≤ (N : ℝ))
    (hr : 200 / (N : ℝ) ≤ r) (hc : Collision N y t) : Close r x z := by
  have hn : 1 ≤ N := by exact_mod_cast (show 1 ≤ (N : ℝ) by linarith)
  exact ⟨coord_bound hN h.a h'.a hc.1, coord_bound hN h.c h'.c hc.2.1,
    h.directed h' hn hr hc.2.2.1, h'.directed h hn hr hc.2.2.2⟩

end Projective.Mesh
