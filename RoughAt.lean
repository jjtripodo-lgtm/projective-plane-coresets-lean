module

public import Cells
public import SparseAt

/-!
# A coarse sparse estimate independent of the test lines

At widths (r/48, 1/4, r/48), equal labels force both directed residuals
to be at most r/4. Thus every occupied cell contains only one index.
The horizontal and vertical width ratios contribute one inverse power
of r each per real coordinate.
-/

@[expose] public section
namespace Projective

open Shift Cells Finset

theorem sparse_rough_at (K : Type) [RCLike K] (H : ℝ) :
    SparseUpperAt K ((2 * dim K : ℕ) : ℝ) H := by
  intro ζ hζ
  have ho := overlap_pos K
  refine ⟨overlap K * 36864 ^ dim K, by positivity, ?_⟩
  intro r hr hr' ι _ x _ hbox _ _ hsep
  let p : Widths := ⟨1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  let t : Widths := ⟨r/48, 1/4, r/48, by positivity, by norm_num, by linarith⟩
  have href : Refines t p := by
    unfold Refines
    dsimp only [p,t]
    exact ⟨by linarith,by norm_num,by linarith⟩
  let o : Flag K := ⟨0,0,0⟩
  have hb (i : ι) (_ : i ∈ (univ : Finset ι)) :
      InBox o (4 * p.u) (4 * p.w) (12 * p.v) (x i) := by
    obtain ⟨ha,hb,hc⟩ := hbox i
    simp only [InBox, o, p, Shift.residual, intercept, sub_zero, zero_mul]
    exact ⟨by linarith,by linarith,by linarith⟩
  have hinj : Function.Injective (fun i => label t (x i)) := by
    intro i j he
    by_contra hne
    have h₁ := same_cell t (x := x i) (y := x j) he
    have h₂ := same_cell t (x := x j) (y := x i) he.symm
    apply hsep i j hne
    simp only [InBox,t] at h₁ h₂
    exact ⟨h₁.1.trans (by linarith),h₁.2.1.trans (by norm_num),
      h₁.2.2.trans (by push_cast; linarith),h₂.2.2.trans (by push_cast; linarith)⟩
  have hcount := count_enlarged univ x href hb
  rw [occupied, card_image_of_injective _ hinj, card_univ] at hcount
  have he : ratio p t = 36864 * (1/r)^2 := by
    dsimp only [ratio,p,t]
    ring
  rw [he, mul_pow, ← mul_assoc, ← pow_mul, ← Real.rpow_natCast (1/r) (2 * dim K)] at hcount
  refine hcount.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hr).mpr hr')
    (le_add_of_nonneg_right hζ.le)

theorem real_sparse_rough_at (H : ℝ) : SparseUpperAt ℝ 2 H := by
  simpa using sparse_rough_at ℝ H

theorem complex_sparse_rough_at (H : ℝ) : SparseUpperAt ℂ 4 H := by
  simpa using sparse_rough_at ℂ H

end Projective
