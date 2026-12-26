module

public import Mesh

/-!
# Rounding to the bounded lattice
-/

namespace Projective.Mesh

private theorem round_coord {N : ℕ} (hN : 1 ≤ N) (x : ℝ) (hx : |x| ≤ 26) :
    ∃ m : ℤ, |m| ≤ 30 * (N : ℤ) ∧ |(m : ℝ) / N - x| ≤ 1 / (N : ℝ) := by
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one h
  let m := ⌊x * (N : ℝ)⌋
  have he : |(m : ℝ) - x * N| ≤ 1 := by
    rw [abs_le]
    unfold m
    constructor <;> linarith [Int.floor_le (x * N), Int.lt_floor_add_one (x * N)]
  refine ⟨m, ?_, ?_⟩
  · apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    have hxN : |x * N| ≤ 26 * N := by
      rw [abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right hx hp.le
    linarith [abs_sub_abs_le_abs_sub (m : ℝ) (x * N)]
  · have hd : (m : ℝ) / N - x = (m - x * (N : ℝ)) / N := by
      rw [sub_div, mul_div_cancel_right₀ _ hp.ne']
    rw [hd, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right he hp.le

/-- Round both components down. The imaginary term vanishes over the reals. -/
public theorem grid_approx {K : Type} [RCLike K] {N : ℕ} (hN : 1 ≤ N)
    (z : K) (hz : ‖z‖ ≤ 26) : ∃ y : K, Grid N y ∧ ‖y-z‖ ≤ 2 / (N : ℝ) := by
  obtain ⟨m, hm, hr⟩ := round_coord hN _ ((RCLike.abs_re_le_norm z).trans hz)
  obtain ⟨n, hn, hi⟩ := round_coord hN _ ((RCLike.abs_im_le_norm z).trans hz)
  let a := (m : ℝ) / N
  let b := (n : ℝ) / N
  refine ⟨(a : K) + (b : K) * RCLike.I, ⟨m, n, hm, hn, rfl⟩, ?_⟩
  have hI : ‖(RCLike.I : K)‖ ≤ 1 := by
    rw [RCLike.norm_I]
    split <;> simp
  rw [← RCLike.re_add_im z, add_sub_add_comm, ← sub_mul, ← RCLike.ofReal_sub,
    ← RCLike.ofReal_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
  calc
    _ ≤ 1 / (N : ℝ) + 1 / N :=
      add_le_add hr ((mul_le_of_le_one_right (abs_nonneg _) hI).trans hi)
    _ = _ := by ring

#print axioms grid_approx

end Projective.Mesh
