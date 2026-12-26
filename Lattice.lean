module

public import Stability
public import Round
public import Bounds

/-!
# It suffices to count bounded integer configurations at every resolution

The lattice problem has no aspect-ratio or multiplicity parameter. We round the
actual test intercept independently. The two directed tests for a collision
use the exact intercepts recomputed from the rounded flag.
-/

@[expose] public section
namespace Projective.Mesh
open Shift

variable {K : Type} [RCLike K] {p : ℝ}

theorem LatticeUpper.sparse (hp : 0 ≤ p) (h : LatticeUpper K p) : SparseUpper K p := by
  classical
  intro ζ hζ
  obtain ⟨C, hC, count⟩ := h ζ hζ
  refine ⟨C * (201 : ℝ) ^ (p + ζ), by positivity, ?_⟩
  intro r hr hr' ι _ x d hb hs hm hsep
  change ∀ i, ‖d i - intercept (x i)‖ ≤ 20 * r at hs
  let N := ⌊200 / r⌋₊ + 1
  have lo : 200 / r ≤ (N : ℝ) := by
    unfold N
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have hi : (N : ℝ) ≤ 201 * (1/r) := by
    unfold N
    rw [Nat.cast_succ]
    have he := Nat.floor_le (show 0 ≤ 200/r by positivity)
    have he' := (one_le_div hr).mpr hr'
    rw [show 200/r = 200*(1/r) by ring] at he ⊢
    linarith only [he, he']
  have hN : 200 ≤ (N : ℝ) :=
    le_trans ((le_div_iff₀ hr).mpr (by linarith)) lo
  have hn : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have ho : 0 < (N : ℝ) := by linarith
  have h₁ : 200/(N : ℝ) ≤ r := (div_le_iff₀ ho).mpr
    (by linarith only [(div_le_iff₀ hr).mp lo])
  have h₂ : r ≤ 201/(N : ℝ) := (le_div_iff₀ ho).mpr (by
    rw [← mul_div_assoc, mul_one] at hi
    linarith only [(le_div_iff₀ hr).mp hi])
  have hd (i : ι) : ‖d i‖ ≤ 26 := by
    have hf : ‖intercept (x i)‖ ≤ 1 + 5 * 1 :=
      (norm_sub_le _ _).trans (add_le_add (hb i).2.1 (by
        rw [norm_mul]
        exact mul_le_mul (hb i).2.2 (hb i).1 (norm_nonneg _) (by norm_num)))
    linarith only [hf, hr', norm_sub_norm_le (d i) (intercept (x i)), hs i]
  choose a ha using fun i => grid_approx hn (x i).a ((hb i).1.trans (by norm_num))
  choose b hb' using fun i => grid_approx hn (x i).b ((hb i).2.1.trans (by norm_num))
  choose c hc using fun i => grid_approx hn (x i).c ((hb i).2.2.trans (by norm_num))
  choose g hg using fun i => grid_approx hn (d i) (hd i)
  let y (i : ι) : Flag K := ⟨a i, b i, c i⟩
  have hy (i : ι) : Approx N (x i) (y i) :=
    ⟨(hb i).1, (hb i).2.2, (ha i).2, (hb' i).2, (hc i).2⟩
  have diff (i j : ι) :
      |‖Shift.residual (y i) (g i) (y j)‖ - ‖Shift.residual (x i) (d i) (x j)‖| ≤
      20/(N : ℝ) := (abs_norm_sub_norm_le _ _).trans ((hy i).res (hy j) hn (hg i).2)
  have ht (i : ι) : ‖g i - intercept (y i)‖ ≤ 5000 / (N : ℝ) := by
    rw [norm_sub_rev]
    have hsi := hs i
    rw [norm_sub_rev] at hsi
    change ‖Shift.residual (x i) (d i) (x i)‖ ≤ _ at hsi
    change ‖Shift.residual (y i) (g i) (y i)‖ ≤ _
    have he := (abs_le.mp (diff i i)).2
    have hv := one_div_pos.mpr ho
    simp only [div_eq_mul_inv] at he h₂ hv ⊢
    linarith only [hsi, h₂, he, hv]
  have miss (i j : ι) : 1/(N : ℝ) ≤ ‖Shift.residual (y i) (g i) (y j)‖ := by
    have he := (abs_le.mp (diff i j)).1
    have hv := one_div_pos.mpr ho
    simp only [div_eq_mul_inv] at he h₁ hv ⊢
    linarith only [hm i j, h₁, he, hv]
  have hc' := count N hn ι y g
    (fun i => ⟨(ha i).1, (hb' i).1, (hc i).1, (hg i).1⟩) ht miss
    (fun i j hij hq => hsep i j hij ((hy i).close (hy j) hN h₁ hq))
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact hc'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ho.le hi (add_nonneg hp hζ.le)) hC.le)

end Projective.Mesh

namespace Projective
open Mesh

theorem from_lattice (hr : LatticeUpper ℝ (3 / 2)) (hc : LatticeUpper ℂ 3) :
    Theorem1 ∧ Theorem2 ∧ Theorem7 :=
  from_sparse (hr.sparse (by norm_num)) (hc.sparse (by norm_num))

#print axioms from_lattice
end Projective
