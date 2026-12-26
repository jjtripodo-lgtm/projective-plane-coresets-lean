module

public import Sparse
public import Packing

/-!
# Elementary bounds for sparse families

A point cell of mesh r/100 determines both directed residuals up to r/4
when the slopes have norm at most five. One extra slope cell of fixed
mesh 1/4 ensures the remaining closeness condition. Only the point cells
contribute powers of the inverse scale.
-/

@[expose] public section
noncomputable section

namespace Projective

open Shift

variable {K : Type} [RCLike K]

private def cell {R δ : ℝ} (hδ : 0 < δ) (z : ℝ) (hz : |z| ≤ R) :
    Fin (⌊2 * R / δ⌋₊ + 1) :=
  ⟨⌊(z + R) / δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hz).2]) hδ.le))⟩

private def HasGrid (K : Type) [RCLike K] (n : ℕ) : Prop :=
  ∀ (R δ : ℝ), 0 < δ →
    ∃ f : ∀ z : K, ‖z‖ ≤ R → Fin n → Fin (⌊2 * R / δ⌋₊ + 1),
      ∀ (z w : K) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R), f z hz = f w hw → ‖z - w‖ ≤ 2 * δ

private theorem real_grid : HasGrid ℝ 1 := by
  intro R δ hδ
  refine ⟨fun z hz _ => cell hδ z (by rwa [Real.norm_eq_abs] at hz), ?_⟩
  intro z w hz hw h
  rw [Real.norm_eq_abs] at hz hw ⊢
  have hs := Packing.same_cell hδ hz hw (congrArg Fin.val (congrFun h 0))
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * δ)).mp
  rw [sq_abs]
  linarith only [hs, sq_nonneg δ]

private theorem complex_grid : HasGrid ℂ 2 := by
  intro R δ hδ
  have hre (z : ℂ) (hz : ‖z‖ ≤ R) := (Complex.abs_re_le_norm z).trans hz
  have him (z : ℂ) (hz : ‖z‖ ≤ R) := (Complex.abs_im_le_norm z).trans hz
  refine ⟨fun z hz => ![cell hδ z.re (hre z hz), cell hδ z.im (him z hz)], ?_⟩
  intro z w hz hw h
  have hr := Packing.same_cell hδ (hre z hz) (hre w hw) (congrArg Fin.val (congrFun h 0))
  have hi := Packing.same_cell hδ (him z hz) (him w hw) (congrArg Fin.val (congrFun h 1))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * δ)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith only [hr, hi, sq_nonneg δ]

private theorem grid_residual {r : ℝ} (hr : 0 < r) {p q : Flag K}
    (hc : ‖p.c‖ ≤ 5) (ha : ‖q.a - p.a‖ ≤ 2 * (r / 100))
    (hb : ‖q.b - p.b‖ ≤ 2 * (r / 100)) :
    ‖residual p (intercept p) q‖ ≤ r / 4 := by
  have he : residual p (intercept p) q = (q.b - p.b) - p.c * (q.a - p.a) := by
    unfold Shift.residual intercept
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  linarith only [hr, hb, mul_le_mul hc ha (norm_nonneg _) (by norm_num)]

private theorem grid_count {n : ℕ} (grid : HasGrid K n) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {ι : Type} [Fintype ι] (x : ι → Flag K)
    (hbox : ∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 5)
    (hsep : ∀ i j, i ≠ j → ¬Close r (x i) (x j)) :
    Fintype.card ι ≤ (⌊2 * 1 / (r / 100)⌋₊ + 1) ^ (2 * n) *
      (⌊2 * (5 : ℝ) / (1 / 4)⌋₊ + 1) ^ n := by
  obtain ⟨f, hf⟩ := grid 1 (r / 100) (by positivity)
  obtain ⟨g, hg⟩ := grid 5 (1 / 4) (by norm_num)
  let label := fun i => ((f _ (hbox i).1, f _ (hbox i).2.1), g _ (hbox i).2.2)
  have hinj : Function.Injective label := by
    intro i j hij
    by_contra hne
    apply hsep i j hne
    have ha := hf _ _ (hbox j).1 (hbox i).1 (congrArg Prod.fst (congrArg Prod.fst hij.symm))
    have hb := hf _ _ (hbox j).2.1 (hbox i).2.1 (congrArg Prod.snd (congrArg Prod.fst hij.symm))
    have hc := hg _ _ (hbox j).2.2 (hbox i).2.2 (congrArg Prod.snd hij.symm)
    refine ⟨by linarith only [hr', ha], by linarith only [hc],
      grid_residual hr (hbox i).2.2 ha hb, ?_⟩
    rw [norm_sub_rev] at ha hb
    exact grid_residual hr (hbox j).2.2 ha hb
  have hcard := Fintype.card_le_of_injective label hinj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  rw [Nat.mul_comm 2 n, pow_mul, sq]
  exact hcard

private theorem rough_from_grid {n : ℕ} (grid : HasGrid K n) :
    SparseUpper K ((2 * n : ℕ) : ℝ) := by
  intro ζ hζ
  refine ⟨201 ^ (2 * n) * 41 ^ n, by positivity, ?_⟩
  intro r hr hr' ι _ x _ hbox _ _ hsep
  have hx : 1 ≤ 1 / r := (one_le_div hr).mpr hr'
  have hw : (⌊2 * 1 / (r / 100)⌋₊ : ℝ) + 1 ≤ 201 * (1 / r) := by
    have hf := Nat.floor_le (by positivity : 0 ≤ 2 * 1 / (r / 100))
    have he : 2 * 1 / (r / 100) = 200 * (1 / r) := by ring
    linarith only [hx, hf, he]
  have hc : (⌊2 * (5 : ℝ) / (1 / 4)⌋₊ : ℝ) + 1 ≤ 41 := by
    linarith only [Nat.floor_le (by norm_num : 0 ≤ 2 * (5 : ℝ) / (1 / 4))]
  refine (Nat.cast_le.mpr (grid_count grid hr hr' x hbox hsep)).trans ?_
  push_cast
  calc
    _ ≤ (201 * (1 / r)) ^ (2 * n) * 41 ^ n :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hw _) (pow_le_pow_left₀ (by positivity) hc _)
        (by positivity) (by positivity)
    _ = (201 ^ (2 * n) * 41 ^ n) * (1 / r) ^ ((2 * n : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hx
      push_cast
      exact le_add_of_nonneg_right hζ.le

theorem real_sparse_rough : SparseUpper ℝ 2 := by
  simpa using rough_from_grid real_grid

theorem complex_sparse_rough : SparseUpper ℂ 4 := by
  simpa using rough_from_grid complex_grid

end Projective
