module

public import Upper
public import Packing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polynomial query nets on the real and complex projective planes

Use the three real and three imaginary coordinates of unit representatives.
For an occupied grid cell choose a unit representative in that cell. The
same net works for amplitude, probability and negative projective distance.
-/

@[expose] public section
noncomputable section

namespace Projective

variable {K : Type*} [RCLike K]

namespace Nets

/-- Each of the three coordinates has modulus at most one. -/
theorem coord_le (x : Site K) (i : Fin 3) : ‖x.val i‖ ≤ 1 := by
  have h : ‖x.val i‖ ^ 2 ≤ ∑ j, ‖x.val j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖x.val j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [x.property] at h
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)

/-- Pick a point in each occupied cell. No rounded vector is required to be a unit vector. -/
theorem site_grid [Nonempty (Site K)] {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Site K), U.card ≤ (⌊2 / δ⌋₊ + 1) ^ 6 ∧
      ∀ x : Site K, ∃ q ∈ U, ∀ i, ‖x.val i - q.val i‖ ≤ 2 * δ := by
  classical
  let B := ⌊2 / δ⌋₊ + 1
  let label₁ : ∀ y : ℝ, |y| ≤ 1 → Fin B := fun y hy =>
    ⟨⌊(y + 1) / δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hy).2]) hδ.le))⟩
  have hre (x : Site K) (i : Fin 3) : |RCLike.re (x.val i)| ≤ 1 :=
    (RCLike.abs_re_le_norm _).trans (coord_le x i)
  have him (x : Site K) (i : Fin 3) : |RCLike.im (x.val i)| ≤ 1 :=
    (RCLike.abs_im_le_norm _).trans (coord_le x i)
  let label : Site K → (Fin 3 → Fin B × Fin B) := fun x i =>
    (label₁ _ (hre x i), label₁ _ (him x i))
  let rep := Function.invFun label
  refine ⟨Finset.univ.image rep, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, ← sq, ← pow_mul]
  intro x
  let q := rep (label x)
  have hq : label x = label q := Function.apply_invFun_apply.symm
  refine ⟨q, Finset.mem_image_of_mem rep (Finset.mem_univ (label x)), ?_⟩
  intro i
  have hr := Packing.same_cell hδ (hre x i) (hre q i)
    (congrArg Fin.val (congrArg Prod.fst (congrFun hq i)))
  have hi := Packing.same_cell hδ (him x i) (him q i)
    (congrArg Fin.val (congrArg Prod.snd (congrFun hq i)))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * δ)).mp
  rw [RCLike.norm_sq_eq_def, map_sub, map_sub]
  linarith only [hr, hi, sq_nonneg δ]

theorem amp_nonneg (x s : Site K) : 0 ≤ amp x s := norm_nonneg _

theorem amp_le_one (x s : Site K) : amp x s ≤ 1 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖x.val i‖) (fun i => ‖s.val i‖)
  rw [x.property, s.property, one_mul] at hc
  unfold amp
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).mp
  simpa using hc

theorem amp_change {x q : Site K} (s : Site K) {δ : ℝ}
    (h : ∀ i, ‖x.val i - q.val i‖ ≤ 2 * δ) : |amp x s - amp q s| ≤ 6 * δ := by
  unfold amp
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, 2 * δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, ← star_sub, norm_mul, norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg _) (coord_le s i)).trans (h i)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem born_change (x q s : Site K) :
    |born x s - born q s| ≤ 2 * |amp x s - amp q s| := by
  rw [born, born, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (amp_nonneg x s) (amp_nonneg q s))]
  exact mul_le_mul_of_nonneg_right (by linarith [amp_le_one x s, amp_le_one q s]) (abs_nonneg _)

private theorem sin_half_le {u : ℝ} (hu : 0 ≤ u) (hpi : u ≤ Real.pi / 2) :
    u / 2 ≤ Real.sin u := by
  have h : 1 / (2 : ℝ) ≤ 2 / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  exact (show u / 2 = (1 / 2) * u by ring).trans_le
    ((mul_le_mul_of_nonneg_right h hu).trans (Real.mul_le_sin hu hpi))

/-- For nonnegative angles up to π/2, the squared angular error is
controlled by the cosine error, including at zero. -/
private theorem ordered_angles {u v : ℝ} (hv : 0 ≤ v) (hu : u ≤ Real.pi / 2)
    (hvu : v ≤ u) : (u - v) ^ 2 ≤ 8 * (Real.cos v - Real.cos u) := by
  have ha : (u - v) / 4 ≤ Real.sin ((u + v) / 2) :=
    (show (u - v) / 4 ≤ (u + v) / 2 / 2 by linarith).trans
      (sin_half_le (by linarith) (by linarith))
  have hb : (u - v) / 4 ≤ Real.sin ((u - v) / 2) :=
    (show (u - v) / 4 = (u - v) / 2 / 2 by ring).trans_le
      (sin_half_le (by linarith) (by linarith))
  have hz : 0 ≤ (u - v) / 4 := by linarith
  have h := mul_le_mul ha hb hz (hz.trans ha)
  linarith only [h, Real.cos_sub_cos u v]

theorem far_change (x q s : Site K) :
    (far x s - far q s) ^ 2 ≤ 8 * |amp x s - amp q s| := by
  have hx := amp_nonneg x s
  have hq := amp_nonneg q s
  have hcx := Real.cos_arccos (by linarith : -1 ≤ amp x s) (amp_le_one x s)
  have hcq := Real.cos_arccos (by linarith : -1 ≤ amp q s) (amp_le_one q s)
  unfold far
  rcases le_total (amp x s) (amp q s) with h | h
  · have hp := ordered_angles (Real.arccos_nonneg _) (Real.arccos_le_pi_div_two.mpr hx)
      (Real.arccos_le_arccos h)
    rw [hcx, hcq] at hp
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hp]
  · have hp := ordered_angles (Real.arccos_nonneg _) (Real.arccos_le_pi_div_two.mpr hq)
      (Real.arccos_le_arccos h)
    rw [hcx, hcq] at hp
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hp]

private theorem grid_size {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4096) :
    ((⌊2 / (ε ^ 2 / 1024)⌋₊ : ℝ) + 1) ^ 6 ≤ (1 / ε) ^ (18 : ℝ) := by
  let x := 1 / ε
  have hx : 4096 < x := by
    have h := one_div_lt_one_div_of_lt hε hsmall
    rw [one_div_one_div] at h
    exact h
  have h1 : 1 ≤ x ^ 2 := by nlinarith
  have hs : (⌊2 / (ε ^ 2 / 1024)⌋₊ : ℝ) + 1 ≤ x ^ 3 := by
    have ht : 2 / (ε ^ 2 / 1024) = 2048 * x ^ 2 := by
      unfold x
      rw [one_div, inv_pow]
      ring
    have hf := Nat.floor_le (by positivity : 0 ≤ 2 / (ε ^ 2 / 1024))
    have hg := mul_le_mul_of_nonneg_right hx.le (sq_nonneg x)
    linarith only [hf, ht, hg, h1]
  have heq : (1 / ε) ^ (18 : ℝ) = (x ^ 3) ^ 6 := by
    rw [← pow_mul]
    exact (show (1 / ε) ^ (18 : ℝ) = (1 / ε) ^ ((18 : ℕ) : ℝ) by norm_num).trans
      (Real.rpow_natCast _ 18)
  rw [heq]
  exact pow_le_pow_left₀ (by positivity) hs _

/-- The net controls every site, so the same net works for all finite catalogues. -/
theorem common_net [Nonempty (Site K)] {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1 / 4096) :
    ∃ U : Finset (Site K), (U.card : ℝ) ≤ (1 / ε) ^ (18 : ℝ) ∧
      ∀ V : Finset (Site K), CostNet amp V U ε ∧ CostNet born V U ε ∧ CostNet far V U ε := by
  let δ := ε ^ 2 / 1024
  obtain ⟨U, hu, hgrid⟩ := site_grid (K := K) (by unfold δ; positivity : 0 < δ)
  have hsize : (U.card : ℝ) ≤ (1 / ε) ^ (18 : ℝ) := by
    refine (Nat.cast_le.mpr hu).trans ?_
    push_cast
    exact grid_size hε hsmall
  have hlin : 12 * δ ≤ ε / 4 := by
    unfold δ
    linarith only [hε, mul_lt_mul_of_pos_left hsmall hε]
  refine ⟨U, hsize, ?_⟩
  intro V
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨q, hq, hnear⟩ := hgrid x
    refine ⟨q, hq, fun s _ => ?_⟩
    linarith only [hε, hlin, amp_change s hnear]
  · intro x
    obtain ⟨q, hq, hnear⟩ := hgrid x
    refine ⟨q, hq, fun s _ => ?_⟩
    linarith only [hlin, amp_change s hnear, born_change x q s]
  · intro x
    obtain ⟨q, hq, hnear⟩ := hgrid x
    refine ⟨q, hq, fun s _ => ?_⟩
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ ε / 4)).mp
    rw [sq_abs]
    have ha := amp_change s hnear
    unfold δ at ha
    linarith only [ha, far_change x q s, sq_nonneg ε]

end Nets

theorem amp_polynomial_nets (K : Type*) [RCLike K] : PolynomialNets (@amp K _) := by
  refine ⟨18, by norm_num, 1 / 4096, by norm_num, ?_⟩
  intro ε hε hs V hV
  have : Nonempty (Site K) := ⟨hV.choose⟩
  obtain ⟨U, hu, h⟩ := Nets.common_net (K := K) hε hs
  exact ⟨U, (h V).1, hu⟩

theorem born_polynomial_nets (K : Type*) [RCLike K] : PolynomialNets (@born K _) := by
  refine ⟨18, by norm_num, 1 / 4096, by norm_num, ?_⟩
  intro ε hε hs V hV
  have : Nonempty (Site K) := ⟨hV.choose⟩
  obtain ⟨U, hu, h⟩ := Nets.common_net (K := K) hε hs
  exact ⟨U, (h V).2.1, hu⟩

theorem far_polynomial_nets (K : Type*) [RCLike K] : PolynomialNets (@far K _) := by
  refine ⟨18, by norm_num, 1 / 4096, by norm_num, ?_⟩
  intro ε hε hs V hV
  have : Nonempty (Site K) := ⟨hV.choose⟩
  obtain ⟨U, hu, h⟩ := Nets.common_net (K := K) hε hs
  exact ⟨U, (h V).2.2, hu⟩

#print axioms Nets.common_net
#print axioms amp_polynomial_nets
#print axioms born_polynomial_nets
#print axioms far_polynomial_nets

end Projective
