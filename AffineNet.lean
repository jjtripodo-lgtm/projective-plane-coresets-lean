module

public import AffineModel
public import Nets

/-!
# Polynomial query nets for unbounded affine offsets

After subtracting the common offset, the cost approaches the real part of
the linear term. Cap the offset for the grid label and represent each occupied
label by an original normalized line. The cost comparison accounts for
truncation on both the query and its chosen representative.
-/

@[expose] public section
noncomputable section

namespace Projective

namespace AffineNet

variable {K : Type*} [RCLike K]

def score (w : K) (t : ℝ) : ℝ := ‖w + (t : K)‖ - t

def linear (L : Line K) (z : Point K) : K := L.A * z.val.1 + L.B * z.val.2

theorem coeff (L : Line K) : ‖L.A‖ ≤ 1 ∧ ‖L.B‖ ≤ 1 := by
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    linarith only [L.unit, sq_nonneg ‖L.B‖]
  · apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    linarith only [L.unit, sq_nonneg ‖L.A‖]

theorem linear_bound (L : Line K) (z : Point K) : ‖linear L z‖ ≤ 2 := by
  unfold linear
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have ha := mul_le_of_le_one_right (norm_nonneg L.A) z.property.1
  have hb := mul_le_of_le_one_right (norm_nonneg L.B) z.property.2
  linarith only [ha, hb, (coeff L).1, (coeff L).2]

/-- The difference of squares equals the square of the imaginary part.
A large offset bounds the other factor away from zero. -/
theorem tail {w : K} {t ε : ℝ} (hw : ‖w‖ ≤ 2) (hε : 0 < ε)
    (hs : ε ≤ 1) (ht : 128 / ε ≤ t) :
    RCLike.re w ≤ score w t ∧ score w t ≤ RCLike.re w + ε / 16 := by
  have hr := (abs_le.mp ((RCLike.abs_re_le_norm w).trans hw)).1
  have hi := (RCLike.abs_im_le_norm w).trans hw
  have hsq := RCLike.norm_sq_eq_def (z := w + (t : K))
  have hlow := RCLike.re_le_norm (w + (t : K))
  rw [map_add, map_add, RCLike.ofReal_re, RCLike.ofReal_im, add_zero] at hsq
  rw [map_add, RCLike.ofReal_re] at hlow
  unfold score
  constructor
  · linarith only [hlow]
  have hmul : 64 ≤ ε * (‖w + (t : K)‖ + (RCLike.re w + t)) := by
    have h₁ := (div_le_iff₀ hε).mp ht
    have h₂ := mul_le_mul_of_nonneg_left hr hε.le
    have h₃ := mul_nonneg hε.le (norm_nonneg (w + (t : K)))
    linarith only [h₁, h₂, h₃, hs]
  have hquad : (‖w + (t : K)‖ - (RCLike.re w + t)) *
      (‖w + (t : K)‖ + (RCLike.re w + t)) ≤ 4 := by
    have h := (sq_le_sq₀ (abs_nonneg _) zero_le_two).mpr hi
    rw [sq_abs] at h
    linarith only [h, hsq]
  have hpos : 0 < ‖w + (t : K)‖ + (RCLike.re w + t) := by
    by_contra! hn
    linarith only [hmul, mul_nonpos_of_nonneg_of_nonpos hε.le hn]
  by_contra! hbad
  linarith only [mul_lt_mul_of_pos_right hbad hpos, hquad, hmul]

theorem truncation {w : K} (t : ℝ) {ε : ℝ} (hw : ‖w‖ ≤ 2) (hε : 0 < ε)
    (hs : ε ≤ 1) : |score w t - score w (min t (128 / ε))| ≤ ε / 16 := by
  rcases le_total t (128 / ε) with h | h
  · rw [min_eq_left h, sub_self, abs_zero]
    positivity
  · rw [min_eq_right h]
    obtain ⟨h₁, h₂⟩ := tail hw hε hs h
    obtain ⟨h₃, h₄⟩ := tail hw hε hs (le_refl (128 / ε))
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, h₃, h₄]

theorem score_change (w v : K) (t u : ℝ) :
    |score w t - score v u| ≤ ‖w - v‖ + 2 * |t - u| := by
  have h := abs_norm_sub_norm_le (w + (t : K)) (v + (u : K))
  rw [add_sub_add_comm, ← RCLike.ofReal_sub] at h
  have h' := h.trans (norm_add_le _ _)
  rw [RCLike.norm_ofReal] at h'
  unfold score
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [h'])

theorem linear_change (L M : Line K) (z : Point K) :
    ‖linear L z - linear M z‖ ≤ ‖L.A - M.A‖ + ‖L.B - M.B‖ := by
  unfold linear
  rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) z.property.1)
    (mul_le_of_le_one_right (norm_nonneg _) z.property.2)

/-- Five real coordinates suffice, including the capped offset. The line
returned for each occupied label has a unit normal by construction. -/
theorem line_grid {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) :
    ∃ U : Finset (Line K), U.card ≤ (⌊2 * R / δ⌋₊ + 1) ^ 5 ∧
      ∀ L : Line K, ∃ M ∈ U, ‖L.A - M.A‖ ≤ 2 * δ ∧ ‖L.B - M.B‖ ≤ 2 * δ ∧
        |min L.t R - min M.t R| ≤ δ := by
  classical
  have : Nonempty (Line K) := ⟨⟨1, 0, 0, by simp, le_rfl⟩⟩
  let B := ⌊2 * R / δ⌋₊ + 1
  let bin : ∀ y : ℝ, |y| ≤ R → Fin B := fun y hy =>
    ⟨⌊(y + R) / δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hy).2]) hδ.le))⟩
  have hre (w : K) (hw : ‖w‖ ≤ 1) : |RCLike.re w| ≤ R :=
    (RCLike.abs_re_le_norm w).trans (hw.trans hR)
  have him (w : K) (hw : ‖w‖ ≤ 1) : |RCLike.im w| ≤ R :=
    (RCLike.abs_im_le_norm w).trans (hw.trans hR)
  let code : ∀ w : K, ‖w‖ ≤ 1 → Fin B × Fin B :=
    fun w hw => (bin _ (hre w hw), bin _ (him w hw))
  have close (w v : K) (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1)
      (he : code w hw = code v hv) : ‖w - v‖ ≤ 2 * δ := by
    have hr := Packing.same_cell hδ (hre w hw) (hre v hv)
      (congrArg Fin.val (congrArg Prod.fst he))
    have hi := Packing.same_cell hδ (him w hw) (him v hv)
      (congrArg Fin.val (congrArg Prod.snd he))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * δ)).mp
    rw [RCLike.norm_sq_eq_def, map_sub, map_sub]
    linarith only [hr, hi, sq_nonneg δ]
  have ht (L : Line K) : |min L.t R| ≤ R := by
    rw [abs_of_nonneg (le_min L.offset (zero_le_one.trans hR))]
    exact min_le_right _ _
  let label := fun L : Line K =>
    (code L.A (coeff L).1, code L.B (coeff L).2, bin _ (ht L))
  let rep := Function.invFun label
  refine ⟨Finset.univ.image rep, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin]
    unfold B
    exact le_of_eq (by ring)
  intro L
  let M := rep (label L)
  have he : label L = label M := Function.apply_invFun_apply.symm
  have he' := congrArg Prod.snd he
  refine ⟨M, Finset.mem_image_of_mem rep (Finset.mem_univ (label L)),
    close L.A M.A (coeff L).1 (coeff M).1 (congrArg Prod.fst he),
    close L.B M.B (coeff L).2 (coeff M).2 (congrArg Prod.fst he'), ?_⟩
  apply (sq_le_sq₀ (abs_nonneg _) hδ.le).mp
  rw [sq_abs]
  exact Packing.same_cell hδ (ht L) (ht M) (congrArg Fin.val (congrArg Prod.snd he'))

private theorem grid_size {ε : ℝ} (hε : 0 < ε) (hs : ε < 1 / 32768) :
    ((⌊2 * (128 / ε) / (ε / 64)⌋₊ : ℝ) + 1) ^ 5 ≤ (1 / ε) ^ (15 : ℝ) := by
  let x := 1 / ε
  have hx : 32768 < x := by
    have h := one_div_lt_one_div_of_lt hε hs
    rw [one_div_one_div] at h
    exact h
  have h1 : 1 ≤ x ^ 2 := by nlinarith
  have hb : (⌊2 * (128 / ε) / (ε / 64)⌋₊ : ℝ) + 1 ≤ x ^ 3 := by
    have ht : 2 * (128 / ε) / (ε / 64) = 16384 * x ^ 2 := by unfold x; ring
    have hf := Nat.floor_le (by positivity : 0 ≤ 2 * (128 / ε) / (ε / 64))
    have hg := mul_le_mul_of_nonneg_right hx.le (sq_nonneg x)
    linarith only [hf, ht, hg, h1]
  have heq : (1 / ε) ^ (15 : ℝ) = (x ^ 3) ^ 5 := by
    rw [← pow_mul]
    exact (show (1 / ε) ^ (15 : ℝ) = (1 / ε) ^ ((15 : ℕ) : ℝ) by norm_num).trans
      (Real.rpow_natCast _ 15)
  rw [heq]
  exact pow_le_pow_left₀ (by positivity) hb _

/-- One finite set of normalized lines works for every point in the box. -/
theorem uniform_net {ε : ℝ} (hε : 0 < ε) (hs : ε < 1 / 32768) :
    ∃ U : Finset (Line K), (U.card : ℝ) ≤ (1 / ε) ^ (15 : ℝ) ∧
      ∀ L : Line K, ∃ M ∈ U, ∀ z : Point K, |affine L z - affine M z| ≤ ε / 4 := by
  have hs' : ε ≤ 1 := by linarith
  have hR : 1 ≤ 128 / ε := (le_div_iff₀ hε).mpr (by linarith)
  obtain ⟨U, hu, hgrid⟩ := line_grid (K := K) hR (by positivity : 0 < ε / 64)
  have hcard : (U.card : ℝ) ≤ (1 / ε) ^ (15 : ℝ) := by
    refine (Nat.cast_le.mpr hu).trans ?_
    push_cast
    exact grid_size hε hs
  refine ⟨U, hcard, ?_⟩
  intro L
  obtain ⟨M, hm, ha, hb, ht⟩ := hgrid L
  refine ⟨M, hm, ?_⟩
  intro z
  have h₁ := truncation L.t (linear_bound L z) hε hs'
  have h₂ := truncation M.t (linear_bound M z) hε hs'
  have h₃ := score_change (linear L z) (linear M z)
    (min L.t (128 / ε)) (min M.t (128 / ε))
  have h₄ := linear_change L M z
  change |score (linear L z) L.t - score (linear M z) M.t| ≤ _
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ (score (linear L z) (min L.t (128 / ε))) _).trans ?_
  refine (add_le_add h₁ (abs_sub_le _ (score (linear M z) (min M.t (128 / ε))) _)).trans ?_
  linarith only [h₂, h₃, h₄, ha, hb, ht, hε]

end AffineNet

theorem affine_polynomial_nets (K : Type*) [RCLike K] : PolynomialNets (@affine K _) := by
  refine ⟨15, by norm_num, 1 / 32768, by norm_num, ?_⟩
  intro ε hε hs V _
  obtain ⟨U, hu, h⟩ := AffineNet.uniform_net (K := K) hε hs
  refine ⟨U, ?_, hu⟩
  intro L
  obtain ⟨M, hm, hclose⟩ := h L
  exact ⟨M, hm, fun z _ => hclose z⟩

#print axioms AffineNet.tail
#print axioms AffineNet.uniform_net
#print axioms affine_polynomial_nets

end Projective
