module

public import AffineModel
public import Lower

/-!
# Flag bounds and affine line queries

Choose the phase of the equation to make its constant coefficient nonnegative.
For the reverse direction, translate the line parallel to itself until it
contains the selected point. The reverse triangle inequality controls the loss.
-/

@[expose] public section
noncomputable section

namespace Projective

theorem line_nonempty (K : Type*) [RCLike K] : Nonempty (Line K) := by
  exact ⟨⟨1, 0, 0, by simp, le_rfl⟩⟩

variable {K : Type*} [RCLike K] {p : ℝ}

namespace Affine

open Shift

/-- Unit scalar rotating the constant coefficient to a nonnegative real.
At zero the identity suffices. -/
def phase (c : K) : K := if c = 0 then 1 else (‖c‖ : K) / c

theorem phase_unit (c : K) : ‖phase c‖ = 1 := by
  unfold phase
  split
  · exact norm_one
  · rename_i hc
    rw [norm_div, RCLike.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hc)]

theorem phase_mul (c : K) : phase c * c = (‖c‖ : K) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [phase, ite_eq_right hc, div_mul_cancel₀ _ hc]

def equation (a b c : K) (hu : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : Line K :=
  ⟨phase c * a, phase c * b, ‖c‖, by
    rw [norm_mul, norm_mul, phase_unit, one_mul, one_mul, hu], norm_nonneg _⟩

/-- The only change in the cost is a constant independent of the point. -/
theorem equation_cost (a b c : K) (hu : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (z : Point K) :
    affine (equation a b c hu) z = ‖a * z.val.1 + b * z.val.2 + c‖ - ‖c‖ := by
  change ‖phase c * a * z.val.1 + phase c * b * z.val.2 + (‖c‖ : K)‖ - ‖c‖ = _
  rw [← phase_mul, mul_assoc, mul_assoc (phase c) b, ← mul_add, ← mul_add,
    norm_mul, phase_unit, one_mul]

theorem forced_points {δ : ℝ} {n : ℕ} {z : Fin n → NormalFlag K}
    (hz : UnitFamily z δ) (hδ : 0 < δ) :
    ∃ V : Finset (Point K), V.card = n ∧ ∀ T, Keeps affine V T δ → T = V := by
  classical
  let s : Fin n → Point K := fun i => ⟨⟨(z i).x, (z i).y⟩, hz.box i⟩
  let c := fun i => -((z i).A * (z i).x + (z i).B * (z i).y)
  let L := fun i => equation (z i).A (z i).B (c i) (hz.unit i)
  have hcost (i j : Fin n) :
      affine (L i) (s j) = ‖evaluate (z i) (z j)‖ - ‖c i‖ := by
    unfold L
    rw [equation_cost]
    have heq : (z i).A * (s j).val.1 + (z i).B * (s j).val.2 + c i =
        evaluate (z i) (z j) := by
      unfold s c evaluate
      dsimp
      ring
    rw [heq]
  have hgap (i j : Fin n) (hne : i ≠ j) :
      affine (L i) (s i) + δ < affine (L i) (s j) := by
    rw [hcost, hcost, show evaluate (z i) (z i) = 0 by simp [evaluate], norm_zero]
    linarith only [hz.gap i j hne]
  have hinj : Function.Injective s := by
    intro i j heq
    by_contra hij
    have hg := hgap i j hij
    rw [← heq] at hg
    linarith only [hg, hδ]
  refine ⟨Finset.univ.image s, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  intro T h
  apply Finset.Subset.antisymm h.1
  intro t ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨v, hv, hv'⟩ := h.2.2 (L i) (s i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (h.1 hv)
  have heq : i = j := by
    by_contra hij
    exact (hgap i j hij).not_ge hv'
  exact heq.symm ▸ hv

/-- Translating each private query through its own selected point gives
normalized affine flags at the same margin. -/
theorem translate {ι : Type*} (L : ι → Line K) (s : ι → Point K) {r : ℝ}
    (hsep : ∀ i j, i ≠ j → affine (L i) (s i) + r < affine (L i) (s j)) :
    UnitFamily (fun i => ⟨(s i).val.1, (s i).val.2, (L i).A, (L i).B⟩) r := by
  refine ⟨fun i => (L i).unit, fun i => (s i).property, fun i j hij => ?_⟩
  let F := fun k => (L i).A * (s k).val.1 + (L i).B * (s k).val.2 + ((L i).t : K)
  have h : ‖F i‖ - (L i).t + r < ‖F j‖ - (L i).t := hsep i j hij
  have ht : r < ‖F j‖ - ‖F i‖ := by linarith only [h]
  apply lt_of_lt_of_eq (ht.trans_le (norm_sub_norm_le _ _))
  congr 1
  unfold F evaluate
  dsimp
  ring

end Affine

/-- The lower family transfers without loss in the error parameter. -/
theorem affine_lower_of_flags (hl : FlagLower K p) :
    Lower (Keeps (@affine K _)) p := by
  intro η hη
  obtain ⟨δ₀, hδ₀, h⟩ := hl η hη
  refine ⟨δ₀, hδ₀, ?_⟩
  intro ε hε hsmall
  obtain ⟨n, z, hz, hn⟩ := h ε hε hsmall
  obtain ⟨V, hV, hf⟩ := Affine.forced_points hz hε
  have hpos : (0 : ℝ) < n :=
    (Real.rpow_pos_of_pos (one_div_pos.mpr hε) _).trans_le hn
  refine ⟨V, Finset.card_pos.mp ?_, ?_⟩
  · rw [hV]
    exact_mod_cast hpos
  intro T ht
  rw [hf T ht, hV]
  exact hn

theorem affine_isolation_of_flags (hu : FlagUpper K p) :
    IsolationBound (@affine K _) p := by
  intro η hη
  have ha := half_pos hη
  obtain ⟨δ₀, hδ₀, h⟩ := hu (η / 2) ha
  let C := (2 : ℝ) ^ (p + η / 2)
  have hC : 0 < C := Real.rpow_pos_of_pos zero_lt_two _
  refine ⟨min (2 * δ₀) (1 / (C ^ (η / 2)⁻¹)), lt_min (mul_pos zero_lt_two hδ₀)
    (one_div_pos.mpr (Real.rpow_pos_of_pos hC _)), ?_⟩
  intro ε hε hcut A f hsep
  obtain ⟨hsmall, hscale⟩ := lt_min_iff.mp hcut
  let g := A.equivFin.symm
  let L := fun i => (g i).val
  have hs (i j : Fin A.card) (hij : i ≠ j) :
      affine (L i) (f (L i)) + ε / 2 < affine (L i) (f (L j)) :=
    hsep _ (g i).property _ (g j).property (fun he => hij (g.injective (Subtype.ext he)))
  calc
    (A.card : ℝ) ≤ (1 / (ε / 2)) ^ (p + η / 2) :=
      h _ (half_pos hε) (by linarith) _ _ (Affine.translate L (fun i => f (L i)) hs)
    _ = C * (1 / ε) ^ (p + η / 2) := by
      rw [div_div_eq_mul_div, one_mul, ← mul_one_div (2 : ℝ),
        Real.mul_rpow zero_le_two (one_div_pos.mpr hε).le]
    _ ≤ (1 / ε) ^ (p + η / 2 + η / 2) := absorb_factor _ hC ha hε hscale
    _ = (1 / ε) ^ (p + η) := by rw [add_assoc, add_halves]

#print axioms line_nonempty
#print axioms Affine.equation_cost
#print axioms affine_lower_of_flags
#print axioms affine_isolation_of_flags

end Projective
