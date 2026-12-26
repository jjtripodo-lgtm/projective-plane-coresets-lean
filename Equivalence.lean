module

public import Reverse
public import Bands
public import Affine
public import AffineNet

/-!
# Which geometric estimates suffice and which are necessary?

These statements quantify over the exponent. No numerical incidence
estimate or counting assumption is used in their proofs.
-/

@[expose] public section
namespace Projective

variable {K : Type*} [RCLike K] {p : ℝ}

def FlagExponent (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  FlagUpper K p ∧ FlagLower K p

theorem flags_iff_farthest (K : Type*) [RCLike K] (p : ℝ) :
    FlagExponent K p ↔ Sharp (Keeps (@far K _)) p := by
  constructor
  · exact fun h => sharp_of_bounds (far_upper_of_flags h.1) (lower_linear h.2).2
  intro h
  obtain ⟨hu, hl⟩ := split_sharp h
  exact ⟨flags_upper_from_zero (upper_zero_from_linear (fun h => far_zero h) hu),
    flags_lower_from_linear Project.far_controls (far_polynomial_nets K) hl⟩

theorem flags_iff_amplitude (K : Type*) [RCLike K] (p : ℝ) :
    FlagExponent K p ↔ Sharp (Keeps (@amp K _)) p := by
  constructor
  · exact fun h => sharp_of_bounds (amp_upper_of_flags h.1) (lower_linear h.2).1
  intro h
  obtain ⟨hu, hl⟩ := split_sharp h
  exact ⟨flags_upper_from_zero (zero_upper hu),
    flags_lower_from_linear Project.amp_controls (amp_polynomial_nets K) hl⟩

theorem flags_iff_zero (K : Type*) [RCLike K] (p : ℝ) :
    FlagExponent K p ↔ Sharp (@KeepsZero K _) (p / 2) := by
  constructor
  · exact fun h => sharp_of_bounds (zero_upper (amp_upper_of_flags h.1)) (lower_squared h.2).1
  intro h
  obtain ⟨hu, hl⟩ := split_sharp h
  exact ⟨flags_upper_from_zero hu,
    flags_lower_from_linear Project.amp_controls (amp_polynomial_nets K)
      (linear_lower_from_zero hl)⟩

theorem affine_of_flags (K : Type*) [RCLike K] (p : ℝ) :
    FlagExponent K p → Sharp (Keeps (@affine K _)) p := by
  intro h
  have : Nonempty (Line K) := line_nonempty K
  exact sharp_of_bounds (upper_of_polynomial_nets _ _ (affine_polynomial_nets K)
    (affine_isolation_of_flags h.1)) (affine_lower_of_flags h.2)

theorem bands_of_upper (hu : Upper (Keeps (@born K _)) (p / 2)) :
    PositiveBandBound K p := by
  classical
  intro ζ hζ
  obtain ⟨u, hu', hh⟩ := hu (ζ / 2) (half_pos hζ)
  refine ⟨1, Real.sqrt u, zero_lt_one, Real.sqrt_pos.mpr hu', ?_⟩
  intro d hd hcut r _ _ A f _ hsep
  have he : 0 < d ^ 2 := pow_pos hd _
  have hs : d ^ 2 < u := by
    simpa only [Real.sq_sqrt hu'.le] using pow_lt_pow_left₀ hcut hd.le (by decide : 2 ≠ 0)
  by_cases hne : A.Nonempty
  · obtain ⟨T, ht, hn⟩ := hh _ he hs (A.image f) (hne.image f)
    have hinj : Set.InjOn f A := by
      intro i hi j hj hij
      by_contra h
      have hg := hsep i hi j hj h
      rw [hij] at hg
      linarith
    have hsub : A.image f ⊆ T := by
      intro t hmem
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨v, hv, hv'⟩ := ht.2.2 i (f i) (Finset.mem_image_of_mem f hi)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (ht.1 hv)
      by_cases hij : i = j
      · exact hij.symm ▸ hv
      · exact False.elim ((not_lt_of_ge hv') (hsep i hi j hj hij))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hc
    rw [show p / 2 + ζ / 2 = (p + ζ) / 2 by ring,
      Real.rpow_div_two_eq_sqrt _ (one_div_pos.mpr he).le,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq hd.le] at hn
    rw [one_mul]
    exact (Nat.cast_le.mpr hc).trans hn
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

theorem flags_bands_iff_probability (K : Type*) [RCLike K] (p : ℝ) :
    FlagExponent K p ∧ PositiveBandBound K p ↔
      Sharp (@KeepsZero K _) (p / 2) ∧ Sharp (Keeps (@born K _)) (p / 2) := by
  constructor
  · rintro ⟨h, hb⟩
    have : Nonempty (Site K) := Project.site_nonempty
    have hi := born_isolation_of_bands (amp_isolation_of_flags h.1) hb
    exact ⟨(flags_iff_zero K p).mp h,
      sharp_of_bounds (upper_of_polynomial_nets _ _ (born_polynomial_nets K) hi)
        (lower_squared h.2).2⟩
  · rintro ⟨hz, h⟩
    exact ⟨(flags_iff_zero K p).mpr hz, bands_of_upper (split_sharp h).1⟩

end Projective
