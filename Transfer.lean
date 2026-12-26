module

public import Lower

/-! The same catalogue gives all four lower estimates. Constants and squared
error are handled before passing to the logarithmic exponent. -/

@[expose] public section
namespace Projective

variable {K : Type*} [RCLike K] {p : ℝ}

/-- At amplitude scale d the lift loses a constant factor three. -/
theorem forced_at_scale (hl : FlagLower K p) (η : ℝ) (hη : 0 < η) :
    ∃ u : ℝ, 0 < u ∧ ∀ d : ℝ, 0 < d → d < u →
      ∃ V : Finset (Site K), V.Nonempty ∧ (1 / d) ^ (p - η) ≤ (V.card : ℝ) ∧
        ∀ T, KeepsZero V T (d ^ 2) → T = V := by
  have ha := half_pos hη
  obtain ⟨δ, hδ, h⟩ := hl (η / 2) ha
  let C := (3 : ℝ) ^ (p - η / 2)
  have hc : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min (δ / 3) (1 / C ^ (η / 2)⁻¹), lt_min (by linarith)
    (one_div_pos.mpr (Real.rpow_pos_of_pos hc _)), ?_⟩
  intro d hd hu
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hu
  have h3 : 0 < 3 * d := by linarith
  obtain ⟨n, z, hz, hn⟩ := h (3 * d) h3 (by linarith)
  obtain ⟨x, s, ho, hg⟩ := Lift.unit_family_to_sites_third hz h3
  have hg' : ∀ i j, i ≠ j → d < amp (x i) (s j) := by
    intro i j hij
    linarith [hg i j hij]
  obtain ⟨V, hV, hf⟩ := forced x s ho hg' hd
  rw [Fintype.card_fin] at hV
  have hb : (1 / d) ^ (p - η) ≤ (V.card : ℝ) := by
    rw [hV]
    apply le_trans _ hn
    apply le_of_mul_le_mul_left _ hc
    calc
      C * (1 / d) ^ (p - η) ≤ (1 / d) ^ (p - η + η / 2) := absorb_factor _ hc ha hd hd₂
      _ = C * (1 / (3 * d)) ^ (p - η / 2) := by
        unfold C
        rw [← Real.mul_rpow (by norm_num) (one_div_pos.mpr h3).le,
          show (3 : ℝ) * (1 / (3 * d)) = 1 / d by field_simp,
          show p - η + η / 2 = p - η / 2 by ring]
  have hpos : (0 : ℝ) < V.card :=
    (Real.rpow_pos_of_pos (one_div_pos.mpr hd) _).trans_le hb
  exact ⟨V, Finset.card_pos.mp (by exact_mod_cast hpos), hb, hf⟩

theorem lower_linear (hl : FlagLower K p) :
    Lower (Keeps (@amp K _)) p ∧ Lower (Keeps (@far K _)) p := by
  have aux (cost : Site K → Site K → ℝ)
      (h : ∀ {V T : Finset (Site K)} {d : ℝ}, Keeps cost V T d → 0 ≤ d →
        d < Real.pi / 2 → KeepsZero V T (d ^ 2)) : Lower (Keeps cost) p := by
    intro η hη
    obtain ⟨u, hu, hf⟩ := forced_at_scale hl η hη
    refine ⟨min u (Real.pi / 2), lt_min hu Real.pi_div_two_pos, ?_⟩
    intro d hd hd'
    obtain ⟨V, hV, hn, hforce⟩ := hf d hd (lt_min_iff.mp hd').1
    refine ⟨V, hV, ?_⟩
    intro T ht
    rw [hforce T (h ht hd.le (lt_min_iff.mp hd').2)]
    exact hn
  exact ⟨aux amp (fun ha _ _ => amp_zero ha), aux far (fun h => far_zero h)⟩

theorem lower_squared (hl : FlagLower K p) :
    Lower (@KeepsZero K _) (p / 2) ∧ Lower (Keeps (@born K _)) (p / 2) := by
  have h : Lower (@KeepsZero K _) (p / 2) := by
    intro η hη
    obtain ⟨u, hu, hf⟩ := forced_at_scale hl (2 * η) (by linarith)
    refine ⟨u ^ 2, pow_pos hu _, ?_⟩
    intro ε hε he
    obtain ⟨V, hV, hn, hforce⟩ := hf (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
      ((Real.sqrt_lt' hu).mpr he)
    rw [Real.sq_sqrt hε.le] at hforce
    refine ⟨V, hV, ?_⟩
    intro T ht
    rw [hforce T ht, show p / 2 - η = (p - 2 * η) / 2 by ring,
      Real.rpow_div_two_eq_sqrt _ (one_div_pos.mpr hε).le,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    exact hn
  refine ⟨h, ?_⟩
  intro η hη
  obtain ⟨u, hu, hg⟩ := h η hη
  refine ⟨u, hu, ?_⟩
  intro ε hε he
  obtain ⟨V, hV, hf⟩ := hg ε hε he
  exact ⟨V, hV, fun T ht => hf T (born_zero ht)⟩

/-- Uniform control of amplitude suffices for the restricted zero-minimum queries. -/
theorem zero_upper (hu : Upper (Keeps (@amp K _)) p) : Upper (@KeepsZero K _) (p / 2) := by
  intro η hη
  obtain ⟨u, hu', h⟩ := hu (2 * η) (by linarith)
  refine ⟨u ^ 2, pow_pos hu' _, ?_⟩
  intro ε hε he V hV
  obtain ⟨T, ht, hn⟩ := h (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    ((Real.sqrt_lt' hu').mpr he) V hV
  have hz := amp_zero ht
  rw [Real.sq_sqrt hε.le] at hz
  refine ⟨T, hz, ?_⟩
  rw [show p / 2 + η = (p + 2 * η) / 2 by ring,
    Real.rpow_div_two_eq_sqrt _ (one_div_pos.mpr hε).le,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  exact hn

end Projective
