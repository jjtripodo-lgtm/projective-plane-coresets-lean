module

public import Project
public import Transfer

/-! Converse exponent transfers. A lower bound on the size of every cover
of a hard catalogue produces many separated flags at every small scale. -/

@[expose] public section
namespace Projective
variable {K : Type*} [RCLike K] {p : ℝ}

theorem split_sharp {S : Type*} {keeps : Finset S → Finset S → ℝ → Prop}
    (h : Sharp keeps p) : Upper keeps p ∧ Lower keeps p := by
  constructor
  · intro η hη
    obtain ⟨u, hu, hg⟩ := h η hη
    exact ⟨u, hu, fun ε hε he => (hg ε hε he).1⟩
  · intro η hη
    obtain ⟨u, hu, hg⟩ := h η hη
    exact ⟨u, hu, fun ε hε he => (hg ε hε he).2⟩

theorem flags_upper_from_zero (hu : Upper (@KeepsZero K _) (p / 2)) : FlagUpper K p := by
  intro η hη
  obtain ⟨u, hupos, hg⟩ := hu (η / 4) (by linarith)
  let C := (3 : ℝ) ^ (p + η / 2)
  have hc : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min (3 * Real.sqrt u) (1 / C ^ (η / 2)⁻¹), by positivity, ?_⟩
  intro δ hδ hd n z hz
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, Nat.cast_zero]
    exact Real.rpow_nonneg (one_div_pos.mpr hδ).le _
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hd
  have he : 0 < δ / 3 := by linarith
  have he' : (δ / 3) ^ 2 < u := by
    simpa only [Real.sq_sqrt hupos.le] using
      pow_lt_pow_left₀ (show δ / 3 < Real.sqrt u by linarith) he.le (by decide : 2 ≠ 0)
  obtain ⟨x, s, ho, hsep⟩ := Lift.unit_family_to_sites_third hz hδ
  obtain ⟨V, hV, hf⟩ := forced x s ho hsep he
  rw [Fintype.card_fin] at hV
  obtain ⟨T, hT, ht⟩ := hg _ (pow_pos he 2) he' V (Finset.card_pos.mp (hV.symm ▸ hn))
  rw [hf T hT, hV] at ht
  refine ht.trans ?_
  calc
    _ = C * (1 / δ) ^ (p + η / 2) := by
      unfold C
      rw [show p / 2 + η / 4 = (p + η / 2) / 2 by ring,
        Real.rpow_div_two_eq_sqrt _ (one_div_pos.mpr (pow_pos he 2)).le,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq he.le,
        show 1 / (δ / 3) = 3 * (1 / δ) by field_simp,
        Real.mul_rpow (by norm_num) (one_div_pos.mpr hδ).le]
    _ ≤ (1 / δ) ^ (p + η / 2 + η / 2) := absorb_factor _ hc (half_pos hη) hδ hd₂
    _ = _ := by rw [add_assoc, add_halves]

theorem upper_zero_from_linear {cost : Site K → Site K → ℝ}
    (h : ∀ {V T : Finset (Site K)} {d : ℝ}, Keeps cost V T d → 0 ≤ d →
       d < Real.pi / 2 → KeepsZero V T (d ^ 2))
    (hu : Upper (Keeps cost) p) : Upper (@KeepsZero K _) (p / 2) := by
  intro η hη
  obtain ⟨u, hu', hg⟩ := hu (2 * η) (by linarith)
  let b := min u (Real.pi / 2)
  have hb := lt_min hu' Real.pi_div_two_pos
  refine ⟨b ^ 2, pow_pos hb _, ?_⟩
  intro ε hε he V hV
  obtain ⟨hs, hs'⟩ := lt_min_iff.mp ((Real.sqrt_lt' hb).mpr he)
  obtain ⟨T, ht, hn⟩ := hg (Real.sqrt ε) (Real.sqrt_pos.mpr hε) hs V hV
  have hz := h ht (Real.sqrt_nonneg _) hs'
  rw [Real.sq_sqrt hε.le] at hz
  refine ⟨T, hz, ?_⟩
  rw [show p / 2 + η = (p + 2 * η) / 2 by ring,
    Real.rpow_div_two_eq_sqrt _ (one_div_pos.mpr hε).le,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  exact hn

theorem flags_lower_from_linear {cost : Site K → Site K → ℝ}
    (hc : Project.Controls cost) (hnet : PolynomialNets cost)
    (hl : Lower (Keeps cost) p) : FlagLower K p := by
  have : Nonempty (Site K) := Project.site_nonempty
  intro η hη
  let a := η / 4
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨u, hu, hlo⟩ := hl a ha
  obtain ⟨w, hw, hsmall⟩ := hnet.small a ha
  let C := 3 * (16 : ℝ) ^ (p - η)
  have hC : 0 < C := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  let b := min (min u w) (min 1 (1 / C ^ a⁻¹))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b / 16, by positivity, ?_⟩
  intro δ hδ hd
  let e := 16 * δ
  have he : 0 < e := by unfold e; positivity
  have he' : e < b := by unfold e; linarith
  obtain ⟨huw, hrest⟩ := lt_min_iff.mp he'
  obtain ⟨he1, he2⟩ := lt_min_iff.mp hrest
  obtain ⟨V, hV, hard⟩ := hlo e he (lt_min_iff.mp huw).1
  obtain ⟨U, hU, hu'⟩ := hsmall e he (lt_min_iff.mp huw).2 V hV
  by_contra! hbad
  let D := (1 / δ) ^ (p - η)
  have hd0 : 0 < D := Real.rpow_pos_of_pos (one_div_pos.mpr hδ) _
  have hf : ∀ (n : ℕ) (z : Fin n → Shift.NormalFlag K), Shift.UnitFamily z (e / 16) →
      (n : ℝ) ≤ D := by
    intro n z hz
    rw [show e / 16 = δ by unfold e; ring] at hz
    exact (hbad n z hz).le
  let M := ⌊3 * D⌋₊
  have hM : (M : ℝ) ≤ 3 * D := Nat.floor_le (by positivity)
  obtain ⟨T, hsub, hne, hcard, hkeep⟩ := Cover.uniform_cover cost V U (M := M) hV hU
    (fun A f _ h => Nat.le_floor (Project.finite_transfer hc he hf A f h))
  have hhard := hard T ⟨hsub, hne, hkeep⟩
  have hinv : 1 < 1 / e := (one_lt_div he).mpr he1
  apply (not_lt_of_ge hhard)
  calc
    (T.card : ℝ) ≤ ((2 * M * (Nat.log 2 U.card + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = (M : ℝ) * (2 * ((Nat.log 2 U.card : ℝ) + 1)) := by push_cast; ring
    _ ≤ 3 * D * (1 / e) ^ a := mul_le_mul hM hu' (by positivity) (by positivity)
    _ = C * (1 / e) ^ (p - η) * (1 / e) ^ a := by
      have hi : 1 / δ = 16 * (1 / e) := by unfold e; field_simp
      unfold D C
      rw [hi, Real.mul_rpow (by norm_num) (one_div_pos.mpr he).le, ← mul_assoc]
    _ ≤ (1 / e) ^ (p - η + a) * (1 / e) ^ a :=
      mul_le_mul_of_nonneg_right (absorb_factor _ hC ha he he2) (by positivity)
    _ < (1 / e) ^ (p - a) := by
      rw [← Real.rpow_add (one_div_pos.mpr he)]
      exact Real.rpow_lt_rpow_of_exponent_lt hinv (by unfold a; linarith)

theorem linear_lower_from_zero (h : Lower (@KeepsZero K _) (p / 2)) :
    Lower (Keeps (@amp K _)) p := by
  intro η hη
  obtain ⟨u, hu, hh⟩ := h (η / 2) (half_pos hη)
  refine ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, ?_⟩
  intro d hd hcut
  have hs : d ^ 2 < u := by
    simpa only [Real.sq_sqrt hu.le] using pow_lt_pow_left₀ hcut hd.le (by decide : 2 ≠ 0)
  obtain ⟨V,hV,hf⟩ := hh _ (pow_pos hd 2) hs
  refine ⟨V,hV,fun T ht => ?_⟩
  have hzero := hf T (amp_zero ht)
  rw [show p / 2 - η / 2 = (p - η) / 2 by ring,
    Real.rpow_div_two_eq_sqrt _ (one_div_pos.mpr (pow_pos hd 2)).le,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq hd.le] at hzero
  exact hzero

end Projective
