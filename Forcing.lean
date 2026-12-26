module

public import Model
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Projective

variable {K : Type*} [RCLike K] {V T : Finset (Site K)} {ε : ℝ}

theorem born_zero (h : Keeps born V T ε) : KeepsZero V T ε := by
  refine ⟨h.1, h.2.1, ?_⟩
  rintro x ⟨s, hs, hz⟩
  obtain ⟨t, ht, hcost⟩ := h.2.2 x s hs
  exact ⟨t, ht, by simpa [born, hz] using hcost⟩

theorem amp_zero (h : Keeps amp V T ε) : KeepsZero V T (ε ^ 2) := by
  refine ⟨h.1, h.2.1, ?_⟩
  rintro x ⟨s, hs, hz⟩
  obtain ⟨t, ht, hcost⟩ := h.2.2 x s hs
  rw [hz, zero_add] at hcost
  exact ⟨t, ht, pow_le_pow_left₀ (norm_nonneg _) hcost 2⟩

theorem far_zero (h : Keeps far V T ε) (hε : 0 ≤ ε) (hsmall : ε < Real.pi / 2) :
    KeepsZero V T (ε ^ 2) := by
  refine ⟨h.1, h.2.1, ?_⟩
  rintro x ⟨s, hs, hz⟩
  obtain ⟨t, ht, hcost⟩ := h.2.2 x s hs
  simp only [far, hz, Real.arcsin_zero, Real.arccos_eq_pi_div_two_sub_arcsin] at hcost
  refine ⟨t, ht, pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  change amp x t ≤ ε
  by_contra! hg
  have hi := (Real.lt_arcsin_iff_sin_lt'
    (x := ε) (y := amp x t) ⟨by linarith [Real.pi_pos], hsmall⟩).mpr
      ((Real.sin_le hε).trans_lt hg)
  linarith

/-- Every witness protects its own original setting, including for the
zero-only problem. No count of phase duplicates is needed. -/
theorem forced {ι : Type*} [Fintype ι] (x s : ι → Site K)
    (hz : ∀ i, amp (x i) (s i) = 0)
    (hg : ∀ i j, i ≠ j → ε < amp (x i) (s j)) (hε : 0 < ε) :
    ∃ W : Finset (Site K), W.card = Fintype.card ι ∧
      ∀ U, KeepsZero W U (ε ^ 2) → U = W := by
  classical
  have hinj : Function.Injective s := by
    intro i j heq
    by_contra h
    have hpos := hg i j h
    rw [← heq, hz] at hpos
    exact (not_lt_of_ge hε.le) hpos
  refine ⟨Finset.univ.image s, (Finset.card_image_of_injective _ hinj).trans
    Finset.card_univ, ?_⟩
  intro U h
  apply Finset.Subset.antisymm h.1
  intro t ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨v, hv, hcost⟩ := h.2.2 (x i) ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hz i⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (h.1 hv)
  by_cases heq : i = j
  · exact heq.symm ▸ hv
  · exact False.elim ((not_lt_of_ge hcost) (pow_lt_pow_left₀ (hg i j heq) hε.le (by decide)))

/-- Small own overlap gives a genuine gap in amplitude. -/
theorem small_overlap {a b d : ℝ} (ha : 0 ≤ a) (had : a ≤ d)
    (h : a ^ 2 + d ^ 2 < b ^ 2) (hb : 0 ≤ b) : a + d / 3 < b := by
  by_contra! hf
  nlinarith [mul_nonneg (sub_nonneg.mpr had) (ha.trans had),
    pow_le_pow_left₀ hb hf 2]

/-- The factor r^3 from the complex local packing estimate cancels the
r^(-3) in the incidence estimate at every positive-overlap scale. -/
theorem complex_cancellation {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    (r / d) ^ 3 / r ^ 3 = 1 / d ^ 3 := by
  rw [div_pow]
  field_simp

/-- Squaring removes both radicals in the real estimate. -/
theorem real_cancellation {r d : ℝ} (hd : 0 < d) (hr : d ≤ r) :
    (r / d) ^ 2 / r ^ 3 ≤ 1 / d ^ 3 := by
  have h := hd.trans_le hr
  field_simp
  exact hr

end Projective
