module

public import Conflict
public import Incidence
public import Thin
public import Bands

/-!
# Eliminate box multiplicity

The only geometric test for two distinct indices is that they cannot
simultaneously be near each other's exact lines with both coordinate spreads
small. A greedy thinning costs the occupancy factor and one logarithm.
-/

@[expose] public section
namespace Projective
open Shift

def SparseUpper (K : Type) [RCLike K] (p : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∀ (ι : Type) [Fintype ι] (x : ι → Flag K) (d : ι → K),
    (∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ ((5 : ℕ) : ℝ)) →
    (∀ i, ‖d i - intercept (x i)‖ ≤ ((20 : ℕ) : ℝ) * r) →
    (∀ i j, r ≤ ‖residual (x i) (d i) (x j)‖) →
    (∀ i j, i ≠ j → ¬Close r (x i) (x j)) →
    (Fintype.card ι : ℝ) ≤ C * (1 / r) ^ (p + ζ)

variable {K : Type} [RCLike K] {p : ℝ}

theorem SparseUpper.incidence (h : SparseUpper K p) : Incidence K p := by
  classical
  intro ζ hζ
  let a := ζ / 2
  have ha : 0 < a := half_pos hζ
  obtain ⟨C, hC, count⟩ := h a ha
  let D := 1 / a / Real.log 2 + 2
  have hD : 0 < D := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold D
    positivity
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro r J hr hr' hJ ι _ x d hbox hd hn hb
  have hx := (one_le_div hr).mpr hr'
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  have refl (i : ι) : Close r (x i) (x i) := by
    simp only [Close, Shift.residual, intercept, sub_self, norm_zero]
    exact ⟨zero_le_one, zero_le_one, by positivity, by positivity⟩
  obtain ⟨T, ht, hc⟩ := thin (fun i j => Close r (x i) (x j)) refl
    (fun _ _ h => h.symm) _ (close_count x hr hr' hk hk' hb)
  have hT := count r hr hr' T (fun i => x i) (fun i => d i)
    (fun i => hbox i) (fun i => hd i) (fun i j => hn i j)
    (fun i j hij => ht i i.property j j.property (fun he => hij (Subtype.ext he)))
  rw [Fintype.card_coe] at hT
  have hlog : (k : ℝ) + 2 ≤ D * (1/r) ^ a := by
    unfold D
    linarith only [Bands.band_number ha hk, Real.one_le_rpow hx ha.le]
  refine hc.trans ((mul_le_mul hT (mul_le_mul_of_nonneg_right hlog hJ.le)
    (by positivity) (by positivity)).trans ?_)
  rw [show p + ζ = p + a + a by unfold a; ring, Real.rpow_add (one_div_pos.mpr hr) (p+a) a]
  exact le_of_eq (by ring)

end Projective
