module

public import Nets
public import Forcing
public import Scale

/-!
# Squared-overlap isolation from estimates on positive bands

For squared-cost margin d² group the own amplitudes below d together, including
zero. Split the other amplitudes into intervals [r,2r) starting at r = d.
The estimate within each positive interval is an explicit hypothesis. This
module proves the small-amplitude estimate and the passage to the exponent.
-/

@[expose] public section

namespace Projective

/-- The per-band input. Both constants are independent of the lower endpoint r
and of the family of queries. Only families inside one positive interval occur. -/
def PositiveBandBound (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧
    ∀ d : ℝ, 0 < d → d < d₀ → ∀ r : ℝ, d ≤ r → r ≤ 1 →
    ∀ A : Finset (Site K), ∀ f : Site K → Site K,
      (∀ i ∈ A, r ≤ amp i (f i) ∧ amp i (f i) < 2 * r) →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → born i (f i) + d ^ 2 < born i (f j)) →
        (A.card : ℝ) ≤ C * (1 / d) ^ (p + ζ)

namespace Bands

open Finset

/-- Count a finite family below a dyadic cutoff. At step k+1 only the last
interval is charged to the band estimate. -/
theorem dyadic_count {Q : Type*} (A : Finset Q) (v : Q → ℝ) {d B C : ℝ}
    (hd : 0 < d)
    (hlo : ∀ S : Finset Q, S ⊆ A → (∀ i ∈ S, v i < d) → (S.card : ℝ) ≤ B)
    (hband : ∀ r : ℝ, d ≤ r → r ≤ 1 →
      ∀ S : Finset Q, S ⊆ A → (∀ i ∈ S, r ≤ v i ∧ v i < 2 * r) → (S.card : ℝ) ≤ C)
    (k : ℕ) (hk : ∀ j < k, (2 : ℝ) ^ j * d ≤ 1)
    (hcut : ∀ i ∈ A, v i < 2 ^ k * d) : (A.card : ℝ) ≤ B + k * C := by
  induction k generalizing A with
  | zero =>
    simp only [pow_zero, one_mul] at hcut
    simpa using hlo A Subset.rfl hcut
  | succ k ih =>
    let r := (2 : ℝ) ^ k * d
    let P := fun i => v i < r
    have hr : d ≤ r := le_mul_of_one_le_left hd.le (one_le_pow₀ one_le_two)
    have hl := ih (A.filter P)
      (fun S hs => hlo S (hs.trans (filter_subset _ _)))
      (fun t ht ht' S hs => hband t ht ht' S (hs.trans (filter_subset _ _)))
      (fun j hj => hk j (Nat.lt_succ_of_lt hj)) (fun _ hi => (mem_filter.mp hi).2)
    have hu := hband r hr (hk k (Nat.lt_succ_self _))
      (A.filter (fun i => ¬ P i)) (filter_subset _ _) (by
        intro i hi
        obtain ⟨hiA, hnot⟩ := mem_filter.mp hi
        refine ⟨le_of_not_gt hnot, ?_⟩
        rw [show 2 * r = 2 ^ (k + 1) * d by unfold r; rw [pow_succ']; ring]
        exact hcut i hiA)
    have h := add_le_add hl hu
    rw [← Nat.cast_add, card_filter_add_card_filter_not] at h
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact h

/-- An upper bound on the number of positive intervals, with any chosen
positive power a absorbing the logarithm. -/
theorem band_number {x a : ℝ} {k : ℕ} (ha : 0 < a) (hk : (2 : ℝ) ^ k ≤ x) :
    (k : ℝ) + 1 ≤ (1 / a / Real.log 2 + 1) * x ^ a := by
  have hx : 1 ≤ x := (one_le_pow₀ one_le_two).trans hk
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at hlog
  have h : (k : ℝ) ≤ x ^ a / a / Real.log 2 :=
    (le_div_iff₀ hl).mpr (hlog.trans (Real.log_le_rpow_div (zero_le_one.trans hx) ha))
  calc
    _ ≤ x ^ a / a / Real.log 2 + x ^ a := add_le_add h (Real.one_le_rpow hx ha.le)
    _ = _ := by ring

variable {K : Type*} [RCLike K]

/-- The small-amplitude subfamily is isolated for the amplitude cost at
tolerance d/2, whose required margin is d/4. -/
theorem small_family (A : Finset (Site K)) (f : Site K → Site K)
    {d : ℝ} (hd : 0 < d) (ha : ∀ i ∈ A, amp i (f i) < d)
    (hg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → born i (f i) + d ^ 2 < born i (f j)) :
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → amp i (f i) + d / 2 / 2 < amp i (f j) := by
  intro i hi j hj hij
  have h := small_overlap (Nets.amp_nonneg i (f i)) (ha i hi).le (hg i hi j hj hij)
    (Nets.amp_nonneg i (f j))
  linarith only [h, hd]

/-- Sum a small-family bound and a uniform positive-band bound at fixed scale.
The input exponent q is arbitrary. The power a pays for all the dyadic bands. -/
theorem sum_bands {d C q a : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hC : 0 < C) (ha : 0 < a)
    (hlow : ∀ S : Finset (Site K), ∀ f : Site K → Site K,
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → amp i (f i) + d / 2 / 2 < amp i (f j)) →
        (S.card : ℝ) ≤ (1 / (d / 2)) ^ q)
    (hband : ∀ r : ℝ, d ≤ r → r ≤ 1 → ∀ S : Finset (Site K), ∀ f : Site K → Site K,
      (∀ i ∈ S, r ≤ amp i (f i) ∧ amp i (f i) < 2 * r) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → born i (f i) + d ^ 2 < born i (f j)) →
        (S.card : ℝ) ≤ C * (1 / d) ^ q)
    (A : Finset (Site K)) (f : Site K → Site K)
    (hg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → born i (f i) + d ^ 2 < born i (f j)) :
    (A.card : ℝ) ≤ ((2 : ℝ) ^ q + (1 / a / Real.log 2 + 1) * C) * (1 / d) ^ (q + a) := by
  have hx : 1 ≤ 1 / d := (le_div_iff₀ hd).mpr (by simpa)
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  have hsub (S : Finset (Site K)) (hs : S ⊆ A) :
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → born i (f i) + d ^ 2 < born i (f j) :=
    fun i hi j hj => hg i (hs hi) j (hs hj)
  have hcount := dyadic_count A (fun i => amp i (f i))
    (B := (1 / (d / 2)) ^ q) (C := C * (1 / d) ^ q) hd
    (fun S hs hsmall => hlow S f (small_family S f hd hsmall (hsub S hs)))
    (fun r hr hr' S hs hpos => hband r hr hr' S f hpos (hsub S hs)) (k + 1)
    (fun j hj => (le_div_iff₀ hd).mp
      ((pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ hj)).trans hk))
    (fun i _ => (Nets.amp_le_one i (f i)).trans_lt ((div_lt_iff₀ hd).mp hk'))
  rw [Nat.cast_add, Nat.cast_one] at hcount
  have hz := one_div_pos.mpr hd
  have hlo : (1 / (d / 2)) ^ q ≤ (2 : ℝ) ^ q * (1 / d) ^ (q + a) := by
    rw [show 1 / (d / 2) = 2 * (1 / d) by ring, Real.mul_rpow zero_le_two hz.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (le_add_of_nonneg_right ha.le)) (by positivity)
  have hhi := mul_le_mul_of_nonneg_right (band_number ha hk)
    (show 0 ≤ C * (1 / d) ^ q by positivity)
  calc
    _ ≤ _ := hcount
    _ ≤ _ := add_le_add hlo hhi
    _ = _ := by rw [Real.rpow_add hz]; ring

/-- Translate from the amplitude scale d to squared-cost tolerance ε = 2d². -/
theorem change_scale {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (he : d ^ 2 = ε / 2) (b : ℝ) :
    (1 / d) ^ b = (2 : ℝ) ^ (b / 2) * (1 / ε) ^ (b / 2) := by
  have hsq : (1 / d) ^ 2 = 2 * (1 / ε) := by
    rw [div_pow, one_pow, he]
    ring
  calc
    (1 / d) ^ b = (1 / d) ^ ((2 : ℝ) * (b / 2)) := by rw [mul_div_cancel₀ b two_ne_zero]
    _ = _ := by
      rw [Real.rpow_mul (one_div_pos.mpr hd).le, Real.rpow_two, hsq,
        Real.mul_rpow zero_le_two (one_div_pos.mpr hε).le]

end Bands

/-- Transfer from amplitude isolation and a positive-band estimate. The
amplitude and band exponents use slack η. Another η/2 at amplitude scale
bounds the number of intervals. After halving, η/4 absorbs the constants. -/
theorem born_isolation_of_bands {K : Type*} [RCLike K] {p : ℝ}
    (hamp : IsolationBound (@amp K _) p) (hband : PositiveBandBound K p) :
    IsolationBound (@born K _) (p / 2) := by
  intro η hη
  obtain ⟨s₀, hs₀, hsmall⟩ := hamp η hη
  obtain ⟨C, d₀, hC, hd₀, hpos⟩ := hband η hη
  let a := η / 2
  let q := p + η
  let B := (2 : ℝ) ^ q + (1 / a / Real.log 2 + 1) * C
  let D := B * (2 : ℝ) ^ ((q + a) / 2)
  have ha : 0 < a := half_pos hη
  have hD : 0 < D := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold D B
    positivity
  let m := min 1 (min s₀ d₀)
  have hm : 0 < m := lt_min zero_lt_one (lt_min hs₀ hd₀)
  refine ⟨min (2 * m ^ 2) (1 / D ^ (η / 4)⁻¹), by positivity, ?_⟩
  intro ε hε hcut A f hg
  obtain ⟨hcut₁, hcut₂⟩ := lt_min_iff.mp hcut
  let d := √(ε / 2)
  have hd : 0 < d := Real.sqrt_pos.mpr (half_pos hε)
  have he : d ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
  have hdm : d < m := (Real.sqrt_lt' hm).mpr (by linarith only [hcut₁])
  obtain ⟨hd₁, hdm'⟩ := lt_min_iff.mp hdm
  obtain ⟨hds, hdd⟩ := lt_min_iff.mp hdm'
  have hcount : (A.card : ℝ) ≤ B * (1 / d) ^ (q + a) :=
    Bands.sum_bands hd hd₁.le hC ha
      (hsmall (d / 2) (half_pos hd) ((half_lt_self hd).trans hds))
      (hpos d hd hdd) A f (by rw [he]; exact hg)
  calc
    _ ≤ _ := hcount
    _ = D * (1 / ε) ^ ((q + a) / 2) := by
      rw [Bands.change_scale hd hε he, ← mul_assoc]
    _ ≤ (1 / ε) ^ ((q + a) / 2 + η / 4) :=
      absorb_factor _ hD (by positivity) hε hcut₂
    _ = (1 / ε) ^ (p / 2 + η) := by
      congr 1
      unfold q a
      ring

#print axioms Bands.dyadic_count
#print axioms Bands.small_family
#print axioms Bands.sum_bands
#print axioms born_isolation_of_bands

end Projective
