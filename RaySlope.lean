module

public import Shift

/-!
# Selecting a scale by minimizing a tilted slope

The linear penalty keeps the minimizer away from the last D samples.
Rounding a forward test to the first sample above it then costs only a
single step of the geometric progression.
-/

@[expose] public section
noncomputable section
namespace Projective.Ray
open Finset
open scoped Classical

theorem tilted_slope {δ β η : ℝ} {K D : ℕ}
    (hd : 0 < δ) (hd' : δ ≤ 1) (hb : 0 < β) (hb' : β * D ≤ δ)
    (hK : 4 ≤ β * K) (u : ℕ → ℝ)
    (hu : ∀ i, 0 < u i) (hs : ∀ i, u (i+1) = (1 + δ) * u i)
    (F : ℝ → ℝ) (he : η ≤ δ * u 0)
    (hf : ∀ i ≤ K, 0 ≤ F (u i) ∧ F (u i) ≤ 3 * u i)
    (hl : ∀ i ≤ K, ∀ v, u 0 ≤ v → v ≤ u i →
      F (u i) ≤ F v + 2 * (u i - v) + η) :
    ∃ k ≤ K, ∀ v, u k ≤ v → v ≤ (1 + δ)^D * u k →
      F (u k) / u k * v - 4 * δ * v ≤ F v := by
  let σ (i : ℕ) := F (u i) / u i
  have hσ (i : ℕ) (hi : i ≤ K) : 0 ≤ σ i ∧ σ i ≤ 3 :=
    ⟨div_nonneg (hf i hi).1 (hu i).le, (div_le_iff₀ (hu i)).mpr (hf i hi).2⟩
  obtain ⟨k, hk, hmin⟩ := exists_min_image (range (K+1)) (fun i => σ i + β * i)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hdK : k + D ≤ K := by
    have h := hmin 0 (mem_range.mpr (Nat.succ_pos _))
    rw [Nat.cast_zero, mul_zero] at h
    apply (Nat.cast_le (α := ℝ)).mp
    apply (mul_le_mul_iff_of_pos_left hb).mp
    rw [Nat.cast_add]
    linarith only [h, (hσ k hk').1, (hσ 0 (Nat.zero_le _)).2, hb', hK, hd']
  have hmono : Monotone u := monotone_nat_of_le_succ fun i => by
    rw [hs]
    linarith only [mul_pos hd (hu i)]
  refine ⟨k, hk', fun v hv hv' => ?_⟩
  have h₀ := (hmono (Nat.zero_le k)).trans hv
  have hpow (n : ℕ) : u (k+n) = (1 + δ)^n * u k := by
    induction n with
    | zero => simp
    | succ n ih => rw [← Nat.add_assoc, hs, ih, pow_succ', mul_assoc]
  have hex : ∃ i, v ≤ u i := ⟨k+D, hv'.trans_eq (hpow D).symm⟩
  let i := Nat.find hex
  have hiD : i ≤ k+D := Nat.find_min' hex (hv'.trans_eq (hpow D).symm)
  have hiK := hiD.trans hdK
  have hvi : v ≤ u i := Nat.find_spec hex
  have hi : u i ≤ (1 + δ) * v := by
    by_cases h : i = 0
    · rw [h]
      linarith only [h₀, mul_pos hd ((hu 0).trans_le h₀)]
    · have hi' : i - 1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos
      have hv'' := lt_of_not_ge (Nat.find_min hex hi')
      calc
        u i = (1+δ) * u (i-1) := by rw [← hs, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hv''.le (by positivity)
  have hs' : σ k ≤ σ i + δ := by
    have hm := hmin i (mem_range.mpr (Nat.lt_succ_iff.mpr hiK))
    have hc := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hiD : (i : ℝ) ≤ ↑(k + D)) hb.le
    rw [Nat.cast_add] at hc
    linarith only [hm, hc, hb']
  have hvF : σ i * v ≤ F (u i) := by
    have h := mul_le_mul_of_nonneg_left hvi (hσ i hiK).1
    exact h.trans_eq (div_mul_cancel₀ _ (hu i).ne')
  change σ k * v - 4 * δ * v ≤ _
  linarith only [mul_le_mul_of_nonneg_right hs' ((hu 0).le.trans h₀), hvF,
    hl i hiK v h₀ hvi, hi, he, mul_le_mul_of_nonneg_left h₀ hd.le]

end Projective.Ray
