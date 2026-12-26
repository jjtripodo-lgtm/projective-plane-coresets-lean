module

public import Energy

/-!
# Summing the two-point kernel by distance

On a shell with radius A times the base radius, a volume bound costs A^(2h).
A mixed second difference of the cutoff saves A^2 in addition to the A^h
from the two incidence constraints. When h is two we keep the shell count.
-/

@[expose] public section
namespace Projective.HighLow

theorem shells {ι : Type} [Fintype ι] (f : ι → ℝ) (s h : ℕ) (hh : h ≤ 2)
    (shell : ℕ → Finset ι) (A : ℕ → ℝ) (C D : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : ∀ k < s, 1 ≤ A k)
    (hc : ∀ j : ι, ∃ k < s, j ∈ shell k)
    (hn : ∀ k < s, ((shell k).card : ℝ) ≤ C * A k ^ (2*h))
    (hf : ∀ k < s, ∀ j ∈ shell k, |f j| ≤ D / A k ^ (h+2)) :
    ∑ j, f j ≤ (s : ℝ) * (C * D) := by
  classical
  calc
    _ ≤ ∑ j, |f j| := Finset.sum_le_sum (fun j _ => le_abs_self _)
    _ ≤ ∑ j, ∑ k ∈ Finset.range s, if j ∈ shell k then |f j| else 0 := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨k, hk, hj⟩ := hc j
      have hb := Finset.single_le_sum (s := Finset.range s)
        (f := fun l => if j ∈ shell l then |f j| else (0:ℝ))
        (fun l _ => by split <;> simp) (Finset.mem_range.mpr hk)
      simpa [hj] using hb
    _ = ∑ k ∈ Finset.range s, ∑ j ∈ shell k, |f j| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ _k ∈ Finset.range s, C * D := by
      apply Finset.sum_le_sum
      intro k hk
      have ht := Finset.mem_range.mp hk
      have ha := hA k ht
      have hp := zero_lt_one.trans_le ha
      calc
        _ ≤ ((shell k).card : ℝ) * (D / A k ^ (h+2)) := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ (hf k ht)
        _ ≤ C * A k ^ (h+2) * (D / A k ^ (h+2)) :=
          mul_le_mul_of_nonneg_right ((hn k ht).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) hC)) (by positivity)
        _ = C * D := by field_simp
    _ = _ := by simp

end Projective.HighLow
