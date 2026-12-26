module

public import Shift

/-!
# A finite high-low inequality

F is a signed response to a change of scale, summed over the source points.
The comparison measure ν is supported where the slope cutoff η is at least one.
A bound on the signed row sums of the Gram matrix controls the change of scale.
The line weights may include the mesh volume.
-/

@[expose] public section
noncomputable section
namespace Projective.HighLow

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

def response (ν : Ω → ℝ) (F : ι → Ω → ℝ) : ℝ :=
  ∑ w, ν w * (∑ i, F i w)

def kernel (η : Ω → ℝ) (F : ι → Ω → ℝ) (i j : ι) : ℝ :=
  ∑ w, η w * F i w * F j w

theorem gram_sum (η : Ω → ℝ) (F : ι → Ω → ℝ) :
    ∑ w, η w * (∑ i, F i w)^2 = ∑ i, ∑ j, kernel η F i j := by
  unfold kernel
  simp_rw [sq, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm]
  simp_rw [mul_right_comm (η _) (F _ _) (F i _)]

theorem energy (ν η : Ω → ℝ) (F : ι → Ω → ℝ) (M R : ℝ)
    (hη : ∀ w, 0 ≤ η w) (hs : ∀ w, ν w ≠ 0 → 1 ≤ η w)
    (hn : ∑ w, (ν w)^2 ≤ M)
    (hk : ∀ i, ∑ j, kernel η F i j ≤ R) :
    |response ν F| ≤ Real.sqrt (M * ((Fintype.card ι : ℝ) * R)) := by
  classical
  let f (w : Ω) := if ν w = 0 then 0 else ∑ i, F i w
  have he : response ν F = ∑ w, ν w * f w := by
    refine Finset.sum_congr rfl ?_
    intro w _
    by_cases hw : ν w = 0 <;> simp [f, hw]
  have hb : ∑ w, (f w)^2 ≤ (Fintype.card ι : ℝ) * R := by
    calc
      _ ≤ ∑ w, η w * (∑ i, F i w)^2 := by
        apply Finset.sum_le_sum
        intro w _
        by_cases hw : ν w = 0
        · rw [show f w = 0 by simp [f, hw], sq, zero_mul]
          exact mul_nonneg (hη w) (sq_nonneg _)
        · rw [show f w = ∑ i, F i w by simp [f, hw]]
          exact le_mul_of_one_le_left (sq_nonneg _) (hs w hw)
      _ = _ := gram_sum η F
      _ ≤ ∑ _i : ι, R := Finset.sum_le_sum (fun i _ => hk i)
      _ = _ := by simp
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, he]
  have hv := Finset.sum_nonneg (s := Finset.univ) (fun w _ => sq_nonneg (ν w))
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ ν f).trans (mul_le_mul hn hb
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (hv.trans hn))

end Projective.HighLow

namespace Projective.HighLow

/-- The finite scale comparison. Ω may contain every translated line needed
at the finitely many radii, extending unused weights by zero at each step. -/
theorem changes {ι Ω : Type} [Fintype ι] [Fintype Ω] (m : ℕ)
    (B : ℕ → ℝ) (ν η : ℕ → Ω → ℝ) (F : ℕ → ι → Ω → ℝ) (S R : ℕ → ℝ)
    (hB : B m = 0)
    (hd : ∀ k < m, B k - B (k+1) = response (ν k) (F k))
    (hη : ∀ k < m, ∀ w, 0 ≤ η k w)
    (hs : ∀ k < m, ∀ w, ν k w ≠ 0 → 1 ≤ η k w)
    (hn : ∀ k < m, ∑ w, (ν k w)^2 ≤ S k)
    (hk : ∀ k < m, ∀ i, ∑ j, kernel (η k) (F k) i j ≤ R k) :
    B 0 ≤ ∑ k ∈ Finset.range m, Real.sqrt (S k * ((Fintype.card ι : ℝ) * R k)) := by
  calc
    _ = ∑ k ∈ Finset.range m, (B k - B (k+1)) := by
      rw [Finset.sum_range_sub', hB, sub_zero]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hu
      have ht := Finset.mem_range.mp hu
      rw [hd k ht]
      exact (le_abs_self _).trans (energy _ _ _ _ _ (hη k ht) (hs k ht) (hn k ht) (hk k ht))

end Projective.HighLow
