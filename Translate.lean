module

public import Cutoff

/-!
# Move both finite differences onto the cutoff

The summation domain is a finite truncation of a lattice of lines. Only
translations on the two supports need to stay in the domain. No nonzero
translation has to preserve a finite set.
-/

@[expose] public section
noncomputable section
namespace Projective.HighLow

open Finset

private theorem translate_sum {G : Type} [AddCommGroup G] (S : Finset G)
    (f g : G → ℝ) (w : G)
    (hf : ∀ z ∈ S, f z ≠ 0 → z+w ∈ S) (hg : ∀ z ∈ S, g z ≠ 0 → z-w ∈ S)
    (he : ∀ z, f z = g (z+w)) : ∑ z ∈ S, f z = ∑ z ∈ S, g z := by
  classical
  have h (s : Finset G) (u : G → ℝ) :
      ∑ z ∈ s, u z = ∑ z ∈ s.filter (fun z => u z ≠ 0), u z := by
    symm
    exact sum_subset (filter_subset _ _) (fun z hz hn =>
      by_contra fun hne => hn (mem_filter.mpr ⟨hz, hne⟩))
  rw [h S f, h S g]
  refine sum_bij (fun z _ => z + w) ?_ ?_ ?_ (fun z _ => he z)
  · intro z hz
    obtain ⟨hm, hn⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hf z hm hn, (he z).symm.trans_ne hn⟩
  · intro z _ y _ hzy
    exact add_right_cancel hzy
  · intro z hz
    obtain ⟨hm, hn⟩ := mem_filter.mp hz
    refine ⟨z-w, mem_filter.mpr ⟨hg z hm hn, ?_⟩, sub_add_cancel _ _⟩
    rwa [he, sub_add_cancel]

variable {K : Type} [RCLike K]

def evalAt (a b : K) (z : K × K) := b - z.1 * a - z.2

def moveBy (a a' u v : K) : K × K :=
  (slopeShift a a' u v, interceptShift a a' u v)

def block (φ : K → ℝ) (a b a' b' u v : K) (z : K × K) :=
  φ (evalAt a b z - u) * φ (evalAt a' b' z - v)

/-- Coverage of the forward and backward translated supports only. -/
def Covers (S : Finset (K × K)) (φ : K → ℝ) (D : ℝ) (a b a' b' u v : K) : Prop :=
  (∀ z ∈ S, eta D z.1 * block φ a b a' b' u v z ≠ 0 → z + moveBy a a' u v ∈ S) ∧
  (∀ z ∈ S, eta D (z.1 - slopeShift a a' u v) * block φ a b a' b' 0 0 z ≠ 0 →
    z - moveBy a a' u v ∈ S)

variable {S : Finset (K × K)} {φ : K → ℝ} {D : ℝ} {a b a' b' u v : K}

theorem translate_block (ha : a ≠ a') (hs : Covers S φ D a b a' b' u v) :
    ∑ z ∈ S, eta D z.1 * block φ a b a' b' u v z =
      ∑ z ∈ S, eta D (z.1 - slopeShift a a' u v) * block φ a b a' b' 0 0 z := by
  refine translate_sum S _ _ _ hs.1 hs.2 ?_
  intro z
  have ht := translate_residuals ha b b' z.1 z.2 u v
  simp only [block, evalAt, moveBy, Prod.fst_add, Prod.snd_add,
    add_sub_cancel_right, sub_zero, ht.1, ht.2]

/-- A bound on a single signed kernel term. The remaining quantity on the
right counts simultaneous incidences with the unshifted cutoffs. -/
theorem kernel_pair_bound {T r : ℝ} (hD : 0 < D) (hT : 0 ≤ T) (hr : 0 < r)
    (ha : r ≤ ‖a-a'‖) (hu : ‖u‖ ≤ T*r) (hv : ‖v‖ ≤ T*r)
    (h₁ : Covers S φ D a b a' b' u v) (h₂ : Covers S φ D a b a' b' u 0)
    (h₃ : Covers S φ D a b a' b' 0 v) :
    |∑ z ∈ S, eta D z.1 *
      ((φ (evalAt a b z - u) - φ (evalAt a b z)) *
        (φ (evalAt a' b' z - v) - φ (evalAt a' b' z)))| ≤
        cutoffCoeff D T * T ^ 2 * (r / ‖a-a'‖) ^ 2 *
          ∑ z ∈ S, |block φ a b a' b' 0 0 z| := by
  have hne : a ≠ a' := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le ha))
  have he (z : K × K) : eta D z.1 *
      ((φ (evalAt a b z - u) - φ (evalAt a b z)) *
        (φ (evalAt a' b' z - v) - φ (evalAt a' b' z))) =
      eta D z.1 * block φ a b a' b' u v z - eta D z.1 * block φ a b a' b' u 0 z -
        eta D z.1 * block φ a b a' b' 0 v z + eta D z.1 * block φ a b a' b' 0 0 z := by
    simp only [block, sub_zero]
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, translate_block hne h₁,
    translate_block hne h₂, translate_block hne h₃, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_add_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z _
  rw [← sub_mul, ← sub_mul, ← add_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (eta_shift_bound hD hT hr z.1 ha hu hv) (abs_nonneg _)

end Projective.HighLow
