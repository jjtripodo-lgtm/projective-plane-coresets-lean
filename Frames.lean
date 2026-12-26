module

public import ChartCost

/-!
# A common chart for private queries

Swapping the first two coordinates fixes the chart denominator. This lets us
choose the larger affine coefficient in the same position across the family.
-/

@[expose] public section
noncomputable section

namespace Projective

private theorem choose_frame {K : Type} [RCLike K] (x s : Site K) :
    ∃ e : Project.Frame, Project.InChart e s ∧
      (amp x s ≤ 1 / 20 → 1 / 5 ≤ ‖Chart.B e x‖) := by
  obtain ⟨k, hs⟩ := Project.choose_chart s
  let e : Project.Frame := Equiv.swap 2 k
  by_cases hm : amp x s ≤ 1 / 20
  · rcases Chart.lower_AB hs hm with ha | hb
    · refine ⟨e * Equiv.swap 0 1, fun i => ?_, fun _ => ?_⟩
      · rw [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
        exact hs i
      · rw [Chart.B, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        exact ha
    · exact ⟨e, hs, fun _ => hb⟩
  · exact ⟨e, hs, fun h => (hm h).elim⟩

/-- A largest fiber of the six possible coordinate permutations. -/
theorem common_frame {K : Type} [RCLike K] (S : Finset (Site K)) (f : Site K → Site K) :
    ∃ (T : Finset (Site K)) (e : Project.Frame), T ⊆ S ∧ S.card ≤ 6 * T.card ∧
      ∀ i ∈ T, Project.InChart e (f i) ∧ (amp i (f i) ≤ 1 / 20 → 1 / 5 ≤ ‖Chart.B e i‖) := by
  classical
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice (fun i => choose_frame i (f i))
  let T (e : Project.Frame) := S.filter fun i => c i = e
  obtain ⟨e, _, he⟩ :=
    Finset.exists_max_image Finset.univ (fun g => (T g).card) Finset.univ_nonempty
  refine ⟨T e, e, Finset.filter_subset _ _, ?_, ?_⟩
  · have hsum : ∑ g, (T g).card = S.card := by
      simpa only [Finset.mem_univ, Finset.filter_true] using
        Finset.sum_card_fiberwise_eq_card_filter S Finset.univ c
    rw [← hsum]
    refine (Finset.sum_le_card_nsmul _ _ _ he).trans ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    exact le_rfl
  · intro i hi
    rw [← (Finset.mem_filter.mp hi).2]
    exact hc i

end Projective
