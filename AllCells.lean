module
public import ScaleCells
public import Balanced

/-!
# From a finite menu to uniform mass bounds at every real scale

Move a scale to a finer grid with total displacement at most ε.
The cost is bounded using one overlap estimate in each direction.
We can therefore use the actual cell counts at arbitrary indices,
without extending a mesh function or rounding the selected base.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells
open Shift

def UnitIndex (p : Index) := p.x ≤ 1 ∧ p.y ≤ 1 ∧ p.z ≤ 1

theorem finite_net {ε : ℝ} (he : 0 < ε) :
    ∃ (Q : Type) (_ : Fintype Q) (menu : Q → Index),
      ∀ p : Index, UnitIndex p → ∃ q, p ≤ menu q ∧ p.step (menu q) ≤ ε := by
  let t := ε/3
  have ht : 0 < t := by unfold t; positivity
  let N := ⌊1/t⌋₊ + 1
  let g (x : Fin N) := ((x.val : ℝ)+1)*t
  have hg (x : Fin N) : 0 ≤ g x := by unfold g; positivity
  let Q := Fin N × Fin N × Fin N
  let menu (q : Q) : Index :=
    ⟨g q.1, g q.2.1, min (g q.2.2) (g q.1+g q.2.1), hg _, hg _,
      le_min (hg _) (add_nonneg (hg _) (hg _)), min_le_right _ _⟩
  have h (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
      ∃ j, x ≤ g j ∧ g j ≤ x+t := by
    refine ⟨⟨⌊x/t⌋₊, Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right hx' ht.le))⟩, ?_, ?_⟩
    · exact (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (x/t)) |>.le
    · change ((⌊x/t⌋₊ : ℝ) + 1)*t ≤ x + t
      rw [add_mul, one_mul]
      exact add_le_add_left ((le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hx ht.le))) _
  refine ⟨Q, inferInstance, menu, ?_⟩
  intro p hp
  obtain ⟨i,hx,hx'⟩ := h p.x p.hx hp.1
  obtain ⟨j,hy,hy'⟩ := h p.y p.hy hp.2.1
  obtain ⟨k,hz,hz'⟩ := h p.z p.hz hp.2.2
  refine ⟨(i,j,k), ⟨hx,hy,le_min hz (p.admissible.trans (add_le_add hx hy))⟩, ?_⟩
  simp only [Index.step, menu]
  linarith only [hx',hy',hz',min_le_left (g k) (g i+g j),show 3*t = ε by unfold t; ring]

variable {K X : Type} [RCLike K] [Fintype X] [Nonempty X] {x : X → Flag K}
  {r D ε : ℝ}

theorem Balanced.coarsen {p t : Widths} (h : Balanced x t D) (hD : 0 ≤ D)
    (ht : Refines t p) :
    Balanced x p (overlap K ^ 2 * D * ratio p t ^ dim K) := by
  have ho := overlap_pos K
  have hv := ratio_pos p t
  have hn (u : Widths) : 0 < (Fintype.card (Bins x u) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (Nonempty.map (lab x u) inferInstance))
  intro b
  apply (Branching.mass_cover (lab x p) (lab x t) h b).trans
  apply (mul_le_mul_of_nonneg_right (touching_finer x ht b) (by positivity :
      0 ≤ D / (Fintype.card (Bins x t) : ℝ))).trans
  rw [← mul_div_assoc, div_le_div_iff₀ (hn t) (hn p)]
  apply (mul_le_mul_of_nonneg_left (increments x ht).1
    (show 0 ≤ overlap K * ratio p t ^ dim K * D by positivity)).trans
  apply le_of_eq
  ring

omit [Nonempty X] in
theorem Balanced.weaken {p : Widths} {E : ℝ} (h : Balanced x p D) (he : D ≤ E) :
    Balanced x p E :=
  fun b => (h b).trans (div_le_div_of_nonneg_right he (by positivity))

theorem ratio_cost (hr : 0 < r) (hr' : r ≤ 1) {p q : Index} (he : p.step q ≤ ε) :
    ratio (p.grid r hr hr') (q.grid r hr hr') ^ dim K ≤ (1/r)^(ε*dim K) := by
  have hp := ratio_pos (p.grid r hr hr') (q.grid r hr hr')
  have hj : 0 ≤ Real.log (1/r) := Real.log_nonneg ((one_le_div hr).mpr hr')
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow, Index.log_ratio, Real.log_rpow (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hj)
    (Nat.cast_nonneg (dim K))).trans (by apply le_of_eq; ring)
end Projective.Cells
