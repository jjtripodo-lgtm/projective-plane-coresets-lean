module
public import AllCells
public import LogCells

/-!
# Uniformity on the whole scale domain from sparse counterexamples
-/
@[expose] public section
noncomputable section
namespace Projective.Cells
open Shift
variable {K X : Type} [RCLike K] [Fintype X]

structure Uniform (x : X → Flag K) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (a D : ℝ) : Prop where
  balanced : ∀ p : Index, UnitIndex p → Balanced x (p.grid r hr hr1.le) D
  count : ∀ p : Index, p.z = p.x+p.y → p.z ≤ 1 →
    1 ≤ D * (p.toWidths r hr hr1.le).v ^ a *
      (Fintype.card (Bins x (p.grid r hr hr1.le)) : ℝ)

end Projective.Cells

namespace Projective.Cells

variable {K : Type} [RCLike K] {q a H : ℝ}

theorem uniform_examples (h : BadScales K a H) (hq : 0 ≤ q) (hrough : SparseUpperAt K q H)
    {η r₀ : ℝ} (hη : 0 < η) (h₀ : 0 < r₀) :
    ∃ (r : ℝ) (hr : 0 < r) (hr1 : r < 1), r < r₀ ∧
      ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (x : X → Shift.Flag K) (d : X → K),
        Zoom.Family x d r H ∧ Uniform x r hr hr1 a ((1/r)^η) := by
  let ε := (η/3) / (dim K : ℝ)
  have hd := dim_pos K
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨Q, _, menu, hnet⟩ := finite_net he
  obtain ⟨s₀, hs₀, hb⟩ := Branching.bins_small hrough hq (show 0 < η/3 by positivity)
    (Fintype.card Q)
  let C := 2 + overlap K ^ 2 * 2
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨r, hr', X, _, _, x, d, hf, hreg⟩ :=
    h (min r₀ (min 1 (min s₀ (1 / (C ^ (η/3)⁻¹))))) (by positivity)
  simp only [lt_min_iff] at hr'
  obtain ⟨hcut, hr1, hs, hsmall⟩ := hr'
  have hr := hf.pos
  let L := (1/r)^(η/3)
  have hL : 0 < L := by unfold L; positivity
  have htop : C * (L * L) ≤ (1/r)^η := by
    unfold L
    rw [← Real.rpow_add (by positivity)]
    apply (absorb_factor _ hC (show 0 < η/3 by positivity) hr hsmall).trans
    exact le_of_eq (by ring_nf)
  let widths := fun i => (menu i).toWidths r hr hr1.le
  obtain ⟨S, hS, _, hprofile⟩ := common_profile hreg widths (hb r hs X x d hf)
  have hne : Nonempty S := hS.to_subtype
  refine ⟨r,hr,hr1,hcut,S,inferInstance,hne,fun i => x i,fun i => d i,
    ⟨hr,hr1.le,fun i => hf.box i,fun i => hf.shift i,fun i j => hf.miss i j,
      fun i j hij => hf.sparse i j (fun e => hij (Subtype.ext e))⟩,?_,?_⟩
  · intro u hu
    obtain ⟨i, hle, hstep⟩ := hnet u hu
    have hm := (hprofile.balanced i).coarsen (by positivity) (Index.refines hr hr1.le hle)
    apply hm.weaken
    have hcost := ratio_cost (K := K) hr hr1.le hstep
    rw [show ε * (dim K : ℝ) = η/3 from div_mul_cancel₀ _ hd.ne'] at hcost
    apply (mul_le_mul_of_nonneg_left hcost (by positivity)).trans
    apply le_trans _ htop
    change overlap K ^ 2 * (2*L) * L ≤ _
    unfold C
    nlinarith only [sq_nonneg L]
  · intro u hu huz
    obtain ⟨h₁,h₂,h₃⟩ := Index.bounds hr hr1.le u huz
    have hcount := hprofile.count _ h₁ h₂ (Index.product hr hr1.le u hu) h₃
    have hL1 : 1 ≤ L :=
      Real.one_le_rpow ((one_le_div hr).mpr hr1.le) (by positivity)
    have hlt : 2*L ≤ (1/r)^η := by
      apply le_trans _ htop
      calc
        2*L ≤ 2*(L*L) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hL.le hL1) zero_le_two
        _ ≤ C*(L*L) := mul_le_mul_of_nonneg_right (by unfold C; simp; positivity) (by positivity)
    apply hcount.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt
      (Real.rpow_nonneg (u.toWidths r hr hr1.le).hv.le _)) (by positivity)

end Projective.Cells
