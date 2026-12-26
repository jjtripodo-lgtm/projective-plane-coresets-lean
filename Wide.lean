module

public import CellsBranch
public import Incidence
public import Gap

/-!
# Arbitrary fixed coordinate, shift and residual constants

Rescale the two horizontal coordinates by U and the vertical coordinate
by U². Keep the incidence scale r unchanged. A product box in the new
coordinates pulls back to an enlarged sheared box. Half-width cells
cover that box while retaining the original occupancy hypothesis.
-/

@[expose] public section
noncomputable section
namespace Projective
open Shift

/-- Two-radius incidence estimate over a bounded region with arbitrary
fixed positive coordinate, lower residual and upper shift constants. -/
def WideIncidence (K : Type) [RCLike K] (p : ℝ) : Prop :=
  ∀ A c₀ C₀ : ℝ, 0 < A → 0 < c₀ → 0 < C₀ →
    ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧
    ∀ r J : ℝ, 0 < r → r ≤ 1 → 0 < J →
    ∀ (ι : Type) [Fintype ι] (x : ι → Flag K) (d : ι → K),
    (∀ i, ‖(x i).a‖ ≤ A ∧ ‖(x i).b‖ ≤ A ∧ ‖(x i).c‖ ≤ A) →
    (∀ i, ‖d i - intercept (x i)‖ ≤ C₀ * r) →
    (∀ i j, c₀ * r ≤ ‖Shift.residual (x i) (d i) (x j)‖) →
    (∀ (o : Flag K) (u w : ℝ), 0 < u → 0 < w → u ≤ 1 → w ≤ 1 → u * w = r →
      ((occupants x o u w r).card : ℝ) ≤ J) →
    (Fintype.card ι : ℝ) ≤ C * J * (1 / r) ^ (p + ζ)

namespace Wide
open Cells Finset

variable {K ι : Type} [RCLike K] {U u w r J : ℝ}

def shrink (U : ℝ) (x : Flag K) : Flag K :=
  ⟨x.a / (U : K), x.b / ((U*U : ℝ) : K), x.c / (U : K)⟩

def expand (U : ℝ) (x : Flag K) : Flag K :=
  ⟨x.a * (U : K), x.b * ((U*U : ℝ) : K), x.c * (U : K)⟩

theorem shrink_expand (hU : 0 < U) (x : Flag K) : shrink U (expand U x) = x := by
  have h₁ : (U : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hU.ne'
  have h₂ : ((U*U : ℝ) : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr (mul_pos hU hU).ne'
  simp only [shrink, expand, mul_div_cancel_right₀ _ h₁, mul_div_cancel_right₀ _ h₂]

theorem exact (U : ℝ) (x : Flag K) :
    intercept (shrink U x) = intercept x / ((U*U : ℝ) : K) := by
  simp only [intercept, shrink, RCLike.ofReal_mul, div_mul_div_comm, sub_div]

theorem residual (U : ℝ) (x y : Flag K) (d : K) :
    Shift.residual (shrink U x) (d / ((U*U : ℝ) : K)) (shrink U y) =
      Shift.residual x d y / ((U*U : ℝ) : K) := by
  simp only [Shift.residual, shrink, RCLike.ofReal_mul, div_mul_div_comm, sub_div]

theorem pull_box (hU : 0 < U) {o x : Flag K} (hx : InBox o u w r (shrink U x)) :
    InBox (expand U o) (u*U) (w*U) (r*(U*U)) x := by
  rw [← shrink_expand hU o] at hx
  obtain ⟨ha, hc, hv⟩ := hx
  simp only [shrink, ← sub_div, norm_div, RCLike.norm_of_nonneg hU.le,
    div_le_iff₀ hU] at ha hc
  rw [exact, residual, norm_div, RCLike.norm_of_nonneg (mul_pos hU hU).le,
    div_le_iff₀ (mul_pos hU hU)] at hv
  exact ⟨ha,hc,hv⟩

def cost (K : Type) [RCLike K] (U : ℝ) : ℝ :=
  ((4*U + 3) * (4*U + 3) * (4*(U*U + (U+1)*U) + 3)) ^ dim K

theorem cost_pos (K : Type) [RCLike K] (hU : 0 < U) : 0 < cost K U := by
  unfold cost
  positivity

/-- For each occupied half-width label its entire fiber fits one original
product box, even when u or w is at the upper cutoff. -/
theorem enlarged [Fintype ι] (x : ι → Flag K) (S : Finset ι) (o : Flag K)
    (hU : 0 < U) (hu : 0 < u) (hw : 0 < w) (he : u*w = r) (hJ : 0 < J)
    (hb : ∀ b, ((occupants x b u w r).card : ℝ) ≤ J)
    (hx : ∀ i ∈ S, InBox o (u*U) (w*U) (r*(U*U)) (x i)) :
    (S.card : ℝ) ≤ cost K U * J := by
  classical
  have hr := (mul_pos hu hw).trans_eq he
  let p : Widths := ⟨u/2,w/2,r/2,half_pos hu,half_pos hw,by linarith only [he,hr]⟩
  let T (l : Label) := occupants x (center p l) u w r
  have hsub : S ⊆ (occupied S x p).biUnion T := by
    intro i hi
    have hi' := cell_box p (x i)
    rw [show 2*p.u = u by dsimp [p]; ring, show 2*p.w = w by dsimp [p]; ring,
      show 2*p.v = r by dsimp [p]; ring] at hi'
    exact mem_biUnion.mpr ⟨label p (x i), mem_image_of_mem _ hi,
      mem_filter.mpr ⟨mem_univ _, hi'⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ J (fun l _ => hb (center p l))).trans ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hJ.le
  refine (box_count S x p (by positivity) (by positivity) (by positivity) hx).trans ?_
  have hu' : u*U/p.u = 2*U := (div_eq_iff p.hu.ne').mpr (by dsimp [p]; ring)
  have hw' : w*U/p.w = 2*U := (div_eq_iff p.hw.ne').mpr (by dsimp [p]; ring)
  have hv' : (r*(U*U) + (w*U + 2*p.w)*(u*U)) / p.v = 2*(U*U + (U+1)*U) := by
    apply (div_eq_iff p.hv.ne').mpr
    dsimp [p]
    rw [← he]
    ring
  rw [hu', hw', hv', cost]
  exact le_of_eq (by ring)

end Wide

/-- Reduce arbitrary fixed constants to the bounded estimate with a fixed gap
allowance. The occupancy loss depends only on the field and rescaling factor. -/
theorem widen {K : Type} [RCLike K] {p : ℝ}
    (h : ∀ H : ℝ, 1 ≤ H → IncidenceAt K p H) : WideIncidence K p := by
  classical
  intro A c₀ C₀ hA hc hC ζ hζ
  let U := 1 + A + C₀
  have hU₁ : 1 ≤ U := by unfold U; linarith
  have hU := zero_lt_one.trans_le hU₁
  have hU₂ := mul_pos hU hU
  have hU' : U ≤ U*U := le_mul_of_one_le_right hU.le hU₁
  have ha : A ≤ U := by unfold U; linarith
  have hs : C₀ ≤ U*U := le_trans (by unfold U; linarith) hU'
  let H := 1 + U*U/c₀
  have hH₁ : 1 ≤ H := le_add_of_nonneg_right (div_pos hU₂ hc).le
  have hH := zero_lt_one.trans_le hH₁
  have hscale : U*U ≤ H*c₀ := (div_le_iff₀ hc).mp (le_add_of_nonneg_left zero_le_one)
  obtain ⟨B,hB,bound⟩ := h H hH₁ ζ hζ
  have hcost := Wide.cost_pos K hU
  refine ⟨B * Wide.cost K U, mul_pos hB hcost, ?_⟩
  intro r J hr hr' hJ ι _ x d hb hshift hgap hbox
  let y (i : ι) := Wide.shrink U (x i)
  let e (i : ι) := d i / ((U*U : ℝ) : K)
  rw [mul_assoc B (Wide.cost K U) J]
  refine bound r (Wide.cost K U * J) hr hr' (mul_pos hcost hJ) ι y e ?_ ?_ ?_ ?_
  · intro i
    simp only [y, Wide.shrink, norm_div, RCLike.norm_of_nonneg hU.le,
      RCLike.norm_of_nonneg hU₂.le, div_le_iff₀ hU, div_le_iff₀ hU₂, one_mul]
    exact ⟨(hb i).1.trans ha, (hb i).2.1.trans (ha.trans hU'),
      (hb i).2.2.trans (ha.trans (by linarith only [hU]))⟩
  · intro i
    unfold e y
    rw [Wide.exact, ← sub_div, norm_div, RCLike.norm_of_nonneg hU₂.le, div_le_iff₀ hU₂]
    exact (hshift i).trans (by
      linarith only [mul_le_mul_of_nonneg_right hs hr.le, mul_pos hr hU₂])
  · intro i j
    unfold e y
    rw [Wide.residual, norm_div, RCLike.norm_of_nonneg hU₂.le]
    refine le_trans ?_ (div_le_div_of_nonneg_right (hgap i j) hU₂.le)
    rw [div_le_div_iff₀ hH hU₂]
    linarith only [mul_le_mul_of_nonneg_left hscale hr.le]
  · intro o u w hu hw hu' hw' he
    refine Wide.enlarged x _ (Wide.expand U o) hU hu hw he hJ
      (fun b => hbox b u w hu hw hu' hw' he) ?_
    intro i hi
    exact Wide.pull_box hU (Finset.mem_filter.mp hi).2

end Projective
