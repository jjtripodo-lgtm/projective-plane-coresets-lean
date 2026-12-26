module

public import Profiles
public import Cells

/-!
# What failure of a sharp upper bound would force

At every sufficiently small threshold a counterexample can be chosen regular,
pairwise sparse and nonempty. For every fixed finite menu of widths, retain
a common subfamily with uniformly controlled cell masses. Shrinking the three
grid steps by two makes product cells fit the regularity bound directly.
-/

@[expose] public section
noncomputable section
namespace Projective

open Shift Finset
open scoped Classical

variable {K : Type} [RCLike K] {p q H : ℝ}

/-- A failure can be witnessed on regular sparse configurations at arbitrarily
small scales. No occupancy parameter or test on an infinite list remains. -/
def BadScales (K : Type) [RCLike K] (a H : ℝ) : Prop :=
  ∀ s₀ : ℝ, 0 < s₀ → ∃ s : ℝ, s < s₀ ∧
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (x : J → Flag K) (d : J → K),
      Zoom.Family x d s H ∧ Regular x s a

theorem bad_of_failure (h : ¬IncidenceAt K p H) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hrough : SparseUpperAt K q H) : ∃ a : ℝ, p < a ∧ BadScales K a H := by
  have hbad : ¬SparseUpperAt K p H := fun hs => h hs.incidence
  unfold SparseUpperAt at hbad
  push Not at hbad
  obtain ⟨ζ, hζ, bad⟩ := hbad
  refine ⟨p+ζ, lt_add_of_pos_right _ hζ, ?_⟩
  intro s₀ hs₀
  obtain ⟨C, hC, rough⟩ := hrough 1 one_pos
  obtain ⟨r, hr, hr', I, _, z, e, hb, he, hg, ht, hc⟩ :=
    bad (C * (1/s₀)^(q+1)) (by positivity)
  have hi : Nonempty I := Fintype.card_pos_iff.mp
    (Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hc))
  have hf : Zoom.Family z e r H := ⟨hr, hr', hb, he, hg, ht⟩
  have ha : 0 ≤ p+ζ := by positivity
  obtain ⟨J, fj, hj, y, g, s, hs, hreg, hd⟩ := density_stop hf ha hi
  refine ⟨s, ?_, J, fj, hj, y, g, hs, hreg⟩
  by_contra! hle
  have hupper := rough s hs.pos hs.upper J y g hs.box hs.shift hs.miss hs.sparse
  rw [Real.div_rpow zero_le_one hr.le, Real.one_rpow, ← mul_div_assoc, mul_one,
    div_lt_iff₀ (Real.rpow_pos_of_pos hr _)] at hc
  exact hc.not_ge (hd.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.rpow_le_one hs.pos.le hs.upper ha)).trans (hupper.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (one_div_nonneg.mpr hs.pos.le)
        (one_div_le_one_div_of_le hs₀ hle) (by positivity)) hC.le))))

theorem no_bad (h : Incidence K p) {a : ℝ} (ha : p < a) : ¬BadScales K a 1 := by
  intro bad
  obtain ⟨s₀, h₀, touch⟩ := h.touch a ha
  obtain ⟨s, hl, J, _, _, x, d, hs, hreg⟩ := bad s₀ h₀
  obtain ⟨i,j,hij⟩ := touch s hs.pos hs.upper hl J x d hs.box hs.shift hreg
  exact hij.not_ge (by simpa using hs.miss i j)

namespace Cells

def half (p : Widths) : Widths where
  u := p.u/2
  w := p.w/2
  v := p.v/2
  hu := half_pos p.hu
  hw := half_pos p.hw
  shear := by linarith only [p.shear, p.hv]

theorem half_box (p : Widths) (x : Flag K) :
    InBox (center (half p) (label (half p) x)) p.u p.w p.v x := by
  simpa only [half, mul_div_cancel₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_div_cancel₀, two_mul, add_halves] using cell_box (half p) x

variable {X : Type} [Fintype X] {x : X → Flag K} {r a : ℝ}

theorem cell_population (h : Regular x r a) {p : Widths} (hu : p.u ≤ 1) (hw : p.w ≤ 1)
    (he : p.v = p.u*p.w) (hr : r ≤ p.v) (b : Label) :
    ((univ.filter (fun i => label (half p) (x i) = b)).card : ℝ) ≤
      2 * Fintype.card X * p.v^a := by
  rw [he]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (h (center (half p) b) p.u p.w p.hu p.hw hu hw (hr.trans_eq he))
  intro i hi
  have hh := half_box p (x i)
  rw [(mem_filter.mp hi).2, he] at hh
  exact mem_filter.mpr ⟨mem_univ _, hh.1, hh.2.1.trans (by linarith only [p.hw]), hh.2.2⟩

end Cells
end Projective
