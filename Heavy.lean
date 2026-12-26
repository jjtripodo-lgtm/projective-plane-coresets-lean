module
public import Uniform

/-!
# Localize on two refinements only

The first radius needs counts in just the two marginal partitions.
At every later radius it suffices to know the global upper mass per cell
and the size of the chosen subfamily. No union bound over radii is needed.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells
open Finset Shift

variable {K X : Type} [RCLike K] [Fintype X] {x : X → Flag K} {p q u : Widths} {D : ℝ}

def number (x : X → Flag K) (p : Widths) : ℝ := Fintype.card (Bins x p)

theorem number_pos [Nonempty X] (x : X → Flag K) (p : Widths) : 0 < number x p :=
  bins_card_pos x p

structure Heavy (x : X → Flag K) (p : Widths) (S : Finset X) : Prop where
  large : (Fintype.card X : ℝ) ≤ 2 * number x p * S.card
  one : ∀ i ∈ S, ∀ j ∈ S, label p (x i) = label p (x j)

theorem heavy [Nonempty X] (h : Balanced x p D) (hq : Refines q p) (hu : Refines u p) :
    ∃ S : Finset X, S.Nonempty ∧ Heavy x p S ∧
      ((occupied S x q).card : ℝ) ≤ 4 * overlap K * D * number x q / number x p ∧
      ((occupied S x u).card : ℝ) ≤ 4 * overlap K * D * number x u / number x p := by
  let t (b : Bool) := if b then q else u
  have ht (b : Bool) : Refines (t b) p := by cases b <;> first | exact hu | exact hq
  obtain ⟨l,hl,hc⟩ := select x p t h ht
  let S := univ.filter fun i => lab x p i = l
  have hx : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn := number_pos x p
  have hm : (Fintype.card X : ℝ) ≤ 2 * number x p * S.card := by
    have hmass : Branching.mass (lab x p) l = (S.card : ℝ) / Fintype.card X := by
      unfold Branching.mass S
      congr 3
      congr 1
    rw [hmass] at hl
    change 1 / (2 * number x p) ≤ (S.card : ℝ) / Fintype.card X at hl
    rw [div_le_div_iff₀ (by positivity) hx, one_mul, mul_comm] at hl
    exact hl
  have hs : S.Nonempty := by
    by_contra! he
    rw [he, card_empty, Nat.cast_zero, mul_zero] at hm
    exact hx.not_ge hm
  have hb (b : Bool) : ((occupied S x (t b)).card : ℝ) ≤
      4 * overlap K * D * number x (t b) / number x p := by
    have hh := hc b
    rw [touching_eq, Fintype.card_bool, Nat.cast_ofNat, show 2 * overlap K * 2 =
      4 * overlap K by ring] at hh
    exact hh
  refine ⟨S,hs,⟨hm,?_⟩,hb true,hb false⟩
  intro i hi j hj
  exact congrArg Subtype.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

abbrev LocalBins (x : X → Flag K) (S : Finset X) (q : Widths) := ↥(occupied S x q)
def localLabel (x : X → Flag K) (S : Finset X) (q : Widths) (i : S) : LocalBins x S q :=
  ⟨label q (x i), mem_image_of_mem _ i.property⟩

theorem Heavy.population [Nonempty X] {S : Finset X} (h : Heavy x p S)
    (hb : Balanced x q D) (hd : 0 ≤ D) (Y : Finset S) {C : ℝ}
    (hc : ((occupied Y (fun i : S => x i) q).card : ℝ) ≤ C) :
    (Y.card : ℝ) ≤ Fintype.card S * (2 * C * D * number x p / number x q) := by
  classical
  let idx := occupied Y (fun i : S => x i) q
  let fiber (l : Label) := univ.filter fun i : X => label q (x i) = l
  have hsub : Y.image Subtype.val ⊆ idx.biUnion fiber := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨label q (x j),mem_image_of_mem _ hj,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have ht := (card_le_card hsub).trans card_biUnion_le
  rw [card_image_of_injective _ Subtype.val_injective] at ht
  have hx : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn := number_pos x q
  have he (l : Label) (hl : l ∈ idx) :
      ((fiber l).card : ℝ) ≤ D / number x q * Fintype.card X := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hl
    rw [← div_le_iff₀ hx]
    convert hb (lab x q j) using 1
    unfold Branching.mass
    congr 3
    ext i
    simp only [fiber, mem_filter, Subtype.ext_iff, lab]
    rfl
  have hpos : 0 ≤ C := (Nat.cast_nonneg _).trans hc
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [Nat.cast_sum]
  have hs := sum_le_card_nsmul idx (fun l => ((fiber l).card : ℝ)) _ he
  rw [nsmul_eq_mul] at hs
  apply hs.trans
  apply (mul_le_mul hc (mul_le_mul_of_nonneg_left h.large (div_nonneg hd hn.le))
    (by positivity) hpos).trans
  rw [Fintype.card_coe]
  apply le_of_eq
  ring

end Projective.Cells
