module

public import Rich
public import CellsBranch

/-!
# A common subfamily for an arbitrary finite menu of scales

Occupancy control is inherited at all product scales, including scales
outside the menu. At each menu scale one also has a uniform upper bound
relative to the average mass of an occupied cell.
-/

@[expose] public section
noncomputable section
namespace Projective
open Shift Finset
open scoped Classical
namespace Cells

variable {K X Q : Type} [RCLike K] [Fintype X] [Fintype Q] {x : X → Flag K}
    {r a D : ℝ}

structure Profile (x : X → Flag K) (menu : Q → Widths) (r a D : ℝ) : Prop where
  balanced : ∀ q, Balanced x (half (menu q)) D
  product : ∀ p : Widths, p.u ≤ 1 → p.w ≤ 1 → p.v = p.u*p.w → r ≤ p.v →
    ∀ b, Branching.mass (lab x (half p)) b ≤ D * p.v^a

omit [Fintype Q] in
theorem Profile.count [Nonempty X] {menu : Q → Widths} (h : Profile x menu r a D)
    (p : Widths) (hu : p.u ≤ 1) (hw : p.w ≤ 1) (he : p.v = p.u*p.w) (hr : r ≤ p.v) :
    1 ≤ D * p.v^a * (Fintype.card (Bins x (half p)) : ℝ) := by
  have ht := sum_le_sum (s := univ) (fun b _ => h.product p hu hw he hr b)
  rwa [Branching.mass_sum, sum_const, card_univ, nsmul_eq_mul, mul_comm] at ht

private theorem mass_subset (S : Finset X) (p : Widths)
    (b : Bins (fun i : S => x i) p) :
    Branching.mass (lab (fun i : S => x i) p) b ≤
      ((univ.filter fun i => label p (x i) = b.val).card : ℝ) / S.card := by
  unfold Branching.mass
  rw [Fintype.card_coe]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro i hi
  simp only [Finset.mem_coe, mem_filter] at hi
  exact mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val hi.2⟩

theorem common_profile [Nonempty X] (h : Regular x r a) (menu : Q → Widths)
    (hD : (Branching.bins (Fintype.card X) (Fintype.card Q) : ℝ) ≤ D) :
    ∃ S : Finset X, S.Nonempty ∧ (Fintype.card X : ℝ) ≤ D*S.card ∧
      Profile (fun i : S => x i) menu r a (2*D) := by
  let f (q : Q) (i : X) := label (half (menu q)) (x i)
  obtain ⟨S,hS,hc,hb⟩ := Branching.regularize (B := fun _ => Label) f
  have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hc' : (Fintype.card X : ℝ) ≤ D*S.card := by
    exact (by exact_mod_cast hc : (Fintype.card X : ℝ) ≤
      (Branching.bins (Fintype.card X) (Fintype.card Q) : ℝ) * S.card).trans
      (mul_le_mul_of_nonneg_right hD hs.le)
  refine ⟨S,hS,hc',?_,?_⟩
  · intro q b
    let p := half (menu q)
    let y := fun i : S => x i
    have hsub : occupied univ y p ⊆ Branching.labels f S q := by
      intro c hmem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      unfold Branching.labels
      simp only [mem_image]
      exact ⟨i.val, i.property, rfl⟩
    have hcard : (occupied univ y p).card *
        (univ.filter (fun i => label p (x i) = b.val)).card ≤ 2*Fintype.card X := by
      apply (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
      convert hb q b.val (hsub b.property) using 1
      unfold Branching.pop
      congr 3
    have hn : 0 < ((occupied univ y p).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨b.val,b.property⟩)
    refine (mass_subset S p b).trans ?_
    rw [Fintype.card_coe, div_le_div_iff₀ hs hn, mul_comm, mul_assoc]
    exact le_trans (by exact_mod_cast hcard : _ ≤ 2*(Fintype.card X : ℝ))
      (mul_le_mul_of_nonneg_left hc' zero_le_two)
  · intro p hu hw he hr b
    refine (mass_subset S (half p) b).trans ((div_le_iff₀ hs).mpr ?_)
    apply (cell_population h hu hw he hr b.val).trans
    have hv := Real.rpow_pos_of_pos p.hv a
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' zero_le_two) hv.le).trans
      (by apply le_of_eq; ring)

end Cells
end Projective
