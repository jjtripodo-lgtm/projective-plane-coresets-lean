module

public import Select
public import Density

/-!
# Simultaneous regularization on a finite mesh

The zoomed list satisfies pairwise exclusion, so the elementary upper bound
controls the number of population bins. Use integer cell populations instead
of relative frequencies. No small cells need to be deleted. A single subset
works for every partition, even if the partitions are not nested.
-/

@[expose] public section
noncomputable section
namespace Projective.Branching
open Finset
open scoped Classical

variable {X Q : Type} [Fintype X] [Fintype Q] {B : Q → Type}

private theorem large_fiber {L : Type} [Fintype L] [Nonempty X] (f : X → L) :
    ∃ T : Finset X, T.Nonempty ∧ Fintype.card X ≤ Fintype.card L * T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, f i = f j := by
  have : Nonempty L := Nonempty.map f inferInstance
  let S (l : L) := univ.filter fun i => f i = l
  obtain ⟨l, _, hl⟩ := exists_max_image univ (fun l => (S l).card) univ_nonempty
  have hc : Fintype.card X ≤ Fintype.card L * (S l).card := by
    have he : ∑ b, (S b).card = Fintype.card X := by
      simpa only [S, mem_univ, filter_true, card_univ] using
        sum_card_fiberwise_eq_card_filter univ univ f
    rw [← he]
    simpa using (sum_le_sum hl : ∑ b, (S b).card ≤ ∑ _b : L, (S l).card)
  refine ⟨S l, card_pos.mp ?_, hc, ?_⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hc
    exact (Fintype.card_pos (α := X)).not_ge hc
  · intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

/-- Original population of a cell, including every copy of repeated data. -/
def pop (f : ∀ q, X → B q) (q : Q) (b : B q) :=
  (univ.filter fun i => f q i = b).card

/-- Cost of simultaneously binning all the original populations. -/
def bins (n k : ℕ) := (Nat.log 2 n + 1) ^ k

def labels (f : ∀ q, X → B q) (S : Finset X) (q : Q) := S.image (f q)

theorem regularize [Nonempty X] (f : ∀ q, X → B q) :
    ∃ S : Finset X, S.Nonempty ∧
      Fintype.card X ≤ bins (Fintype.card X) (Fintype.card Q) * S.card ∧
      ∀ q, ∀ b ∈ labels f S q,
        (labels f S q).card * pop f q b ≤ 2 * Fintype.card X := by
  let m := Nat.log 2 (Fintype.card X) + 1
  let profile (i : X) : Q → Fin m := fun q =>
    ⟨Nat.log 2 (pop f q (f q i)), Nat.lt_succ_of_le
      (Nat.log_mono_right (card_le_univ _))⟩
  obtain ⟨S, hS, hc, he⟩ := large_fiber profile
  rw [Fintype.card_fun, Fintype.card_fin] at hc
  refine ⟨S, hS, hc, ?_⟩
  intro q b hb
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  have cmp (c : B q) (h : c ∈ labels f S q) :
      pop f q (f q i) ≤ 2 * pop f q c := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    have heq : Nat.log 2 (pop f q (f q i)) = Nat.log 2 (pop f q (f q j)) :=
      congrArg Fin.val (congrFun (he i hi j hj) q)
    have hpos : 0 < pop f q (f q j) :=
      card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (pop f q (f q i))
    rw [heq, pow_succ'] at hx
    exact hx.le.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hpos.ne'))
  have hsum : ∑ c ∈ labels f S q, pop f q c ≤ Fintype.card X := by
    unfold pop
    rw [show (∑ c ∈ labels f S q, (univ.filter (fun i => f q i = c)).card) = _ from sum_card_fiberwise_eq_card_filter univ (labels f S q) (f q)]
    exact card_le_univ _
  have hs := sum_le_sum cmp
  rw [sum_const, smul_eq_mul, ← mul_sum] at hs
  exact hs.trans (Nat.mul_le_mul_left _ hsum)

def occupied (f : ∀ q, X → B q) (S : Finset X) (q : Q) (i : S) : labels f S q :=
  ⟨f q i, mem_image_of_mem _ i.property⟩

omit [Fintype Q] in
theorem mass_restrict (f : ∀ q, X → B q) (S : Finset X)
    (q : Q) (b : labels f S q) :
    mass (occupied f S q) b ≤ (pop f q b : ℝ) / S.card := by
  have hi : (univ.filter (fun i : S => occupied f S q i = b)).card ≤ pop f q b := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val (mem_filter.mp hi).2⟩
  unfold mass
  rw [Fintype.card_coe]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  convert hi using 1
  congr 2

theorem regular_mass [Nonempty X] (f : ∀ q, X → B q) :
    ∃ S : Finset X, S.Nonempty ∧
      Fintype.card X ≤ bins (Fintype.card X) (Fintype.card Q) * S.card ∧
      ∀ q, ∀ b : labels f S q,
        mass (occupied f S q) b ≤
          2 * bins (Fintype.card X) (Fintype.card Q) / Fintype.card (labels f S q) := by
  obtain ⟨S, hS, hcard, hb⟩ := regularize f
  refine ⟨S, hS, hcard, ?_⟩
  intro q b
  refine (mass_restrict f S q b).trans ?_
  rw [Fintype.card_coe]
  have ht : 0 < ((labels f S q).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨b, b.property⟩)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hS)) ht, mul_comm (pop f q b : ℝ),
    mul_assoc]
  exact_mod_cast (hb q b b.property).trans (Nat.mul_le_mul_left 2 hcard)

theorem bins_small {K : Type} [RCLike K] {p η H : ℝ} (h : SparseUpperAt K p H) (hp : 0 ≤ p)
    (hη : 0 < η) (k : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r < r₀ →
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → Shift.Flag K) (d : ι → K),
      Zoom.Family x d r H → (bins (Fintype.card ι) k : ℝ) ≤ (1/r)^η := by
  obtain ⟨C, hC, bound⟩ := h 1 one_pos
  let D := p+1+1
  let b := η / (k+1 : ℝ)
  let a := (b/2)/D
  have hD : 0 < D := by unfold D; positivity
  have hka : 0 < (k:ℝ)+1 := by positivity
  have hb : 0 < b := div_pos hη hka
  have ha : 0 < a := div_pos (half_pos hb) hD
  let A := 1/a/Real.log 2 + 1
  have hA : 0 < A := by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold A
    positivity
  refine ⟨min (1/(C ^ (1:ℝ)⁻¹)) (1/(A ^ (b/2)⁻¹)), by positivity, ?_⟩
  intro r hcut ι _ _ x d hf
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hcut
  have hr := hf.pos
  have hx := (one_le_div hr).mpr hf.upper
  have hsize := (bound r hr hf.upper ι x d hf.box hf.shift hf.miss hf.sparse).trans
    (absorb_factor _ hC one_pos hr h₁)
  have hl : (2 : ℝ) ^ Nat.log 2 (Fintype.card ι) ≤ (1/r)^D :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (Fintype.card_ne_zero (α := ι))) hsize
  have hm := Bands.band_number ha hl
  rw [← Real.rpow_mul (by positivity), show D*a = b/2 by
    unfold a; rw [mul_div_cancel₀ _ hD.ne']] at hm
  have hlog := hm.trans (absorb_factor _ hA (half_pos hb) hr h₂)
  rw [add_halves] at hlog
  unfold bins
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  refine (pow_le_pow_left₀ (by positivity) hlog k).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hx
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hb.le).trans
    (div_mul_cancel₀ η hka.ne').le

end Projective.Branching
