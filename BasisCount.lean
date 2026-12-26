module

public import Count
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Counting equal-trace pairs from one integral basis

Choose both coordinates from boxes of integer coefficients in the same
independent family. Partition the pairs by the integer trace of the second
coordinate. Since that coordinate has modulus at most M² in every embedding,
there are at most 4 d M² + 1 trace values. A largest class has the required
common trace, which need not be zero.
-/

@[expose] public section
noncomputable section

namespace Projective.CM

open scoped ComplexConjugate

variable {d k N : ℕ} {R : Type*} [Ring R]

/-- Coefficients run from zero through the integer part of X/B. -/
abbrev Box (k : ℕ) (B X : ℝ) := Fin k → Fin (⌊X / B⌋₊ + 1)

theorem box_card (k : ℕ) {B X : ℝ} (hB : 0 < B) (hX : 0 ≤ X) :
    (X / B) ^ k ≤ (Fintype.card (Box k B X) : ℝ) := by
  unfold Box
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  exact pow_le_pow_left₀ (div_nonneg hX hB.le) (Nat.lt_floor_add_one _).le _

def combination (b : Fin k → R) (w : Fin k → Fin N) : R :=
  ∑ i, ((w i).val : ℤ) • b i

def doubled (b : Fin k → R) (w : Fin k → Fin N) : R :=
  combination b w + combination b w

/-- Independent generators give distinct even parameters, including
when some coefficients vanish. -/
theorem doubled_injective {b : Fin k → R} (hb : LinearIndependent ℤ b) :
    Function.Injective (doubled (N := N) b) := by
  intro w v he
  have h : ∑ i, (((w i).val : ℤ) + (w i).val) • b i =
      ∑ i, (((v i).val : ℤ) + (v i).val) • b i := by
    simp only [add_smul, Finset.sum_add_distrib]
    exact he
  funext i
  apply Fin.ext
  have hi := (Fintype.linearIndependent_iffₛ.mp hb) _ _ h i
  omega

/-- A single constant works simultaneously for every embedding. -/
theorem common_bound (σ : Fin d → R →+* ℂ) (b : Fin k → R) :
    ∃ B : ℝ, 0 < B ∧ ∀ j, 2 * ∑ i, ‖σ j (b i)‖ ≤ B := by
  let g : Fin d → ℝ := fun j => 2 * ∑ i, ‖σ j (b i)‖
  have hg (j : Fin d) (_ : j ∈ Finset.univ) : 0 ≤ g j :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨1 + ∑ j, g j, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg hg), ?_⟩
  intro j
  exact (Finset.single_le_sum hg (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)

theorem doubled_bound (σ : R →+* ℂ) (b : Fin k → R) {B X : ℝ}
    (hB : 0 < B) (hX : 0 ≤ X) (hb : 2 * ∑ i, ‖σ (b i)‖ ≤ B) (w : Box k B X) :
    ‖σ (doubled b w)‖ ≤ X := by
  have hcombo : ‖σ (combination b w)‖ ≤ X / B * ∑ i, ‖σ (b i)‖ := by
    rw [combination, map_sum, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, norm_mul, Complex.norm_natCast]
    have hle : ((w i).val : ℝ) ≤ X / B :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (w i).isLt)).trans (Nat.floor_le (div_nonneg hX hB.le))
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  rw [doubled, map_add]
  have hm := mul_le_mul_of_nonneg_left hb (div_nonneg hX hB.le)
  rw [div_mul_cancel₀ _ hB.ne'] at hm
  exact (norm_add_le _ _).trans (by linarith only [hm, hcombo])

variable {α : Type*} [Fintype α]

/-- A finite map has a fiber whose cardinality times the target size
is at least the cardinality of its domain. -/
theorem large_fiber (f : α → Fin (N + 1)) :
    ∃ (n : ℕ) (g : Fin n → α), Function.Injective g ∧
      (∀ i j, f (g i) = f (g j)) ∧ Fintype.card α ≤ (N + 1) * n := by
  let count := fun j => Fintype.card {x // f x = j}
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ count Finset.univ_nonempty
  let e := (Fintype.equivFin {x // f x = j}).symm
  refine ⟨count j, fun i => (e i).val, Subtype.val_injective.comp e.injective,
    fun i l => (e i).property.trans (e l).property.symm, ?_⟩
  calc
    _ = ∑ i, count i := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    _ ≤ ∑ _i : Fin (N + 1), count j := Finset.sum_le_sum hj
    _ = _ := by simp [Finset.sum_const]

/-- Shifting the interval by T allows natural-valued grid labels. Two
integers in the same half-open interval of length one coincide. -/
theorem common_integer (u : α → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hb : ∀ x, |u x| ≤ T) (hi : ∀ x, ∃ z : ℤ, u x = (z : ℝ)) :
    ∃ (n : ℕ) (g : Fin n → α), Function.Injective g ∧
      (∀ i j, u (g i) = u (g j)) ∧ (Fintype.card α : ℝ) ≤ (2 * T + 1) * n := by
  let label : α → Fin (⌊2 * T⌋₊ + 1) := fun x =>
    ⟨⌊u x + T⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp (hb x)).2]))⟩
  obtain ⟨n, g, hg, he, hn⟩ := large_fiber label
  refine ⟨n, g, hg, ?_, ?_⟩
  · have hle (i j : Fin n) : u (g i) ≤ u (g j) := by
      have hfloor : ⌊u (g i) + T⌋₊ = ⌊u (g j) + T⌋₊ := congrArg Fin.val (he i j)
      have h₁ := Nat.lt_floor_add_one (u (g i) + T)
      rw [hfloor] at h₁
      have h₂ := Nat.floor_le (show 0 ≤ u (g j) + T by linarith [(abs_le.mp (hb (g j))).1])
      have h₃ : u (g i) < u (g j) + 1 := by linarith only [h₁, h₂]
      obtain ⟨a, ha⟩ := hi (g i)
      obtain ⟨b, hb'⟩ := hi (g j)
      rw [ha, hb'] at h₃ ⊢
      have hij : a < b + 1 := by exact_mod_cast h₃
      exact Int.cast_le.mpr (by omega)
    exact fun i j => le_antisymm (hle i j) (hle j i)
  · have h := Nat.cast_le (α := ℝ) |>.mpr hn
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.floor_le (mul_nonneg zero_le_two hT)) _) (Nat.cast_nonneg _))

variable {E : Type} [Field E]

/-- Full trace in paired coordinates. -/
def pairedTrace (σ : Fin d → E →+* ℂ) (x : E) : ℝ := 2 * ∑ i, (σ i x).re

theorem trace_bound (σ : Fin d → E →+* ℂ) (x : E) {M : ℝ}
    (h : ∀ i, ‖σ i x‖ ≤ M ^ 2) : |pairedTrace σ x| ≤ 2 * d * M ^ 2 := by
  have hh : |∑ i, (σ i x).re| ≤ d * M ^ 2 := by
    calc
      _ ≤ ∑ i, |(σ i x).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm _).trans (h i)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [pairedTrace, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh zero_le_two

/-- Two full coefficient boxes lose at most the factor 4 d M² + 1.
Here M ≥ 1 so the extra 1 is absorbed in the constant. -/
theorem pairs_lower {B M : ℝ} {n : ℕ}
    (hd : 0 < d) (hB : 0 < B) (hM : 1 ≤ M)
    (hn : (Fintype.card (Box (2 * d) B M × Box (2 * d) B (M ^ 2)) : ℝ) ≤
      (2 * (2 * d * M ^ 2) + 1) * n) :
    1 / (B ^ (4 * d) * (4 * d + 1)) * M ^ (6 * d - 2) ≤ (n : ℝ) := by
  have hm := zero_lt_one.trans_le hM
  have hbox : (M / B) ^ (2 * d) * (M ^ 2 / B) ^ (2 * d) ≤
      (2 * (2 * d * M ^ 2) + 1) * n := by
    rw [Fintype.card_prod, Nat.cast_mul] at hn
    exact (mul_le_mul (box_card _ hB hm.le) (box_card _ hB (sq_nonneg M))
      (by positivity) (Nat.cast_nonneg _)).trans hn
  have hbig : (M ^ (6 * d)) / B ^ (4 * d) ≤ (4 * d + 1) * M ^ 2 * n := by
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, ← pow_add,
      show 2 * d + 2 * (2 * d) = 6 * d by omega,
      show 2 * d + 2 * d = 4 * d by omega] at hbox
    exact hbox.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [hM]) (Nat.cast_nonneg n))
  have hpos : 0 < (4 * d + 1 : ℝ) * M ^ 2 * B ^ (4 * d) := by positivity
  have hprod := (div_le_iff₀ (by positivity : 0 < B ^ (4 * d))).mp hbig
  apply le_of_mul_le_mul_right _ hpos
  have hden : 0 < B ^ (4 * d) * (4 * d + 1 : ℝ) := by positivity
  rw [show (1 / (B ^ (4 * d) * (4 * d + 1))) * M ^ (6 * d - 2) *
      ((4 * d + 1) * M ^ 2 * B ^ (4 * d)) =
      (1 / (B ^ (4 * d) * (4 * d + 1)) * (B ^ (4 * d) * (4 * d + 1))) *
        (M ^ (6 * d - 2) * M ^ 2) by ring,
    div_mul_cancel₀ _ hden.ne', one_mul, ← pow_add, Nat.sub_add_cancel (show 2 ≤ 6 * d by omega)]
  linarith only [hprod]

/-- A single independent family suffices for both parameter boxes. The
embedding bounds and the common trace class are constructed in the proof. -/
theorem count_of_independent (hd : 0 < d) (bar : E → E) (σ : Fin d → E →+* ℂ)
    (hbar : ∀ i x, σ i (bar x) = conj (σ i x)) (O : Subring E)
    (hO : ∀ x ∈ O, bar x ∈ O)
    (hN : ∀ x ∈ O, ∃ m : ℕ, ∏ i, Complex.normSq (σ i x) = (m : ℝ))
    (hT : ∀ x ∈ O, ∃ z : ℤ, pairedTrace σ x = (z : ℝ))
    (b : Fin (2 * d) → O) (hb : LinearIndependent ℤ b) : CountAtDegree d := by
  obtain ⟨B, hB, hbnd⟩ := common_bound (fun i => (σ i).comp O.subtype) b
  refine ⟨E, inferInstance, bar, σ, O, hbar, hO, hN,
    1 / (B ^ (4 * d) * (4 * d + 1)), 1, by positivity, one_pos, ?_⟩
  intro M hM
  have hm := zero_le_one.trans hM
  let X := Box (2 * d) B M × Box (2 * d) B (M ^ 2)
  let y (w : X) : E := O.subtype (doubled b w.1)
  let a (w : X) : E := O.subtype (doubled b w.2)
  have hpair : Function.Injective (fun w => (y w, a w)) := by
    intro w v he
    apply Prod.ext
    · apply doubled_injective hb
      exact Subtype.ext (congrArg Prod.fst he)
    · apply doubled_injective hb
      exact Subtype.ext (congrArg Prod.snd he)
  have hy (w : X) (i : Fin d) : ‖σ i (y w)‖ ≤ M :=
    doubled_bound ((σ i).comp O.subtype) b hB hm (hbnd i) w.1
  have ha (w : X) (i : Fin d) : ‖σ i (a w)‖ ≤ M ^ 2 :=
    doubled_bound ((σ i).comp O.subtype) b hB (sq_nonneg M) (hbnd i) w.2
  have ht (w : X) : ∃ z : ℤ, pairedTrace σ (a w) = (z : ℝ) :=
    hT _ (doubled b w.2).property
  obtain ⟨n, g, hg, he, hn⟩ := common_integer (fun w => pairedTrace σ (a w))
    (show 0 ≤ 2 * d * M ^ 2 by positivity) (fun w => trace_bound σ _ (ha w)) ht
  refine ⟨n, fun i => y (g i), fun i => a (g i), hpair.comp hg, ?_, ?_, ?_, ?_, ?_,
    pairs_lower hd hB hM hn⟩
  · intro i
    exact ⟨_, (combination b (g i).1).property, rfl⟩
  · intro i
    exact ⟨_, (combination b (g i).2).property, rfl⟩
  · intro i j
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (he i j)
  · intro k i
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hy (g k) i) _
  · intro k i
    rw [Complex.normSq_eq_norm_sq, show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha (g k) i) _

/-- Standard arithmetic input at a fixed positive degree. -/
def BasisAtDegree (d : ℕ) : Prop :=
  ∃ (E : Type) (_inst : Field E) (bar : E → E) (σ : Fin d → E →+* ℂ) (O : Subring E),
    (∀ i x, σ i (bar x) = conj (σ i x)) ∧
    (∀ x ∈ O, bar x ∈ O) ∧
    (∀ x ∈ O, ∃ m : ℕ, ∏ i, Complex.normSq (σ i x) = (m : ℝ)) ∧
    (∀ x ∈ O, ∃ z : ℤ, pairedTrace σ x = (z : ℝ)) ∧
    Nonempty (Module.Basis (Fin (2 * d)) ℤ O)

theorem BasisAtDegree.count {d : ℕ} (h : BasisAtDegree d) (hd : 0 < d) :
    CountAtDegree d := by
  obtain ⟨E, inst, bar, σ, O, hbar, hO, hN, hT, ⟨b⟩⟩ := h
  exact count_of_independent hd bar σ hbar O hO hN hT b b.linearIndependent

/-- The only dependence on degree is through the existence of the arithmetic data. -/
def UnboundedBases : Prop := ∀ N : ℕ, ∃ d : ℕ, N < d ∧ BasisAtDegree d

theorem UnboundedBases.counts (h : UnboundedBases) : UnboundedCounts := by
  intro N
  obtain ⟨d, hd, hdata⟩ := h N
  exact ⟨d, hd, hdata.count (by omega)⟩

theorem UnboundedBases.flagLower (h : UnboundedBases) : FlagLower ℂ 3 :=
  h.counts.flagLower

#print axioms doubled_injective
#print axioms common_integer
#print axioms count_of_independent
#print axioms BasisAtDegree.count
#print axioms UnboundedBases.flagLower

end Projective.CM
