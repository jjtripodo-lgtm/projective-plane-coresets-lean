module

public import TotallyReal

/-!
# The real separated-flag lower exponent

This uses Pohoata's totally real construction. The d embeddings are fixed
by conjugation, so the squared norm argument applies to their images.
The two coefficient boxes now have d independent coordinates apiece.
-/

@[expose] public section
noncomputable section

namespace Projective.RealLower

open scoped ComplexConjugate
open Shift

def extendFlag (z : NormalFlag ℝ) : NormalFlag ℂ :=
  ⟨z.x, z.y, z.A, z.B⟩

theorem extend_normalize (z : NormalFlag ℝ) :
    extendFlag (normalize z) = normalize (extendFlag z) := by
  simp [extendFlag, Shift.normalize, Shift.length]

theorem descend {ι : Type*} (z : ι → NormalFlag ℝ) {δ : ℝ}
    (h : UnitFamily (fun i => extendFlag (z i)) δ) : UnitFamily z δ := by
  constructor
  · intro i
    simpa [extendFlag] using h.unit i
  · intro i
    simpa [extendFlag] using h.box i
  · intro i j hij
    have he : evaluate (extendFlag (z i)) (extendFlag (z j)) =
        ((evaluate (z i) (z j) : ℝ) : ℂ) := by
      simp [extendFlag, evaluate]
    have hg := h.gap i j hij
    rw [he] at hg
    simpa using hg

def realRaw (M : ℝ) (y a : ℂ) : NormalFlag ℝ :=
  ⟨y.re / M, (a.re + y.re * y.re) / 2 / M ^ 2, y.re / M, -1⟩

theorem extend_raw (M : ℝ) {y a : ℂ} (hy : y = conj y) (ha : a = conj a) :
    extendFlag (realRaw M y a) = CM.raw M y a := by
  have hy' := Complex.conj_eq_iff_re.mp hy.symm
  have ha' := Complex.conj_eq_iff_re.mp ha.symm
  simp [extendFlag, realRaw, CM.raw, CM.height, hy', ha', ← hy]

variable {d : ℕ}

open CM

/-- Two boxes of rank d lose a factor of order M² under trace selection. -/
theorem pairs_lower {B M : ℝ} {n : ℕ}
    (hd : 0 < d) (hB : 0 < B) (hM : 1 ≤ M)
    (hn : (Fintype.card (Box d B M × Box d B (M ^ 2)) : ℝ) ≤
      (2 * (2 * d * M ^ 2) + 1) * n) :
    1 / (B ^ (2 * d) * (4 * d + 1)) * M ^ (3 * d - 2) ≤ (n : ℝ) := by
  have hm := zero_lt_one.trans_le hM
  have hbox : (M / B) ^ d * (M ^ 2 / B) ^ d ≤
      (2 * (2 * d * M ^ 2) + 1) * n := by
    rw [Fintype.card_prod, Nat.cast_mul] at hn
    exact (mul_le_mul (box_card _ hB hm.le) (box_card _ hB (sq_nonneg M))
      (by positivity) (Nat.cast_nonneg _)).trans hn
  have hbig : (M ^ (3 * d)) / B ^ (2 * d) ≤ (4 * d + 1) * M ^ 2 * n := by
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, ← pow_add,
      show d + 2 * d = 3 * d by omega,
      show d + d = 2 * d by omega] at hbox
    exact hbox.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [hM]) (Nat.cast_nonneg n))
  have hpos : 0 < (4 * d + 1 : ℝ) * M ^ 2 * B ^ (2 * d) := by positivity
  have hprod := (div_le_iff₀ (by positivity : 0 < B ^ (2 * d))).mp hbig
  apply le_of_mul_le_mul_right _ hpos
  have hden : 0 < B ^ (2 * d) * (4 * d + 1 : ℝ) := by positivity
  rw [show (1 / (B ^ (2 * d) * (4 * d + 1))) * M ^ (3 * d - 2) *
      ((4 * d + 1) * M ^ 2 * B ^ (2 * d)) =
      (1 / (B ^ (2 * d) * (4 * d + 1)) * (B ^ (2 * d) * (4 * d + 1))) *
        (M ^ (3 * d - 2) * M ^ 2) by ring,
    div_mul_cancel₀ _ hden.ne', one_mul, ← pow_add, Nat.sub_add_cancel (show 2 ≤ 3 * d by omega)]
  linarith only [hprod]

/-- The normalized real family retains the full count of parameter pairs. -/
theorem BasisAtDegree.flags (h : BasisAtDegree d) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, 1 ≤ M →
      ∃ (n : ℕ) (z : Fin n → NormalFlag ℝ),
        UnitFamily z (scaleGap M d / 2) ∧ c * M ^ (3 * d - 2) ≤ (n : ℝ) := by
  obtain ⟨E, inst, σ, O, hbar, hN, hT, ⟨b⟩⟩ := h
  have hb := b.linearIndependent
  obtain ⟨B, hB, hbnd⟩ := common_bound (fun i => (σ i).comp O.subtype) b
  refine ⟨1 / (B ^ (2 * d) * (4 * d + 1)), by positivity, ?_⟩
  intro M hM
  have hm := zero_le_one.trans hM
  let X := Box d B M × Box d B (M ^ 2)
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
  let j : Fin d := ⟨0, hd⟩
  let Y (i : Fin n) := y (g i)
  let A (i : Fin n) := a (g i)
  let z (i : Fin n) := Shift.normalize (realRaw M (σ j (Y i)) (σ j (A i)))
  refine ⟨n, z, descend z ?_, RealLower.pairs_lower hd hB hM hn⟩
  have hext : (fun i => extendFlag (z i)) =
      fun i => Shift.normalize (CM.raw M (σ j (Y i)) (σ j (A i))) := by
    funext i
    unfold z
    rw [extend_normalize, extend_raw _ (hbar j _) (hbar j _)]
  rw [hext, ← Fintype.card_fin d]
  refine unit_family id σ j hbar O (fun _ h => h) hN Y A
    (hpair.comp hg) ?_ ?_ ?_ (zero_lt_one.trans_le hM) ?_ ?_
  · intro i
    exact ⟨_, (combination b (g i).1).property, rfl⟩
  · intro i
    exact ⟨_, (combination b (g i).2).property, rfl⟩
  · intro i l
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (he i l)
  · intro k i
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hy (g k) i) _
  · intro k i
    rw [Complex.normSq_eq_norm_sq, show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha (g k) i) _

/-- One spare power of M absorbs the constants at fixed degree. -/
theorem count_power {M C c η : ℝ} {d : ℕ}
    (hd : 0 < d) (hη : 2 < d * η)
    (hC : 0 < C) (hc : 0 < c) (hM : 1 ≤ M) (hlarge : C ^ (3 / 2 - η) / c ≤ M) :
    (C * M ^ (2 * d)) ^ (3 / 2 - η) ≤ c * M ^ (3 * d - 2) := by
  have hM' := lt_of_lt_of_le zero_lt_one hM
  have he : 1 + ((2 * d : ℕ) : ℝ) * (3 / 2 - η) ≤ ((3 * d - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 2 ≤ 3 * d by omega)]
    push_cast
    linarith only [hη]
  have hfac : C ^ (3 / 2 - η) ≤ c * M := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hlarge
  calc
    _ = C ^ (3 / 2 - η) * (M ^ (2 * d)) ^ (3 / 2 - η) :=
      Real.mul_rpow hC.le (pow_nonneg hM'.le _)
    _ ≤ c * M * (M ^ (2 * d)) ^ (3 / 2 - η) :=
      mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (pow_nonneg hM'.le _) _)
    _ = c * M ^ (1 + ((2 * d : ℕ) : ℝ) * (3 / 2 - η)) := by
      rw [Real.rpow_add hM', Real.rpow_one, Real.rpow_natCast_mul hM'.le, mul_assoc]
    _ ≤ c * M ^ ((3 * d - 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM he) hc.le
    _ = _ := by rw [Real.rpow_natCast]

/-- The degree is chosen once for each exponent slack. The lattice estimate
is then used at every real parameter above a fixed threshold in that degree. -/
theorem flagLower : FlagLower ℝ (3 / 2) := by
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
  obtain ⟨d, hNd, hdcount⟩ := unbounded N
  have hd : 0 < d := by omega
  have hηd : 2 < d * η := (div_lt_iff₀ hη).mp (hN.trans (Nat.cast_lt.mpr hNd))
  obtain ⟨c, hc, hflags⟩ := hdcount.flags hd
  let C := 2 * (4 : ℝ) ^ (d - 1)
  have hC : 0 < C := mul_pos zero_lt_two (pow_pos (by norm_num) _)
  let L := max 1 (C ^ (3 / 2 - η) / c)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨1 / (C * L ^ (2 * d)), one_div_pos.mpr (mul_pos hC (pow_pos hL _)), ?_⟩
  intro δ hδ hsmall
  obtain ⟨M, hM, hscale⟩ := choose_parameter hd hC hδ hsmall
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hM.le
  obtain ⟨n, z, hz, hn⟩ := hflags M h₁
  have hgap : scaleGap M d / 2 = δ := by
    rw [scaleGap, div_div, mul_comm _ (2 : ℝ), ← mul_assoc,
      show 2 * (4 : ℝ) ^ (d - 1) = C from rfl, ← hscale, one_div_one_div]
  rw [hgap] at hz
  refine ⟨n, z, hz, ?_⟩
  rw [hscale]
  exact (RealLower.count_power hd hηd hC hc h₁ h₂).trans hn

#print axioms descend
#print axioms BasisAtDegree.flags
#print axioms RealLower.count_power
#print axioms flagLower

end Projective.RealLower
