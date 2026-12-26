module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The CM residual and its separation at a selected embedding

Take one embedding from each conjugate pair. The trace condition is equality
of sums of real parts, with the common factor 2 removed. The order bound uses a subring
stable under conjugation on which the product of squared moduli is integral.
Membership of the residual, its nonvanishing and its lower bound are proved here.
-/

@[expose] public section

noncomputable section

namespace Projective.CM

open scoped ComplexConjugate

variable {E ι : Type*} [Field E] [Fintype ι]

/-- Height of the point with first coordinate y and trace parameter a. -/
def height (bar : E → E) (y a : E) : E :=
  (a + y * bar y) / 2

/-- Height on the first tangent line at z, minus the second point's height. -/
def residual (bar : E → E) (y a z b : E) : E :=
  height bar y a - height bar z b + bar y * (z - y)

theorem map_residual (bar : E → E) (σ : E →+* ℂ)
    (hbar : ∀ x, σ (bar x) = conj (σ x)) (y a z b : E) :
    σ (residual bar y a z b) = residual conj (σ y) (σ a) (σ z) (σ b) := by
  simp only [residual, height, map_add, map_sub, map_mul, map_div₀, map_ofNat, hbar]

/-- The alternating mixed terms have no real part. -/
theorem residual_re (y a z b : ℂ) :
    2 * (residual conj y a z b).re =
      a.re - b.re - Complex.normSq (z - y) := by
  simp only [residual, height, Complex.div_ofNat_re, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, Complex.sub_im]
  ring

private theorem complex_two_ne_zero : (2 : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

/-- Equality of traces turns a vanishing cross residual into equality of both parameters. -/
theorem residual_eq_zero_iff (bar : E → E) (σ : ι → E →+* ℂ) (j : ι)
    (hbar : ∀ i x, σ i (bar x) = conj (σ i x)) {y a z b : E}
    (htr : ∑ i, (σ i a).re = ∑ i, (σ i b).re) :
    residual bar y a z b = 0 ↔ y = z ∧ a = b := by
  constructor
  · intro hd
    have hr (i : ι) : residual conj (σ i y) (σ i a) (σ i z) (σ i b) = 0 := by
      rw [← map_residual bar (σ i) (hbar i), hd, map_zero]
    have hterm (i : ι) : Complex.normSq (σ i (z - y)) = (σ i a).re - (σ i b).re := by
      rw [map_sub]
      have h := residual_re (σ i y) (σ i a) (σ i z) (σ i b)
      rw [hr i, Complex.zero_re] at h
      linarith
    have hsum : ∑ i, Complex.normSq (σ i (z - y)) = 0 := by
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, htr, sub_self]
    have hnonneg (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ Complex.normSq (σ i (z - y)) :=
      Complex.normSq_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum j (Finset.mem_univ j)
    have hzy : z = y :=
      sub_eq_zero.mp ((map_eq_zero (σ j)).mp (Complex.normSq_eq_zero.mp hzero))
    subst z
    have h := hr j
    simp only [residual, height, sub_self, mul_zero, add_zero, sub_eq_zero,
      div_left_inj₀ complex_two_ne_zero, add_left_inj] at h
    refine ⟨rfl, sub_eq_zero.mp ((map_eq_zero (σ j)).mp ?_)⟩
    rw [map_sub, h, sub_self]
  · rintro ⟨rfl, rfl⟩
    simp [residual]

theorem normSq_add_le (v w : ℂ) :
    Complex.normSq (v + w) ≤ 2 * (Complex.normSq v + Complex.normSq w) := by
  have h := Complex.normSq_nonneg (v - w)
  rw [Complex.normSq_sub] at h
  rw [Complex.normSq_add]
  linarith

theorem normSq_sub_le (v w : ℂ) :
    Complex.normSq (v - w) ≤ 2 * (Complex.normSq v + Complex.normSq w) := by
  simpa only [sub_eq_add_neg, Complex.normSq_neg] using normSq_add_le v (-w)

theorem height_bound {M : ℝ} {y a : ℂ}
    (hy : Complex.normSq y ≤ M ^ 2) (ha : Complex.normSq a ≤ M ^ 4) :
    Complex.normSq (height conj y a) ≤ M ^ 4 := by
  have h := normSq_add_le a (y * conj y)
  rw [Complex.normSq_mul, Complex.normSq_conj] at h
  rw [height, Complex.normSq_div, Complex.normSq_ofNat]
  linarith only [h, ha, mul_self_le_mul_self (Complex.normSq_nonneg y) hy]

/-- The bound |D| ≤ 4 M², squared to avoid taking square roots. -/
theorem residual_bound {M : ℝ} {y a z b : ℂ}
    (hy : Complex.normSq y ≤ M ^ 2) (ha : Complex.normSq a ≤ M ^ 4)
    (hz : Complex.normSq z ≤ M ^ 2) (hb : Complex.normSq b ≤ M ^ 4) :
    Complex.normSq (residual conj y a z b) ≤ (4 * M ^ 2) ^ 2 := by
  have h₁ : Complex.normSq (height conj y a - height conj z b) ≤ 4 * M ^ 4 := by
    linarith only [normSq_sub_le (height conj y a) (height conj z b), height_bound hy ha,
      height_bound hz hb]
  have h₂ : Complex.normSq (z - y) ≤ 4 * M ^ 2 := by
    linarith only [normSq_sub_le z y, hz, hy]
  have h₃ : Complex.normSq (conj y * (z - y)) ≤ M ^ 2 * (4 * M ^ 2) := by
    rw [Complex.normSq_mul, Complex.normSq_conj]
    exact mul_le_mul hy h₂ (Complex.normSq_nonneg _) (sq_nonneg _)
  unfold residual
  linarith only [normSq_add_le (height conj y a - height conj z b) (conj y * (z - y)), h₁, h₃]

/-- Removing one factor from a positive integral product gives the power d - 1. -/
theorem factor_bound (w : ι → ℝ) (j : ι) {B : ℝ} (hB : 0 < B)
    (hp : ∀ i, 0 < w i) (hu : ∀ i, w i ≤ B)
    (hint : ∃ n : ℕ, ∏ i, w i = (n : ℝ)) :
    1 / B ^ (Fintype.card ι - 1) ≤ w j := by
  classical
  have hone : 1 ≤ ∏ i, w i := by
    obtain ⟨n, hn⟩ := hint
    have hpos : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hp i)
    rw [hn] at hpos ⊢
    have hn' : 0 < n := Nat.cast_pos.mp hpos
    exact_mod_cast Nat.succ_le_of_lt hn'
  have hrest : ∏ i ∈ Finset.univ.erase j, w i ≤ B ^ (Fintype.card ι - 1) := by
    calc
      _ ≤ ∏ _i ∈ Finset.univ.erase j, B :=
        Finset.prod_le_prod₀ (fun i _ => (hp i).le) (fun i _ => hu i)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
  apply (div_le_iff₀ (pow_pos hB _)).mpr
  rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ j)] at hone
  exact hone.trans (mul_le_mul_of_nonneg_left hrest (hp j).le)

/-- Separation at any selected embedding for distinct parameters of equal trace.
The arithmetic hypothesis is that the norm of the residual is a natural number.
The exponent and all constants here are for squared absolute values. -/
theorem distinguished_bound (bar : E → E) (σ : ι → E →+* ℂ) (j : ι)
    (hbar : ∀ i x, σ i (bar x) = conj (σ i x)) {y a z b : E}
    (htr : ∑ i, (σ i a).re = ∑ i, (σ i b).re)
    (hne : (y, a) ≠ (z, b)) {M : ℝ} (hM : 0 < M)
    (hy : ∀ i, Complex.normSq (σ i y) ≤ M ^ 2)
    (ha : ∀ i, Complex.normSq (σ i a) ≤ M ^ 4)
    (hz : ∀ i, Complex.normSq (σ i z) ≤ M ^ 2)
    (hb : ∀ i, Complex.normSq (σ i b) ≤ M ^ 4)
    (hint : ∃ n : ℕ, ∏ i, Complex.normSq (σ i (residual bar y a z b)) = (n : ℝ)) :
    1 / ((4 * M ^ 2) ^ 2) ^ (Fintype.card ι - 1) ≤
      Complex.normSq (σ j (residual bar y a z b)) := by
  have hd : residual bar y a z b ≠ 0 := by
    intro h
    obtain ⟨rfl, rfl⟩ := (residual_eq_zero_iff bar σ j hbar htr).mp h
    exact hne rfl
  refine factor_bound (fun i => Complex.normSq (σ i (residual bar y a z b))) j
    (pow_pos (mul_pos (by norm_num) (pow_pos hM 2)) 2) ?_ ?_ hint
  · intro i
    exact Complex.normSq_pos.mpr ((map_ne_zero (σ i)).mpr hd)
  · intro i
    rw [map_residual bar (σ i) (hbar i)]
    exact residual_bound (hy i) (ha i) (hz i) (hb i)

/-- Membership in twice a subring, written additively. -/
def Twice (O : Subring E) (x : E) : Prop := ∃ u ∈ O, x = u + u

theorem Twice.mem {O : Subring E} {x : E} (hx : Twice O x) : x ∈ O := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact O.add_mem hu hu

/-- Division by two in the height formula preserves membership for even parameters. -/
theorem height_mem {bar : E → E} {O : Subring E}
    (h₂ : (2 : E) ≠ 0) (hO : ∀ x ∈ O, bar x ∈ O)
    {y a : E} (hy : Twice O y) (ha : Twice O a) : height bar y a ∈ O := by
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨v, hv, rfl⟩ := ha
  have h : height bar (u + u) (v + v) = v + u * bar (u + u) := by
    rw [height, div_eq_iff h₂]
    ring
  rw [h]
  exact O.add_mem hv (O.mul_mem hu (hO _ (O.add_mem hu hu)))

theorem residual_mem {bar : E → E} {O : Subring E}
    (h₂ : (2 : E) ≠ 0) (hO : ∀ x ∈ O, bar x ∈ O)
    {y a z b : E} (hy : Twice O y) (ha : Twice O a) (hz : Twice O z) (hb : Twice O b) :
    residual bar y a z b ∈ O :=
  O.add_mem (O.sub_mem (height_mem h₂ hO hy ha) (height_mem h₂ hO hz hb))
    (O.mul_mem (hO y hy.mem) (O.sub_mem hz.mem hy.mem))

/-- Apply the separation estimate to even points of a conjugation-stable subring.
The norm integrality hypothesis concerns the entire subring, independently of
the chosen parameters. -/
theorem order_bound (bar : E → E) (σ : ι → E →+* ℂ) (j : ι)
    (hbar : ∀ i x, σ i (bar x) = conj (σ i x))
    (O : Subring E) (hO : ∀ x ∈ O, bar x ∈ O)
    (hN : ∀ x ∈ O, ∃ n : ℕ, ∏ i, Complex.normSq (σ i x) = (n : ℝ))
    {y a z b : E} (ey : Twice O y) (ea : Twice O a) (ez : Twice O z) (eb : Twice O b)
    (htr : ∑ i, (σ i a).re = ∑ i, (σ i b).re)
    (hne : (y, a) ≠ (z, b)) {M : ℝ} (hM : 0 < M)
    (hy : ∀ i, Complex.normSq (σ i y) ≤ M ^ 2)
    (ha : ∀ i, Complex.normSq (σ i a) ≤ M ^ 4)
    (hz : ∀ i, Complex.normSq (σ i z) ≤ M ^ 2)
    (hb : ∀ i, Complex.normSq (σ i b) ≤ M ^ 4) :
    1 / ((4 * M ^ 2) ^ 2) ^ (Fintype.card ι - 1) ≤
      Complex.normSq (σ j (residual bar y a z b)) := by
  have h₂ : (2 : E) ≠ 0 := by
    apply (map_ne_zero (σ j)).mp
    rw [map_ofNat]
    exact complex_two_ne_zero
  exact distinguished_bound bar σ j hbar htr hne hM hy ha hz hb
    (hN _ (residual_mem h₂ hO ey ea ez eb))

/-- Scaled vertical residual for the graph with slope conj y / M. -/
def scaledResidual (M : ℝ) (y a z b : ℂ) : ℂ :=
  height conj y a / (M : ℂ)^2 - height conj z b / (M : ℂ)^2 +
    (conj y / (M : ℂ)) * (z / (M : ℂ) - y / (M : ℂ))

theorem scaledResidual_sq (M : ℝ) (y a z b : ℂ) :
    Complex.normSq (scaledResidual M y a z b) =
      Complex.normSq (residual conj y a z b) / M ^ 4 := by
  have h : scaledResidual M y a z b = residual conj y a z b / (M : ℂ)^2 := by
    unfold scaledResidual residual
    rw [← sub_div, ← sub_div, div_mul_div_comm, ← sq, ← add_div]
  rw [h, Complex.normSq_div, map_pow, Complex.normSq_ofReal]
  ring

/-- The scale factor is M to the power -4d in squared units. -/
theorem scaled_gap {M : ℝ} (d : ℕ) (hd : 0 < d) {y a z b : ℂ}
    (h : 1 / ((4 * M ^ 2) ^ 2) ^ (d - 1) ≤ Complex.normSq (residual conj y a z b)) :
    1 / (16 ^ (d - 1) * M ^ (4 * d)) ≤ Complex.normSq (scaledResidual M y a z b) := by
  rw [scaledResidual_sq]
  have he : 4 * (d - 1) + 4 = 4 * d := by omega
  have h' := div_le_div_of_nonneg_right h (show 0 ≤ M ^ 4 by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    exact sq_nonneg _)
  rw [div_div, show (4 * M ^ 2) ^ 2 = 16 * M ^ 4 by ring,
    mul_pow, mul_assoc (16 ^ (d - 1)), ← pow_mul, ← pow_add, he] at h'
  exact h'

#print axioms scaled_gap
#print axioms residual_re
#print axioms residual_eq_zero_iff
#print axioms residual_bound
#print axioms factor_bound
#print axioms distinguished_bound
#print axioms residual_mem
#print axioms order_bound

end Projective.CM
