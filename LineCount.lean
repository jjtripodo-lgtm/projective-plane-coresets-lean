module

public import GridMeasures

@[expose] public section
noncomputable section
namespace Projective.HighLow

open Finset
open scoped Classical

variable {K : Type} [RCLike K]
variable {S : Finset (K × K)} {h : ℕ} {M r D T : ℝ}
  {a b a' b' u v : K} {φ : K → ℝ}
variable {B A : ℝ}
variable {ι σ : Type} [Fintype σ]
variable {x y : ι → K} {w : σ → ℝ} {e : ι → σ → K} {i j : ι}
variable [Fintype ι]
variable {C : ℝ}
variable {s : ℕ}
variable {c d : ι → K} {μ : ι → S → ℝ} {R W Y : ℝ}
variable {N : ℝ}

/-! ## One common truncation for a separated additive grid -/

/-- A bounded truncation of a separated additive subgroup is finite. -/
theorem finite_lattice_ball (Λ : AddSubgroup K) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ Λ, z ≠ 0 → δ ≤ ‖z‖) (Q : ℝ) :
    {z : K | z ∈ Λ ∧ ‖z‖ ≤ Q}.Finite := by
  have hd : 0 < δ / 5 := by positivity
  refine Set.Finite.of_injOn (f := Cells.tag (δ / 5)) ?_ ?_
    (Cells.tags (δ / 5) Q (0 : K)).finite_toSet
  · intro z hz
    exact Cells.mem_tags hd (by rw [sub_zero]; exact hz.2)
  · intro z hz z' hz' he
    by_contra hn
    have h₁ := Cells.corner_error hd z
    have h₂ := Cells.corner_error hd z'
    rw [he] at h₁
    have h₃ := hsep (z - z') (Λ.sub_mem hz.1 hz'.1) (sub_ne_zero.mpr hn)
    have h₄ := norm_sub_le (z - (Cells.corner (δ / 5) (Cells.tag (δ / 5) z') : K))
      (z' - (Cells.corner (δ / 5) (Cells.tag (δ / 5) z') : K))
    rw [sub_sub_sub_cancel_right] at h₄
    linarith only [hδ, h₁, h₂, h₃, h₄]

/-- No prescribed dependence of the truncation radius on the mesh is needed. -/
structure Truncation (Λ : AddSubgroup K) (Q : ℝ) (S : Finset (K × K)) : Prop where
  mem : ∀ z : K × K, z ∈ S ↔ (z.1 ∈ Λ ∧ ‖z.1‖ ≤ Q) ∧ (z.2 ∈ Λ ∧ ‖z.2‖ ≤ Q)

theorem exists_line_grid (Λ : AddSubgroup K) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ Λ, z ≠ 0 → δ ≤ ‖z‖) (Q : ℝ) :
    ∃ S : Finset (K × K), Truncation Λ Q S ∧
      ∀ r, δ ≤ r → r ≤ 1 → LineGrid S (Cells.dim K) (13 / δ) r := by
  let hf := finite_lattice_ball Λ hδ hsep Q
  let U := hf.toFinset
  have hm (z : K) : z ∈ U ↔ z ∈ Λ ∧ ‖z‖ ≤ Q := hf.mem_toFinset
  refine ⟨U ×ˢ U, ⟨fun z => by rw [mem_product, hm, hm]⟩, ?_⟩
  intro r hr hr'
  have hg : GridCount U (Cells.dim K) (13 / δ) r := by
    apply GridCount.of_separated hδ hr
    intro z hz z' hz' hn
    exact hsep _ (Λ.sub_mem ((hm _).mp hz).1 ((hm _).mp hz').1) (sub_ne_zero.mpr hn)
  exact ⟨by positivity, hδ.trans_le hr, hr', U, U, Subset.rfl, hg, hg⟩

variable {Λ : AddSubgroup K} {Q : ℝ}

/-- A line of bounded slope meeting one bounded point at a bounded
residual also has a bounded intercept. -/
private theorem intercept_bound {z : K × K} (ht : 1 ≤ T) (ha : ‖a‖ ≤ T) (hb : ‖b‖ ≤ T)
    (hs : ‖z.1‖ ≤ 3 * T) (he : ‖evalAt a b z‖ ≤ 2 * T) :
    ‖z.2‖ ≤ 4 * T + 4 * T ^ 2 := by
  have hp := zero_lt_one.trans_le ht
  have h₁ : ‖z.1 * a‖ ≤ 3 * T * T := by
    rw [norm_mul]
    exact mul_le_mul hs ha (norm_nonneg _) (by positivity)
  have h₂ := norm_sub_le (b - z.1 * a) (evalAt a b z)
  rw [show b - z.1 * a - evalAt a b z = z.2 by unfold evalAt; abel] at h₂
  linarith only [hp, he, hb, h₁, h₂, norm_sub_le b (z.1 * a), sq_nonneg T]

/-- A compact box contains both the forward and the backward translated
supports once the two scalar translation components lie in the subgroup. -/
theorem Truncation.covers (L : Truncation Λ Q S) (P : CutoffAt φ D T r B)
    (hr : 0 < r) (hr' : r ≤ 1) (hQ : 4 * T + 4 * T ^ 2 ≤ Q)
    (ha : ‖a‖ ≤ T) (hb : ‖b‖ ≤ T) (ht : r ≤ ‖a - a'‖)
    (hu : ‖u‖ ≤ T * r) (hv : ‖v‖ ≤ T * r)
    (hw : slopeShift a a' u v ∈ Λ) (hq : interceptShift a a' u v ∈ Λ) :
    Covers S φ D a b a' b' u v := by
  have hp := hr.trans_le ht
  have hne := sub_ne_zero.mp (norm_pos_iff.mp hp)
  have hT := P.pos
  have htr : T * r ≤ T := mul_le_of_le_one_right hT.le hr'
  have hbig : 3 * T ≤ Q := by linarith only [hT, hQ, sq_nonneg T]
  have hs : ‖slopeShift a a' u v‖ ≤ 2 * T := by
    rw [slopeShift_norm, div_le_iff₀ hp]
    linarith only [norm_sub_le u v, hu, hv, mul_le_mul_of_nonneg_left ht hT.le]
  constructor
  · intro z hz hn
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hn
    have h₃ := P.supp _ (mul_ne_zero_iff.mp h₂).1
    have hc : ‖(z + moveBy a a' u v).1‖ ≤ 3 * T := by
      change ‖z.1 + slopeShift a a' u v‖ ≤ _
      linarith only [norm_add_le z.1 (slopeShift a a' u v), P.slope h₁, hs]
    have he : ‖evalAt a b (z + moveBy a a' u v)‖ ≤ 2 * T := by
      simp only [evalAt, moveBy, Prod.fst_add, Prod.snd_add,
        (translate_residuals hne b b' z.1 z.2 u v).1]
      exact h₃.trans (by linarith only [htr, hT])
    obtain ⟨hx, hy⟩ := (L.mem _).mp hz
    exact (L.mem _).mpr ⟨⟨Λ.add_mem hx.1 hw, hc.trans hbig⟩,
      Λ.add_mem hy.1 hq, (intercept_bound P.one ha hb hc he).trans hQ⟩
  · intro z hz hn
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hn
    simp only [block, sub_zero] at h₂
    have h₃ := P.supp _ (mul_ne_zero_iff.mp h₂).1
    have hc : ‖(z - moveBy a a' u v).1‖ ≤ 3 * T :=
      (P.slope h₁).trans (by linarith only [hT])
    have he : ‖evalAt a b (z - moveBy a a' u v)‖ ≤ 2 * T := by
      rw [show evalAt a b (z - moveBy a a' u v) = evalAt a b z + u by
        simp only [evalAt, moveBy, Prod.fst_sub, Prod.snd_sub, interceptShift]
        ring]
      exact (norm_add_le _ _).trans (by linarith only [h₃, hu, htr])
    obtain ⟨hx, hy⟩ := (L.mem _).mp hz
    exact (L.mem _).mpr ⟨⟨Λ.sub_mem hx.1 hw, hc.trans hbig⟩,
      Λ.sub_mem hy.1 hq, (intercept_bound P.one ha hb hc he).trans hQ⟩

/-! ## Rational data and a common denominator -/

/-- Rational coordinates in the two real projections. -/
def ScalarRat (z : K) : Prop :=
  ∃ a b : ℚ, RCLike.re z = (a : ℝ) ∧ RCLike.im z = (b : ℝ)

theorem ScalarRat.zero : ScalarRat (0 : K) := ⟨0, 0, by simp, by simp⟩

theorem ScalarRat.add {z z' : K} (h : ScalarRat z) (h' : ScalarRat z') :
    ScalarRat (z + z') := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨c, d, hc, hd⟩ := h'
  exact ⟨a + c, b + d, by simp [ha, hc], by simp [hb, hd]⟩

theorem ScalarRat.sub {z z' : K} (h : ScalarRat z) (h' : ScalarRat z') :
    ScalarRat (z - z') := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨c, d, hc, hd⟩ := h'
  exact ⟨a - c, b - d, by simp [ha, hc], by simp [hb, hd]⟩

theorem ScalarRat.mul {z z' : K} (h : ScalarRat z) (h' : ScalarRat z') :
    ScalarRat (z * z') := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨c, d, hc, hd⟩ := h'
  refine ⟨a * c - b * d, a * d + b * c, ?_, ?_⟩ <;>
    simp [RCLike.mul_re, RCLike.mul_im, ha, hb, hc, hd]

theorem ScalarRat.inv {z : K} (h : ScalarRat z) : ScalarRat z⁻¹ := by
  obtain ⟨a, b, ha, hb⟩ := h
  refine ⟨a / (a * a + b * b), -b / (a * a + b * b), ?_, ?_⟩ <;>
    simp [RCLike.inv_re, RCLike.inv_im, RCLike.normSq_apply, ha, hb]

theorem ScalarRat.div {z z' : K} (h : ScalarRat z) (h' : ScalarRat z') :
    ScalarRat (z / z') := by rw [div_eq_mul_inv]; exact h.mul h'.inv

theorem ScalarRat.real (q : ℚ) : ScalarRat (((q : ℝ) : K)) :=
  ⟨q, 0, RCLike.ofReal_re _, by simp⟩

theorem ScalarRat.imaginary : ScalarRat (RCLike.I : K) := by
  have hi := RCLike.I_im (RCLike.I : K)
  have h : RCLike.im (RCLike.I : K) * (RCLike.im (RCLike.I : K) - 1) = 0 := by
    rw [mul_sub, hi, mul_one, sub_self]
  rcases mul_eq_zero.mp h with he | he
  · exact ⟨0, 0, by simp, by simp [he]⟩
  · exact ⟨0, 1, by simp, by simp [sub_eq_zero.mp he]⟩

/-- This is the form of each coordinate of the bounded integer inputs. -/
theorem ScalarRat.mesh (a b : ℤ) (n : ℕ) :
    ScalarRat ((((a : ℝ) / n : ℝ) : K) + (((b : ℝ) / n : ℝ) : K) * RCLike.I) := by
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
    (ScalarRat.real (K := K) (a / (n : ℚ))).add
      ((ScalarRat.real (b / (n : ℚ))).mul ScalarRat.imaginary)

/-- The lattice of step 1/n in each real coordinate. -/
def scalarLattice (K : Type) [RCLike K] (n : ℕ) : AddSubgroup K where
  carrier := {z | ∃ a b : ℤ, (n : ℝ) * RCLike.re z = (a : ℝ) ∧
    (n : ℝ) * RCLike.im z = (b : ℝ)}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro z z' ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    exact ⟨a + c, b + d, by simp [mul_add, ha, hc], by simp [mul_add, hb, hd]⟩
  neg_mem' := by
    rintro z ⟨a, b, ha, hb⟩
    exact ⟨-a, -b, by simp [ha], by simp [hb]⟩

theorem scalarLattice_sep {n : ℕ} (hn : 0 < n) (z : K)
    (hz : z ∈ scalarLattice K n) (hne : z ≠ 0) : 1 / (n : ℝ) ≤ ‖z‖ := by
  obtain ⟨a, b, ha, hb⟩ := hz
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have coord (m : ℤ) (x : ℝ) (hm : (n : ℝ) * x = (m : ℝ)) (hx : |x| ≤ ‖z‖)
      (hm' : m ≠ 0) : 1 / (n : ℝ) ≤ ‖z‖ := by
    rw [div_le_iff₀ hp, mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left hx hp.le)
    rw [← abs_of_pos hp, ← abs_mul, hm, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm'
  by_cases h₁ : a = 0
  · by_cases h₂ : b = 0
    · simp only [h₁, h₂, Int.cast_zero, mul_eq_zero, hp.ne', false_or] at ha hb
      exact (hne (RCLike.ext (by simp [ha]) (by simp [hb]))).elim
    · exact coord b _ hb (RCLike.abs_im_le_norm z) h₂
  · exact coord a _ ha (RCLike.abs_re_le_norm z) h₁

theorem scalarLattice_dvd {n m : ℕ} (hd : n ∣ m) {z : K} (hz : z ∈ scalarLattice K n) :
    z ∈ scalarLattice K m := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨a, b, ha, hb⟩ := hz
  refine ⟨(k : ℤ) * a, (k : ℤ) * b, ?_, ?_⟩ <;>
    rw [Nat.cast_mul, mul_comm (n : ℝ), mul_assoc, Int.cast_mul, Int.cast_natCast]
  · rw [ha]
  · rw [hb]

theorem ScalarRat.denominator {z : K} (hz : ScalarRat z) :
    ∃ n : ℕ, 0 < n ∧ z ∈ scalarLattice K n := by
  obtain ⟨a, b, ha, hb⟩ := hz
  have hp : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have hq : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
  refine ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos,
    (b.den : ℤ) * a.num, (a.den : ℤ) * b.num, ?_, ?_⟩
  · rw [ha, Rat.cast_def, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    field_simp
  · rw [hb, Rat.cast_def, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    field_simp

/-- Finitely many rational scalars lie in the same lattice of arbitrarily
small prescribed upper bound on the step. -/
theorem common_lattice (U : Finset K) (hU : ∀ z ∈ U, ScalarRat z) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) ≤ r ∧ ∀ z ∈ U, z ∈ scalarLattice K n := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / r)
  have hm' := (one_div_pos.mpr hr).trans hm
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨m, by exact_mod_cast hm', (div_le_iff₀ hm').mpr
      (by linarith only [(div_lt_iff₀ hr).mp hm]), by simp⟩
  | @insert z U _ ih =>
    obtain ⟨n, hn, hn', hnU⟩ := ih (fun w hw => hU w (mem_insert_of_mem hw))
    obtain ⟨k, hk, hkz⟩ := (hU z (mem_insert_self _ _)).denominator
    have hnk : n ≤ n * k := Nat.le_mul_of_pos_right _ hk
    refine ⟨n * k, Nat.mul_pos hn hk, ?_, ?_⟩
    · exact (one_div_le_one_div_of_le (by exact_mod_cast hn : (0 : ℝ) < n)
        (by exact_mod_cast hnk)).trans hn'
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw'
      · exact scalarLattice_dvd (dvd_mul_left k n) hkz
      · exact scalarLattice_dvd (dvd_mul_right n k) (hnU w hw')

/-- The data set contains every horizontal point coordinate and every
residual shift at every scale. The translations need only be computed once. -/
def displacements (U : Finset K) : Finset K :=
  ((U ×ˢ U) ×ˢ (U ×ˢ U)).biUnion fun z =>
    {slopeShift z.1.1 z.1.2 z.2.1 z.2.2, interceptShift z.1.1 z.1.2 z.2.1 z.2.2}

theorem displacement_rat {U : Finset K} (hU : ∀ z ∈ U, ScalarRat z) :
    ∀ z ∈ displacements U, ScalarRat z := by
  intro z hz
  obtain ⟨⟨⟨a, a'⟩, u, v⟩, hm, hn⟩ := mem_biUnion.mp hz
  obtain ⟨ha, hu⟩ := mem_product.mp hm
  obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
  obtain ⟨hu₁, hu₂⟩ := mem_product.mp hu
  have hs : ScalarRat (slopeShift a a' u v) :=
    ((hU u hu₁).sub (hU v hu₂)).div ((hU a ha₁).sub (hU a' ha₂))
  rcases mem_insert.mp hn with rfl | hh
  · exact hs
  · rw [mem_singleton.mp hh]
    exact (hU u hu₁).sub (hs.mul (hU a ha₁))

def ContainsMoves (Λ : AddSubgroup K) (U : Finset K) : Prop :=
  ∀ a ∈ U, ∀ a' ∈ U, ∀ u ∈ insert 0 U, ∀ v ∈ insert 0 U,
    slopeShift a a' u v ∈ Λ ∧ interceptShift a a' u v ∈ Λ

/-- All finitely many scale comparisons can use a single separated lattice
and a single finite domain of summation. The bound Q is independent of n. -/
theorem exists_comparison_grid (U : Finset K) (hU : ∀ z ∈ U, ScalarRat z)
    {ρ : ℝ} (hρ : 0 < ρ) (Q : ℝ) :
    ∃ (n : ℕ) (S : Finset (K × K)), 0 < n ∧ 1 / (n : ℝ) ≤ ρ ∧
      (∀ z ∈ U, z ∈ scalarLattice K n) ∧ ContainsMoves (scalarLattice K n) U ∧
      Truncation (scalarLattice K n) Q S ∧
      ∀ r, ρ ≤ r → r ≤ 1 → LineGrid S (Cells.dim K) (13 * n) r := by
  let V := insert 0 U
  have hV : ∀ z ∈ V, ScalarRat z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact ScalarRat.zero
    · exact hU z h
  have hf : ∀ z ∈ V ∪ displacements V, ScalarRat z := by
    intro z hz
    exact (mem_union.mp hz).elim (hV z) (displacement_rat hV z)
  obtain ⟨n, hn, hn', hf'⟩ := common_lattice _ hf hρ
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨S, hS, hG⟩ := exists_line_grid (scalarLattice K n) (one_div_pos.mpr hn₀)
    (scalarLattice_sep hn) Q
  refine ⟨n, S, hn, hn', fun z hz => hf' z
    (mem_union_left _ (mem_insert_of_mem hz)), ?_, hS, ?_⟩
  · intro a ha a' ha' u hu v hv
    have hm : ((a, a'), (u, v)) ∈ (V ×ˢ V) ×ˢ (V ×ˢ V) :=
      mem_product.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem ha, mem_insert_of_mem ha'⟩,
        mem_product.mpr ⟨hu, hv⟩⟩
    exact ⟨hf' _ (mem_union_right _ (mem_biUnion.mpr
        ⟨_, hm, mem_insert_self _ _⟩)),
      hf' _ (mem_union_right _ (mem_biUnion.mpr
        ⟨_, hm, mem_insert_of_mem (mem_singleton_self _)⟩))⟩
  · intro r hr hr'
    simpa only [one_div, div_inv_eq_mul] using hG r (hn'.trans hr) hr'

omit [Fintype σ] in
theorem Truncation.pairCovers {U : Finset K} (L : Truncation Λ Q S)
    (hm : ContainsMoves Λ U) (P : CutoffAt φ D T r B)
    (hr : 0 < r) (hr' : r ≤ 1) (hQ : 4 * T + 4 * T ^ 2 ≤ Q)
    (ha : ‖a‖ ≤ T) (hb : ‖b‖ ≤ T)
    (ha₁ : a ∈ U) (ha₂ : a' ∈ U) {f g : σ → K}
    (hf : ∀ k, f k ∈ U ∧ ‖f k‖ ≤ T * r) (hg : ∀ k, g k ∈ U ∧ ‖g k‖ ≤ T * r) :
    PairCovers S φ D r a b a' b' f g := by
  intro ht k l
  have aux (u v : K) (hu : u ∈ insert 0 U) (hv : v ∈ insert 0 U)
      (hu' : ‖u‖ ≤ T * r) (hv' : ‖v‖ ≤ T * r) : Covers S φ D a b a' b' u v := by
    obtain ⟨h₁, h₂⟩ := hm a ha₁ a' ha₂ u hu v hv
    exact L.covers P hr hr' hQ ha hb ht hu' hv' h₁ h₂
  have h₀ : ‖(0 : K)‖ ≤ T * r := (norm_zero.trans_le (mul_nonneg P.pos.le hr.le))
  have h₁ : f k ∈ insert 0 U := mem_insert_of_mem (hf k).1
  have h₂ : g l ∈ insert 0 U := mem_insert_of_mem (hg l).1
  exact ⟨aux _ _ h₁ h₂ (hf k).2 (hg l).2, aux _ _ h₁ (mem_insert_self _ _) (hf k).2 h₀,
    aux _ _ (mem_insert_self _ _) h₂ h₀ (hg l).2⟩

/-! ## Uniform translates and an exact difference identity -/

def translatedWeight (O : Finset (K × K)) (S : Finset (K × K)) (c d : ι → K)
    (i : ι) (z : S) : ℝ :=
  if z.val - (c i, d i) ∈ O then 1 / (O.card : ℝ) else 0

omit [Fintype ι] in
/-- Uniformly spreading each original line over a finite list of distinct
offsets gives the density hypothesis used by the comparison. -/
theorem translated_smooth (O : Finset (K × K)) (S : Finset (K × K)) (c d : ι → K)
    (hO : ∀ z ∈ O, ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R)
    (hw : 1 / (O.card : ℝ) ≤ W) :
    SmoothLines S c d (translatedWeight O S c d) R W := by
  have hp : 0 ≤ (1 : ℝ) / O.card := by positivity
  refine ⟨?_, ?_, hp.trans hw, ?_, ?_⟩
  · intro i z
    unfold translatedWeight
    split <;> positivity
  · intro i
    let U := (univ : Finset S).filter fun z => z.val - (c i, d i) ∈ O
    have hu : U.card ≤ O.card := by
      refine card_le_card_of_injOn (fun z : S => z.val - (c i, d i))
        (fun z hz => (mem_filter.mp hz).2) ?_
      exact fun _ _ _ _ he => Subtype.ext (sub_left_inj.mp he)
    unfold translatedWeight
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hp).trans
    by_cases h : O.card = 0
    · simp [h]
    · rw [mul_one_div, div_self (by exact_mod_cast h)]
  · intro i z
    unfold translatedWeight
    split
    · exact hw
    · exact hp.trans hw
  · intro i z hn
    have hm : z.val - (c i, d i) ∈ O := by
      by_contra h'
      exact hn (ite_eq_right h')
    rw [norm_sub_rev, norm_sub_rev (d i)]
    exact hO _ hm

omit [Fintype ι] in
/-- Integrating against a translated line is a finite average over offsets.
This uses only containment of the translated support in the truncation. -/
theorem translated_sum (O : Finset (K × K)) (S : Finset (K × K)) (c d : ι → K)
    (i : ι) (hO : ∀ z ∈ O, (c i, d i) + z ∈ S) (f : K × K → ℝ) :
    ∑ z : S, translatedWeight O S c d i z * f z.val =
      (1 / (O.card : ℝ)) * ∑ o ∈ O, f ((c i, d i) + o) := by
  simp only [translatedWeight, ite_mul, zero_mul]
  rw [← sum_filter, mul_sum]
  refine sum_bij (fun z _ => z.val - (c i, d i)) (fun z hz => (mem_filter.mp hz).2)
    (fun _ _ _ _ he => Subtype.ext (sub_left_inj.mp he)) ?_ ?_
  · intro o ho
    exact ⟨⟨_, hO _ ho⟩, mem_filter.mpr ⟨mem_univ _, by simpa using ho⟩, add_sub_cancel_left _ _⟩
  · intro z _
    rw [add_sub_cancel]

/-- Combine the averaged residual subdivision with line smoothing.
The only input about the coarse expression is the finite subdivision
identity at each individual ordered pair. -/
theorem translated_change (O : Finset (K × K)) (S : Finset (K × K)) (c d x y : ι → K)
    (φ : K → ℝ) (e : ι → σ → K) (w : σ → ℝ)
    (hO : ∀ i, ∀ z ∈ O, (c i, d i) + z ∈ S)
    (F G : ι → ι → ℝ)
    (hd : ∀ i j, F i j - G i j = (1 / (O.card : ℝ)) *
      ∑ o ∈ O, weightedDiff φ x y w e i ((c j, d j) + o)) :
    (∑ i, ∑ j, F i j) - (∑ i, ∑ j, G i j) =
      response (lineDensity (translatedWeight O S c d))
        (fun i z => weightedDiff φ x y w e i z.val) := by
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, hd]
  unfold response lineDensity
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  exact (translated_sum O S c d j (hO j)
    (weightedDiff φ x y w e i)).symm

/-- The change of the full ordered-pair sum at a single dyadic step.
The signed differences are averaged over the small translations.
The conclusion has no dependence on the chosen lattice denominator. -/
theorem LineGrid.translated_comparison
    (G : LineGrid S (Cells.dim K) M r) (P : CutoffAt φ D T r (1 / r ^ Cells.dim K))
    (hw : ∀ k, 0 ≤ w k) (h₁ : ∑ k, w k = 1)
    (he : ∀ i k, ‖e i k‖ ≤ T * r)
    (hs : 2 * T < 2 ^ s * r) (hC : 0 ≤ C) (H : PointBalls x y r C)
    (hb : ∀ i, ‖x i‖ ≤ T ∧ ‖y i‖ ≤ T)
    (hc : ∀ i j, PairCovers S φ D r (x i) (y i) (x j) (y j) (e i) (e j))
    (O : Finset (K × K)) (hO : ∀ z ∈ O, ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R)
    (hW : 1 / (O.card : ℝ) ≤ (A / (M * r)) ^ (2 * Cells.dim K))
    (hN : 0 ≤ N) (H' : PointBalls c d R N)
    (hd : ∀ i, ‖c i‖ ≤ Y) (hD : (Y + R) ^ 2 + 1 ≤ D)
    (hin : ∀ i, ∀ z ∈ O, (c i, d i) + z ∈ S) (F G' : ι → ι → ℝ)
    (hdiff : ∀ i j, F i j - G' i j = (1 / (O.card : ℝ)) *
      ∑ o ∈ O, weightedDiff φ x y w e i ((c j, d j) + o)) :
    |(∑ i, ∑ j, F i j) - (∑ i, ∑ j, G' i j)| ≤
      Real.sqrt (comparisonCoeff (Cells.dim K) A D T *
        (Fintype.card ι : ℝ) ^ 2 * s * C * N / r ^ (3 * Cells.dim K)) := by
  rw [translated_change O S c d x y φ e w hin F G' hdiff]
  exact G.comparison P hw h₁ he hs hC H hb hc (translated_smooth _ _ _ _ hO hW)
    hN H' hd hD

end Projective.HighLow
