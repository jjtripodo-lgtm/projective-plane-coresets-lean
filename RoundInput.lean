module
public import OneStep
public import Estimate

/-!
# Rational approximation below the terminal gap

All pairwise residual errors are bounded at once. A ball for the
rounded data pulls back to an enlarged ball on the original data.
-/

@[expose] public section
noncomputable section
namespace Projective.HighLow
open Finset Shift Cells

variable {K X : Type} [RCLike K] {r : ℝ}

theorem approx_scalar (z : K) (hr : 0 < r) :
    ∃ y : K, ScalarRat y ∧ ‖z-y‖ ≤ r := by
  have h (x : ℝ) : ∃ a : ℚ, |x-(a : ℝ)| ≤ r/2 := by
    obtain ⟨a,ha,hb⟩ := exists_rat_btwn (show x-r/2 < x+r/2 by linarith)
    exact ⟨a, abs_le.mpr ⟨by linarith,by linarith⟩⟩
  obtain ⟨a,ha⟩ := h (RCLike.re z)
  obtain ⟨b,hb⟩ := h (RCLike.im z)
  refine ⟨_,(ScalarRat.real a).add ((ScalarRat.real b).mul ScalarRat.imaginary),?_⟩
  have hI : ‖(RCLike.I : K)‖ ≤ 1 := by
    rw [RCLike.norm_I]
    split <;> simp
  conv_lhs => arg 1; lhs; rw [← RCLike.re_add_im z]
  rw [add_sub_add_comm, ← sub_mul, ← RCLike.ofReal_sub, ← RCLike.ofReal_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
  exact (add_le_add ha ((mul_le_of_le_one_right (abs_nonneg _) hI).trans hb)).trans (add_halves r).le

structure Rounded (x : X → Flag K) (d : X → K) (r : ℝ)
    (y : X → Flag K) (e : X → K) : Prop where
  rat : ∀ i, ScalarRat (y i).a ∧ ScalarRat (y i).b ∧ ScalarRat (y i).c ∧ ScalarRat (e i)
  box : ∀ i, ‖(y i).a‖ ≤ 6 ∧ ‖(y i).b‖ ≤ 6 ∧ ‖(y i).c‖ ≤ 6 ∧ ‖e i‖ ≤ 30
  close : ∀ i, ‖(x i).a - (y i).a‖ ≤ r ∧ ‖(x i).b - (y i).b‖ ≤ r ∧
    ‖(x i).c - (y i).c‖ ≤ r ∧ ‖d i - e i‖ ≤ r
  error : ∀ i j, |‖Shift.residual (x j) (d j) (x i)‖ -
    ‖Shift.residual (y j) (e j) (y i)‖| ≤ r/2

theorem rounded {ρ H : ℝ} {x : X → Flag K} {d : X → K} (h : Zoom.Family x d ρ H)
    (hH : 1 ≤ H) :
    ∃ y e, Rounded x d (ρ / H) y e := by
  let r := ρ / H
  have hr : 0 < r := div_pos h.pos (zero_lt_one.trans_le hH)
  have hr' : r ≤ 1 := (div_le_self h.pos.le hH).trans h.upper
  have hz : 0 < r/100 := by positivity
  choose a ra ha using fun i => approx_scalar (x i).a hz
  choose b rb hb using fun i => approx_scalar (x i).b hz
  choose c rc hc using fun i => approx_scalar (x i).c hz
  choose e re he using fun i => approx_scalar (d i) hz
  have hbox (z y : K) {t : ℝ} (hz : ‖z‖ ≤ t) (hy : ‖z-y‖ ≤ r/100) : ‖y‖ ≤ t+1 := by
    have hn := norm_le_norm_sub_add y z
    rw [norm_sub_rev] at hn
    linarith
  have hc' (i : X) : ‖c i‖ ≤ 6 := by
    linarith only [hbox _ _ (h.box i).2.2 (hc i)]
  refine ⟨fun i => ⟨a i,b i,c i⟩,e,fun i => ⟨ra i,rb i,rc i,re i⟩,?_,?_,?_⟩
  · intro i
    obtain ⟨h₁,h₂,h₃⟩ := h.box i
    have hd : ‖d i‖ ≤ 26 := by
      have hu := norm_le_norm_sub_add (d i) (intercept (x i))
      have ht : ‖intercept (x i)‖ ≤ 6 := by
        apply (norm_sub_le _ _).trans
        rw [norm_mul]
        linarith only [h₂,mul_le_mul h₃ h₁ (norm_nonneg _) (by norm_num)]
      linarith only [hu, h.shift i, h.upper, ht]
    exact ⟨by linarith only [hbox _ _ h₁ (ha i)], by linarith only [hbox _ _ h₂ (hb i)],
      hc' i, by linarith only [hbox _ _ hd (he i)]⟩
  · intro i
    have hu : r/100 ≤ r := by linarith
    exact ⟨(ha i).trans hu,(hb i).trans hu,(hc i).trans hu,(he i).trans hu⟩
  · intro i j
    apply (abs_norm_sub_norm_le _ _).trans
    change ‖((x i).b - (x j).c * (x i).a - d j) - (b i - c j * a i - e j)‖ ≤ r/2
    rw [sub_sub_sub_comm, sub_sub_sub_comm (x i).b, show
      (x j).c * (x i).a - c j * a i =
        ((x j).c - c j) * (x i).a + c j * ((x i).a - a i) by ring]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) (he j)).trans
    apply (add_le_add (add_le_add (hb i) (norm_add_le _ _)) le_rfl).trans
    rw [norm_mul, norm_mul]
    linarith only [hr, mul_le_mul (hc j) (h.box i).1 (norm_nonneg _) hz.le,
      mul_le_mul (hc' j) (ha i) (norm_nonneg _) (by norm_num)]

theorem PointBalls.pullback [Fintype X] {a b a' b' : X → K} {v R P C : ℝ}
    (h : PointBalls a b v P) (hv : 0 < v) (hP : 0 ≤ P) (hC : 1 ≤ C)
    (hR : R ≤ C*v) (ha : ∀ i, ‖a i - a' i‖ ≤ v) (hb : ∀ i, ‖b i - b' i‖ ≤ v) :
    PointBalls a' b' R (P * (7 * (C+1)) ^ (2 * dim K)) := by
  intro x y
  apply h.enlarged hv hP (by linarith : 1 ≤ C+1) (a := x) (b := y)
  intro i hi
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
  constructor
  · linarith only [norm_sub_le_norm_sub_add_norm_sub (a i) (a' i) x, ha i,h₁,hR]
  · linarith only [norm_sub_le_norm_sub_add_norm_sub (b i) (b' i) y, hb i,h₂,hR]

end Projective.HighLow
