module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Local packing from paired Taylor inequalities

Use n horizontal coordinates and one vertical coordinate. The normalized
Taylor margin μ already absorbs the constant from the vertical derivative.
P bounds the squared lengths of the horizontal gradients. The small cell
condition only restricts the vertical displacement d, by 4 C |d| ≤ 1.
-/

@[expose] public section
noncomputable section

namespace Projective.Packing

variable {n : ℕ}

def sqLen (u : Fin n → ℝ) : ℝ := ∑ k, (u k) ^ 2

def dot (u v : Fin n → ℝ) : ℝ := ∑ k, u k * v k

def image (B : ℝ) (y p : Fin n → ℝ) : Fin n → ℝ := fun k => B * y k - p k

theorem sqLen_nonneg (u : Fin n → ℝ) : 0 ≤ sqLen u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dot_bound {u : Fin n → ℝ} (v : Fin n → ℝ) {P : ℝ} (hu : sqLen u ≤ P) :
    (dot u v) ^ 2 ≤ P * sqLen v :=
  (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v).trans
    (mul_le_mul_of_nonneg_right hu (sqLen_nonneg v))

/-- Select the Taylor inequality that bounds the absolute vertical difference
from above. The estimate 4 d a ≤ d² + 4 a² absorbs the gradient term. -/
theorem absorb {d a q C μ P : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) (hm : 0 ≤ μ)
    (hsmall : 4 * C * d ≤ 1) (ha : a ^ 2 ≤ P * q)
    (h : μ - C * (q + d ^ 2) ≤ -d + a) :
    d ^ 2 ≤ (2 * P + 1) * q := by
  have h₁ := mul_le_mul_of_nonneg_left h hd
  have h₂ := mul_le_mul_of_nonneg_right hsmall (add_nonneg hq (sq_nonneg d))
  linarith only [h₁, h₂, mul_nonneg hm hd, ha, hq, sq_nonneg (d - 2 * a)]

/-- Either sign of d is allowed. The two gradients are oriented in the same
vertical direction and the horizontal increment u goes from the first site
to the second. -/
theorem vertical_bound {p p' u : Fin n → ℝ} {d C μ P : ℝ}
    (hm : 0 ≤ μ) (hc : 0 ≤ C) (hsmall : 4 * C * |d| ≤ 1)
    (hp : sqLen p ≤ P) (hp' : sqLen p' ≤ P)
    (hf : μ - C * (sqLen u + d ^ 2) ≤ d + dot p u)
    (hr : μ - C * (sqLen u + d ^ 2) ≤ -d - dot p' u) :
    d ^ 2 ≤ (2 * P + 1) * sqLen u := by
  have hc4 : 0 ≤ 4 * C := by linarith
  rcases le_total 0 d with hd | hd
  · apply absorb (a := -dot p' u) hd (sqLen_nonneg u) hm
      ((mul_le_mul_of_nonneg_left (le_abs_self d) hc4).trans hsmall)
    · rw [neg_sq]
      exact dot_bound u hp'
    · exact hr
  · have h := absorb (d := -d) (a := dot p u) (neg_nonneg.mpr hd) (sqLen_nonneg u) hm
      ((mul_le_mul_of_nonneg_left (neg_le_abs d) hc4).trans hsmall) (dot_bound u hp)
      (by simpa only [neg_sq, neg_neg] using hf)
    simpa only [neg_sq] using h

/-- Sum the squares of the coordinates of w - 2u. -/
theorem complete_square (w u : Fin n → ℝ) :
    4 * dot w u - 4 * sqLen u ≤ sqLen w := by
  unfold sqLen dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  linarith only [sq_nonneg (w k - 2 * u k)]

theorem image_dot (B : ℝ) (y y' p p' : Fin n → ℝ) :
    dot (image B y' p' - image B y p) (y' - y) =
      B * sqLen (y' - y) + dot p (y' - y) - dot p' (y' - y) := by
  unfold sqLen dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.sub_apply, image]
  ring

/-- Explicit separation in the horizontal dimension. -/
theorem separation {y y' p p' : Fin n → ℝ} {d C μ P B : ℝ}
    (hm : 0 ≤ μ) (hc : 0 ≤ C) (hsmall : 4 * C * |d| ≤ 1)
    (hp : sqLen p ≤ P) (hp' : sqLen p' ≤ P)
    (hf : μ - C * (sqLen (y' - y) + d ^ 2) ≤ d + dot p (y' - y))
    (hr : μ - C * (sqLen (y' - y) + d ^ 2) ≤ -d - dot p' (y' - y))
    (hB : 1 + 2 * C * (2 * P + 2) ≤ B) :
    8 * μ ≤ sqLen (image B y' p' - image B y p) := by
  have hv := vertical_bound hm hc hsmall hp hp' hf hr
  have h₁ := mul_le_mul_of_nonneg_left hv hc
  have h₂ := mul_le_mul_of_nonneg_right hB (sqLen_nonneg (y' - y))
  have h₃ := complete_square (image B y' p' - image B y p) (y' - y)
  rw [image_dot] at h₃
  linarith only [hf, hr, h₁, h₂, h₃]

/-- Two coordinates assigned to the same grid interval differ by at most the mesh. -/
theorem same_cell {x y R δ : ℝ} (hδ : 0 < δ) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (he : ⌊(x + R) / δ⌋₊ = ⌊(y + R) / δ⌋₊) :
    (x - y) ^ 2 ≤ δ ^ 2 := by
  have hx₀ : 0 ≤ (x + R) / δ := div_nonneg (by linarith [(abs_le.mp hx).1]) hδ.le
  have hy₀ : 0 ≤ (y + R) / δ := div_nonneg (by linarith [(abs_le.mp hy).1]) hδ.le
  have hx₁ := (le_div_iff₀ hδ).mp (Nat.floor_le hx₀)
  have hy₁ := (le_div_iff₀ hδ).mp (Nat.floor_le hy₀)
  have hx₂ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x + R) / δ))
  have hy₂ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((y + R) / δ))
  rw [he] at hx₁ hx₂
  have h₁ : 0 ≤ δ - (x - y) := by linarith only [hx₂, hy₁]
  have h₂ : 0 ≤ δ + (x - y) := by linarith only [hy₂, hx₁]
  linarith only [mul_nonneg h₁ h₂]

/-- Count an arbitrary finite separated family in a cube by distinct grid labels. -/
theorem grid_count {ι : Type*} [Fintype ι] (w : ι → Fin n → ℝ) {R δ μ : ℝ}
    (hδ : 0 < δ) (hsmall : n * δ ^ 2 < 8 * μ)
    (hw : ∀ i k, |w i k| ≤ R)
    (hsep : ∀ i j, i ≠ j → 8 * μ ≤ sqLen (w j - w i)) :
    Fintype.card ι ≤ (⌊2 * R / δ⌋₊ + 1) ^ n := by
  let label : ι → Fin n → Fin (⌊2 * R / δ⌋₊ + 1) :=
    fun i k => ⟨⌊(w i k + R) / δ⌋₊, by
      apply Nat.lt_succ_of_le
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hw i k)).2]) hδ.le⟩
  have hinj : Function.Injective label := by
    intro i j hij
    by_contra hne
    have hle : sqLen (w j - w i) ≤ n * δ ^ 2 := by
      calc
        _ ≤ ∑ _k : Fin n, δ ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          exact same_cell hδ (hw j k) (hw i k)
            (congrArg Fin.val (congrFun hij.symm k))
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (not_lt_of_ge ((hsep i j hne).trans hle)) hsmall
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective label hinj

theorem image_bound {B R P : ℝ} {y p : Fin n → ℝ}
    (hy : ∀ k, |y k| ≤ R) (hp : sqLen p ≤ P) (k : Fin n) :
    |image B y p k| ≤ |B| * R + √P := by
  have hpk : (p k) ^ 2 ≤ sqLen p :=
    Finset.single_le_sum (f := fun i => (p i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  have h₁ : |p k| ≤ √P := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hpk.trans hp)
  have h₂ : |B * y k| ≤ |B| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add h₂ h₁)

/-- A local finite bound from the normalized Taylor inequalities. In ambient
dimension n+1 the power of the inverse square root of the margin is n. -/
theorem local_count {ι : Type*} [Fintype ι]
    (y p : ι → Fin n → ℝ) (v : ι → ℝ) {R C P μ B : ℝ}
    (hm : 0 < μ) (hc : 0 ≤ C)
    (hy : ∀ i k, |y i k| ≤ R) (hp : ∀ i, sqLen (p i) ≤ P)
    (hsmall : ∀ i j, i ≠ j → 4 * C * |v j - v i| ≤ 1)
    (htay : ∀ i j, i ≠ j →
      μ - C * (sqLen (y j - y i) + (v j - v i) ^ 2) ≤
        v j - v i + dot (p i) (y j - y i))
    (hB : 1 + 2 * C * (2 * P + 2) ≤ B) :
    Fintype.card ι ≤
      (⌊2 * (|B| * R + √P) / √(μ / (n + 1 : ℝ))⌋₊ + 1) ^ n := by
  have hn : 0 < (n + 1 : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ := div_pos hm hn
  apply grid_count (fun i => image B (y i) (p i)) (μ := μ) (Real.sqrt_pos.mpr hδ)
  · rw [Real.sq_sqrt hδ.le, ← mul_div_assoc, div_lt_iff₀ hn]
    linarith only [hm, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm.le]
  · intro i
    exact image_bound (hy i) (hp i)
  · intro i j hij
    apply separation hm.le hc (hsmall i j hij) (hp i) (hp j) (htay i j hij) _ hB
    have hs : sqLen (y i - y j) = sqLen (y j - y i) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Pi.sub_apply]
      ring
    have hd : dot (p j) (y i - y j) = -dot (p j) (y j - y i) := by
      unfold dot
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Pi.sub_apply]
      ring
    have hr := htay j i hij.symm
    rw [hs, hd] at hr
    linarith only [hr]

#print axioms vertical_bound
#print axioms separation
#print axioms grid_count
#print axioms local_count

end Projective.Packing
