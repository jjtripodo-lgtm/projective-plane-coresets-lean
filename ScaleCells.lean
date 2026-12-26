module

public import CellsBranch
public import Rich

/-!
# Scale triples and grids with half steps

Indices may be arbitrary real triples in the nonnegative cone with z ≤ x+y.
No mesh alignment is required. The factor of two in each grid step cancels
in the refinement ratio. Larger exponents give smaller widths.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells

structure Index where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y
  hz : 0 ≤ z
  admissible : z ≤ x + y

namespace Index

@[ext] theorem ext {p q : Index} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) :
    p = q := by
  cases p
  cases q
  congr

instance : PartialOrder Index where
  le p q := p.x ≤ q.x ∧ p.y ≤ q.y ∧ p.z ≤ q.z
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  le_antisymm _ _ h₁ h₂ := ext (h₁.1.antisymm h₂.1) (h₁.2.1.antisymm h₂.2.1)
    (h₁.2.2.antisymm h₂.2.2)

theorem le_def {p q : Index} :
    p ≤ q ↔ p.x ≤ q.x ∧ p.y ≤ q.y ∧ p.z ≤ q.z := Iff.rfl

def origin : Index := ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by simp⟩

theorem origin_le (p : Index) : origin ≤ p := ⟨p.hx, p.hy, p.hz⟩

def sup (p q : Index) : Index where
  x := max p.x q.x
  y := max p.y q.y
  z := max p.z q.z
  hx := p.hx.trans (le_max_left _ _)
  hy := p.hy.trans (le_max_left _ _)
  hz := p.hz.trans (le_max_left _ _)
  admissible := max_le
    (p.admissible.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (q.admissible.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem le_sup_left (p q : Index) : p ≤ sup p q :=
  ⟨_root_.le_max_left _ _, _root_.le_max_left _ _, _root_.le_max_left _ _⟩

theorem le_sup_right (p q : Index) : q ≤ sup p q :=
  ⟨_root_.le_max_right _ _, _root_.le_max_right _ _, _root_.le_max_right _ _⟩

/-- Coordinatewise minimum is only used where it is admissible. -/
def inf (p q : Index) (h : min p.z q.z ≤ min p.x q.x + min p.y q.y) : Index where
  x := min p.x q.x
  y := min p.y q.y
  z := min p.z q.z
  hx := le_min p.hx q.hx
  hy := le_min p.hy q.hy
  hz := le_min p.hz q.hz
  admissible := h

theorem inf_le_left (p q : Index) (h : min p.z q.z ≤ min p.x q.x + min p.y q.y) :
    inf p q h ≤ p := ⟨min_le_left _ _, min_le_left _ _, min_le_left _ _⟩

theorem inf_le_right (p q : Index) (h : min p.z q.z ≤ min p.x q.x + min p.y q.y) :
    inf p q h ≤ q := ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _⟩

/-- For p ≤ q, this is their distance in the sum norm. -/
def step (p q : Index) : ℝ := (q.x - p.x) + (q.y - p.y) + (q.z - p.z)

def toWidths (p : Index) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : Widths where
  u := r ^ p.x
  w := r ^ p.y
  v := r ^ p.z
  hu := Real.rpow_pos_of_pos hr _
  hw := Real.rpow_pos_of_pos hr _
  shear := by
    rw [← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 p.admissible

def grid (p : Index) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : Widths :=
  half (p.toWidths r hr hr1)

variable {p q : Index} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)

theorem product (p : Index) (h : p.z = p.x + p.y) :
    (p.toWidths r hr hr1).v = (p.toWidths r hr hr1).u * (p.toWidths r hr hr1).w := by
  simp only [toWidths, h, Real.rpow_add hr]

theorem bounds (p : Index) (h : p.z ≤ 1) :
    (p.toWidths r hr hr1).u ≤ 1 ∧ (p.toWidths r hr hr1).w ≤ 1 ∧
      r ≤ (p.toWidths r hr hr1).v := by
  refine ⟨Real.rpow_le_one hr.le hr1 p.hx, Real.rpow_le_one hr.le hr1 p.hy, ?_⟩
  simpa only [Real.rpow_one] using! Real.rpow_le_rpow_of_exponent_ge hr hr1 h

theorem refines (hpq : p ≤ q) : Refines (q.grid r hr hr1) (p.grid r hr hr1) := by
  rw [le_def] at hpq
  have h (u v : ℝ) (huv : u ≤ v) : r ^ v / 2 ≤ r ^ u / 2 :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr hr1 huv) (by norm_num)
  exact ⟨h _ _ hpq.1, h _ _ hpq.2.1, h _ _ hpq.2.2⟩

include hr hr1 in
private theorem rpow_max (x y : ℝ) :
    r ^ max x y = min (r ^ x) (r ^ y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (Real.rpow_le_rpow_of_exponent_ge hr hr1 h)]
  · rw [max_eq_left h, min_eq_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 h)]

theorem grid_sup (p q : Index) :
    (sup p q).grid r hr hr1 = join (p.grid r hr hr1) (q.grid r hr hr1) := by
  simp only [grid, half, toWidths, sup, join, rpow_max hr hr1,
    min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact logarithmic refinement ratio for the half-step grids. -/
theorem log_ratio (p q : Index) :
    Real.log (ratio (p.grid r hr hr1) (q.grid r hr hr1)) = step p q * Real.log (1 / r) := by
  simp only [ratio, grid, half, toWidths, div_div_div_cancel_right₀
    (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_sub hr, ← Real.rpow_add hr]
  rw [Real.log_rpow hr, one_div, Real.log_inv, step]
  ring

end Index

end Projective.Cells
