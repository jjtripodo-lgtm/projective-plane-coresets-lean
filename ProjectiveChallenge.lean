module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Projective query coresets

For an arbitrary logarithmic exponent p and either scalar field, the separated
flag exponent is equivalent to the exponent for projective farthest queries,
for minimum absolute overlaps, and (after division by two) for squared
overlaps queried only at a zero. For all squared-overlap queries one sufficient
input alongside the flag estimate is a uniform estimate in each band of positive own amplitudes.

These comparisons determine precisely what is needed to obtain the exponents.
The final seven targets give both incidence estimates and the three
unconditional sharp conclusions for the two fields.
-/

@[expose] public section
noncomputable section
namespace Projective

/-- Unit representatives. All query costs below are invariant under scalar phase. -/
abbrev Site (K : Type*) [RCLike K] := {v : Fin 3 → K // ∑ i, ‖v i‖ ^ 2 = (1 : ℝ)}

variable {K : Type*} [RCLike K]

def amp (x s : Site K) : ℝ := ‖∑ i, star (x.val i) * s.val i‖
def far (x s : Site K) : ℝ := -Real.arccos (amp x s)
def born (x s : Site K) : ℝ := amp x s ^ 2

/-- All costs are minimized, so the distance has a minus sign. -/
def Keeps {Q S : Type*} (cost : Q → S → ℝ) (V T : Finset S) (ε : ℝ) : Prop :=
  T ⊆ V ∧ T.Nonempty ∧ ∀ x, ∀ s ∈ V, ∃ t ∈ T, cost x t ≤ cost x s + ε

def KeepsZero (V T : Finset (Site K)) (ε : ℝ) : Prop :=
  T ⊆ V ∧ T.Nonempty ∧ ∀ x, (∃ s ∈ V, amp x s = 0) → ∃ t ∈ T, born x t ≤ ε

/-- The two power inequalities are equivalent to the logarithmic exponent.
The hard input may depend on tolerance, but the upper bound is uniform in V. -/
def Sharp {S : Type*} (keeps : Finset S → Finset S → ℝ → Prop) (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ V : Finset S, V.Nonempty →
      ∃ T, keeps V T ε ∧ (T.card : ℝ) ≤ (1 / ε) ^ (p + η)) ∧
    (∃ V : Finset S, V.Nonempty ∧ ∀ T, keeps V T ε → (1 / ε) ^ (p - η) ≤ (T.card : ℝ))

end Projective

namespace Projective
abbrev Point (K : Type*) [RCLike K] := {z : K × K // ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1}

/-- Phase chosen so that the constant coefficient is nonnegative real. -/
structure Line (K : Type*) [RCLike K] where
  A : K
  B : K
  t : ℝ
  unit : ‖A‖ ^ 2 + ‖B‖ ^ 2 = (1 : ℝ)
  offset : 0 ≤ t

/-- Subtracting the same number from all costs of a query preserves all
retained-subset inequalities. The unit normal gives Euclidean distances. -/
def affine {K : Type*} [RCLike K] (L : Line K) (z : Point K) : ℝ :=
  ‖L.A * z.val.1 + L.B * z.val.2 + (L.t : K)‖ - L.t


namespace Shift
variable {K : Type*} [RCLike K] {ι : Type*}

structure NormalFlag (K : Type*) where
  x : K
  y : K
  A : K
  B : K

def evaluate (p q : NormalFlag K) : K :=
  p.A * (q.x - p.x) + p.B * (q.y - p.y)

/-- Normalized equations make the absolute residual equal the Euclidean
point-to-line distance. The unit box uses the two coordinate norms. -/
structure UnitFamily (z : ι → NormalFlag K) (δ : ℝ) : Prop where
  unit : ∀ i, ‖(z i).A‖ ^ 2 + ‖(z i).B‖ ^ 2 = 1
  box : ∀ i, ‖(z i).x‖ ≤ 1 ∧ ‖(z i).y‖ ≤ 1
  gap : ∀ i j, i ≠ j → δ < ‖evaluate (z i) (z j)‖

end Shift

def Lower {S : Type*} (keeps : Finset S → Finset S → ℝ → Prop) (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ V : Finset S, V.Nonempty ∧ ∀ T, keeps V T ε → (1 / ε) ^ (p - η) ≤ (T.card : ℝ)

def FlagUpper (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (n : ℕ) (z : Fin n → Shift.NormalFlag K), Shift.UnitFamily z δ →
      (n : ℝ) ≤ (1 / δ) ^ (p + η)

def FlagLower (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∃ (n : ℕ) (z : Fin n → Shift.NormalFlag K), Shift.UnitFamily z δ ∧
      (1 / δ) ^ (p - η) ≤ (n : ℝ)

section
variable {K : Type*} [RCLike K] {p : ℝ}
def FlagExponent (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  FlagUpper K p ∧ FlagLower K p

end

def PositiveBandBound (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧
    ∀ d : ℝ, 0 < d → d < d₀ → ∀ r : ℝ, d ≤ r → r ≤ 1 →
    ∀ A : Finset (Site K), ∀ f : Site K → Site K,
      (∀ i ∈ A, r ≤ amp i (f i) ∧ amp i (f i) < 2 * r) →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → born i (f i) + d ^ 2 < born i (f j)) →
        (A.card : ℝ) ≤ C * (1 / d) ^ (p + ζ)

variable {K : Type*} [RCLike K] {p : ℝ}
theorem flags_iff_farthest (K : Type*) [RCLike K] (p : ℝ) :
    FlagExponent K p ↔ Sharp (Keeps (@far K _)) p := by
  sorry

theorem flags_iff_amplitude (K : Type*) [RCLike K] (p : ℝ) :
    FlagExponent K p ↔ Sharp (Keeps (@amp K _)) p := by
  sorry

theorem flags_iff_zero (K : Type*) [RCLike K] (p : ℝ) :
    FlagExponent K p ↔ Sharp (@KeepsZero K _) (p / 2) := by
  sorry

theorem affine_of_flags (K : Type*) [RCLike K] (p : ℝ) :
    FlagExponent K p → Sharp (Keeps (@affine K _)) p := by
  sorry

theorem flags_bands_iff_probability (K : Type*) [RCLike K] (p : ℝ) :
    FlagExponent K p ∧ PositiveBandBound K p ↔
      Sharp (@KeepsZero K _) (p / 2) ∧ Sharp (Keeps (@born K _)) (p / 2) := by
  sorry

theorem complex_flags_lower : FlagLower ℂ 3 := by
  sorry

theorem complex_catalogue_lower :
    Lower (Keeps (@far ℂ _)) 3 ∧ Lower (Keeps (@amp ℂ _)) 3 ∧
    Lower (Keeps (@affine ℂ _)) 3 ∧ Lower (@KeepsZero ℂ _) (3 / 2) ∧
    Lower (Keeps (@born ℂ _)) (3 / 2) := by
  sorry

end Projective

namespace Projective

/-- Theorem 1, for one field with proposed exponent p. -/
def Queries (K : Type*) [RCLike K] (p : ℝ) : Prop :=
  Sharp (Keeps (@far K _)) p ∧ Sharp (Keeps (@amp K _)) p ∧ Sharp (Keeps (@affine K _)) p

/-- Theorem 7, for one field with proposed probability exponent q. -/
def Probability (K : Type*) [RCLike K] (q : ℝ) : Prop :=
  Sharp (@KeepsZero K _) q ∧ Sharp (Keeps (@born K _)) q

def Theorem1 : Prop := Queries ℝ (3 / ((2 : ℕ) : ℝ)) ∧ Queries ℂ 3

def Theorem2 : Prop := FlagExponent ℝ (3 / ((2 : ℕ) : ℝ)) ∧ FlagExponent ℂ 3

def Theorem7 : Prop := Probability ℝ (3 / 4) ∧ Probability ℂ (3 / ((2 : ℕ) : ℝ))

theorem real_flags_lower : FlagLower ℝ (3 / 2) := by
  sorry

theorem real_catalogue_lower :
    Lower (Keeps (@far ℝ _)) (3 / 2) ∧ Lower (Keeps (@amp ℝ _)) (3 / 2) ∧
    Lower (Keeps (@affine ℝ _)) (3 / 2) ∧ Lower (@KeepsZero ℝ _) (3 / 4) ∧
    Lower (Keeps (@born ℝ _)) (3 / 4) := by
  sorry

theorem projective_equivalence : Theorem1 ↔ Theorem2 := by
  sorry

theorem flags_reduction :
    Theorem2 ↔ FlagUpper ℝ (3 / 2) ∧ FlagUpper ℂ 3 := by
  sorry

theorem probability_reduction : Theorem7 ↔
    Theorem2 ∧ PositiveBandBound ℝ (3 / 2) ∧ PositiveBandBound ℂ 3 := by
  sorry

end Projective

namespace Projective

def Upper {S : Type*} (keeps : Finset S → Finset S → ℝ → Prop) (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ V : Finset S, V.Nonempty →
      ∃ T, keeps V T ε ∧ (T.card : ℝ) ≤ (1 / ε) ^ (p + η)

def UpperBounds (K : Type) [RCLike K] (p : ℝ) : Prop :=
  FlagUpper K p ∧ Upper (Keeps (@far K _)) p ∧ Upper (Keeps (@amp K _)) p ∧
  Upper (Keeps (@affine K _)) p ∧ Upper (@KeepsZero K _) (p/((2 : ℕ) : ℝ)) ∧
  Upper (Keeps (@born K _)) (p/((2 : ℕ) : ℝ))

namespace Shift

structure Flag (K : Type*) where
  a : K
  b : K
  c : K

variable {K : Type*} [RCLike K] {ι : Type*}

def intercept (p : Flag K) : K := p.b - p.c * p.a

/-- The residual of the point of q on a line with slope p.c and intercept d. -/
def residual (p : Flag K) (d : K) (q : Flag K) : K := q.b - p.c * q.a - d

def InBox (o : Flag K) (u w r : ℝ) (p : Flag K) : Prop :=
  ‖p.a - o.a‖ ≤ u ∧ ‖p.c - o.c‖ ≤ w ∧ ‖residual o (intercept o) p‖ ≤ r

/-- Count every index, including repeated flags. -/
def occupants [Fintype ι] (x : ι → Flag K) (o : Flag K) (u w r : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => InBox o u w r (x i))

end Shift

namespace Shift

variable {K : Type} [RCLike K]

def Close (r : ℝ) (p q : Flag K) : Prop :=
  ‖q.a - p.a‖ ≤ 1 ∧ ‖q.c - p.c‖ ≤ 1 ∧
    ‖residual p (intercept p) q‖ ≤ r / ((4 : ℕ) : ℝ) ∧ ‖residual q (intercept q) p‖ ≤ r / ((4 : ℕ) : ℝ)

end Shift

open Shift

def Incidence (K : Type) [RCLike K] (p : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧
    ∀ r J : ℝ, 0 < r → r ≤ 1 → 0 < J →
    ∀ (ι : Type) [Fintype ι] (x : ι → Flag K) (d : ι → K),
    (∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 5) →
    (∀ i, ‖d i - intercept (x i)‖ ≤ 20 * r) →
    (∀ i j, r ≤ ‖residual (x i) (d i) (x j)‖) →
    (∀ (o : Flag K) (u w : ℝ), 0 < u → 0 < w → u ≤ 1 → w ≤ 1 → u * w = r →
      ((occupants x o u w r).card : ℝ) ≤ J) →
    (Fintype.card ι : ℝ) ≤ C * J * (1 / r) ^ (p + ζ)

def SparseUpper (K : Type) [RCLike K] (p : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∀ (ι : Type) [Fintype ι] (x : ι → Flag K) (d : ι → K),
    (∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ ((5 : ℕ) : ℝ)) →
    (∀ i, ‖d i - intercept (x i)‖ ≤ ((20 : ℕ) : ℝ) * r) →
    (∀ i j, r ≤ ‖residual (x i) (d i) (x j)‖) →
    (∀ i j, i ≠ j → ¬Close r (x i) (x j)) →
    (Fintype.card ι : ℝ) ≤ C * (1 / r) ^ (p + ζ)

namespace Mesh

variable {K : Type} [RCLike K]

/-- A bounded lattice of mesh 1/N in either field. -/
def Grid (N : ℕ) (z : K) : Prop :=
  ∃ m n : ℤ, |m| ≤ 30 * (N : ℤ) ∧ |n| ≤ 30 * (N : ℤ) ∧
    z = (((m : ℝ) / N : ℝ) : K) + (((n : ℝ) / N : ℝ) : K) * RCLike.I

def Collision (N : ℕ) (p q : Flag K) : Prop :=
  ‖q.a - p.a‖ ≤ 1/((2 : ℕ) : ℝ) ∧ ‖q.c - p.c‖ ≤ 1/((2 : ℕ) : ℝ) ∧
  ‖Shift.residual p (intercept p) q‖ ≤ 1/(N : ℝ) ∧
  ‖Shift.residual q (intercept q) p‖ ≤ 1/(N : ℝ)

/-- Finite inputs at each integer N. The test intercepts must avoid even
their own paired points. All numerical constants are fixed. -/
def LatticeUpper (K : Type) [RCLike K] (p : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ (ι : Type) [Fintype ι] (x : ι → Flag K) (d : ι → K),
    (∀ i, Grid N (x i).a ∧ Grid N (x i).b ∧ Grid N (x i).c ∧ Grid N (d i)) →
    (∀ i, ‖d i - intercept (x i)‖ ≤ 5000 / (N : ℝ)) →
    (∀ i j, 1 / (N : ℝ) ≤ ‖Shift.residual (x i) (d i) (x j)‖) →
    (∀ i j, i ≠ j → ¬Collision N (x i) (x j)) →
    (Fintype.card ι : ℝ) ≤ C * (N : ℝ) ^ (p + ζ)

end Mesh

open Mesh

theorem real_upper_bounds : UpperBounds ℝ 2 := by
  sorry

theorem complex_upper_bounds : UpperBounds ℂ 4 := by
  sorry

theorem from_incidence (hr : Incidence ℝ (3 / 2)) (hc : Incidence ℂ 3) :
    Theorem1 ∧ Theorem2 ∧ Theorem7 := by
  sorry

theorem from_sparse (hr : SparseUpper ℝ (3 / 2)) (hc : SparseUpper ℂ 3) :
    Theorem1 ∧ Theorem2 ∧ Theorem7 := by
  sorry

theorem from_lattice (hr : LatticeUpper ℝ (3 / 2)) (hc : LatticeUpper ℂ 3) :
    Theorem1 ∧ Theorem2 ∧ Theorem7 := by
  sorry

theorem real_incidence : Incidence ℝ (3 / 2) := by
  sorry

theorem complex_incidence : Incidence ℂ 3 := by
  sorry

theorem theorem1 : Theorem1 := by
  sorry

theorem theorem2 : Theorem2 := by
  sorry

theorem theorem7 : Theorem7 := by
  sorry

/-- The full two-radius bound, including arbitrary fixed coordinate and residual bounds. -/
def WideIncidence (K : Type) [RCLike K] (p : ℝ) : Prop :=
  ∀ A c₀ C₀ : ℝ, 0 < A → 0 < c₀ → 0 < C₀ →
    ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧
    ∀ r J : ℝ, 0 < r → r ≤ 1 → 0 < J →
    ∀ (ι : Type) [Fintype ι] (x : ι → Flag K) (d : ι → K),
    (∀ i, ‖(x i).a‖ ≤ A ∧ ‖(x i).b‖ ≤ A ∧ ‖(x i).c‖ ≤ A) →
    (∀ i, ‖d i - intercept (x i)‖ ≤ C₀ * r) →
    (∀ i j, c₀ * r ≤ ‖Shift.residual (x i) (d i) (x j)‖) →
    (∀ (o : Flag K) (u w : ℝ), 0 < u → 0 < w → u ≤ 1 → w ≤ 1 → u * w = r →
      ((occupants x o u w r).card : ℝ) ≤ J) →
    (Fintype.card ι : ℝ) ≤ C * J * (1 / r) ^ (p + ζ)

theorem real_two_radii : WideIncidence ℝ (3 / 2) := by
  sorry

theorem complex_two_radii : WideIncidence ℂ 3 := by
  sorry

end Projective
