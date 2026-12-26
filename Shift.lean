module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring.Basic

/-!
# From separated flags to shifted test lines

This file proves the finite geometric reduction in the incidence argument over
both ℝ and ℂ. Counting indices keeps all multiplicities. No incidence
estimate or asymptotic bound is assumed or proved here.
-/

@[expose] public section
noncomputable section

namespace Projective.Shift

/-- The point (a,b) and the slope c of the exact line through it. -/
structure Flag (K : Type*) where
  a : K
  b : K
  c : K

variable {K : Type*} [RCLike K] {ι : Type*}

def intercept (p : Flag K) : K := p.b - p.c * p.a

/-- The residual of the point of q on a line with slope p.c and intercept d. -/
def residual (p : Flag K) (d : K) (q : Flag K) : K := q.b - p.c * q.a - d

/-- Translate in the positive real direction, also over ℂ. -/
def shifted (δ : ℝ) (p : Flag K) : K := intercept p + ((δ / 2 : ℝ) : K)

def Separated (x : ι → Flag K) (δ : ℝ) : Prop :=
  ∀ i j, i ≠ j → δ < ‖residual (x i) (intercept (x i)) (x j)‖

/-- A box with horizontal radius u, slope radius w and vertical radius r.
Its vertical coordinate is sheared by the slope of the center. -/
def InBox (o : Flag K) (u w r : ℝ) (p : Flag K) : Prop :=
  ‖p.a - o.a‖ ≤ u ∧ ‖p.c - o.c‖ ≤ w ∧ ‖residual o (intercept o) p‖ ≤ r

/-- Count every index, including repeated flags. -/
def occupants [Fintype ι] (x : ι → Flag K) (o : Flag K) (u w r : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => InBox o u w r (x i))

theorem box_residual {p q o : Flag K} {u w r : ℝ}
    (hp : InBox o u w r p) (hq : InBox o u w r q) :
    ‖residual p (intercept p) q‖ ≤ 2 * r + 2 * (u * w) := by
  have ha : ‖q.a - p.a‖ ≤ u + u := by
    rw [← sub_sub_sub_cancel_right q.a p.a o.a]
    exact (norm_sub_le _ _).trans (add_le_add hq.1 hp.1)
  have hc : ‖(p.c - o.c) * (q.a - p.a)‖ ≤ w * (u + u) := by
    rw [norm_mul]
    exact mul_le_mul hp.2.1 ha (norm_nonneg _) ((norm_nonneg _).trans hp.2.1)
  have hdiff : ‖residual o (intercept o) q - residual o (intercept o) p‖ ≤ r + r :=
    (norm_sub_le _ _).trans (add_le_add hq.2.2 hp.2.2)
  have hrew : residual p (intercept p) q =
      (residual o (intercept o) q - residual o (intercept o) p) -
        (p.c - o.c) * (q.a - p.a) := by
    unfold residual intercept
    ring
  rw [hrew]
  calc
    _ ≤ (r + r) + w * (u + u) := (norm_sub_le _ _).trans (add_le_add hdiff hc)
    _ = _ := by ring

section
variable [Fintype ι]

/-- The geometric conclusions at scale r, with constants c₀ = C₀ = 4 and J = 1.
The occupancy assertion works for every aspect ratio, without upper cutoffs. -/
structure TestData (x : ι → Flag K) (d : ι → K) (r : ℝ) : Prop where
  scale : 0 < r ∧ r < 1
  shift : ∀ i, ‖d i - intercept (x i)‖ = 4 * r
  own : ∀ i, ‖residual (x i) (d i) (x i)‖ = 4 * r
  cross : ∀ i j, i ≠ j → 4 * r < ‖residual (x i) (d i) (x j)‖
  sparse : ∀ (o : Flag K) (u w : ℝ), u * w = r → (occupants x o u w r).card ≤ 1

/-- Every test line misses every point, including its own. -/
theorem TestData.no_incidence {x : ι → Flag K} {d : ι → K} {r : ℝ}
    (h : TestData x d r) (i j : ι) : 4 * r ≤ ‖residual (x i) (d i) (x j)‖ := by
  by_cases hij : i = j
  · subst j
    exact (h.own i).symm.le
  · exact (h.cross i j hij).le

/-- Separation at δ implies all the shifted-line conditions at δ/8. -/
theorem separated_to_test {x : ι → Flag K} {δ : ℝ}
    (hδ : 0 < δ) (hsmall : δ < 8) (hsep : Separated x δ) :
    TestData x (fun i => shifted δ (x i)) (δ / 8) := by
  have hn : ‖((δ / 2 : ℝ) : K)‖ = δ / 2 :=
    RCLike.norm_of_nonneg (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [shifted, add_sub_cancel_left, hn]
    ring
  · intro i
    change ‖intercept (x i) - (intercept (x i) + ((δ / 2 : ℝ) : K))‖ = _
    rw [norm_sub_rev, add_sub_cancel_left, hn]
    ring
  · intro i j hij
    have hs := hsep i j hij
    rw [shifted, residual, ← sub_sub]
    apply lt_of_lt_of_le _ (norm_sub_norm_le _ _)
    rw [hn]
    unfold residual at hs
    linarith
  · intro o u w huw
    classical
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have hp : InBox o u w (δ / 8) (x i) := (Finset.mem_filter.mp hi).2
    have hq : InBox o u w (δ / 8) (x j) := (Finset.mem_filter.mp hj).2
    have hbox := box_residual hp hq
    rw [huw] at hbox
    linarith only [hδ, hsep i j hij, hbox]

end

/-- A point and a normal covector for a possibly vertical line through it.
The linear equation is A (X − x) + B (Y − y) = 0. -/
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

def orient (swap : Bool) (p : NormalFlag K) : NormalFlag K :=
  if swap then ⟨p.y, p.x, p.B, p.A⟩ else p

def graph (p : NormalFlag K) : Flag K := ⟨p.x, p.y, -(p.A / p.B)⟩

theorem UnitFamily.restrict_orient {z : ι → NormalFlag K} {δ : ℝ}
    (h : UnitFamily z δ) (s : Finset ι) (swap : Bool) :
    UnitFamily (fun i : s => orient swap (z i)) δ := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · cases swap
    · exact h.unit i
    · exact (add_comm _ _).trans (h.unit i)
  · cases swap
    · exact h.box i
    · exact (h.box i).symm
  · have hg := h.gap i j (fun he => hij (Subtype.ext he))
    cases swap
    · exact hg
    · simpa only [orient, ite_true, evaluate, add_comm] using hg

theorem graph_residual (p q : NormalFlag K) (hb : p.B ≠ 0) :
    p.B * residual (graph p) (intercept (graph p)) (graph q) = evaluate p q := by
  calc
    _ = (p.A / p.B * p.B) * (q.x - p.x) + p.B * (q.y - p.y) := by
      unfold residual intercept graph
      dsimp
      ring
    _ = _ := by rw [div_mul_cancel₀ _ hb]; rfl

def Bounded (x : ι → Flag K) : Prop :=
  ∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 1

theorem UnitFamily.to_graph {z : ι → NormalFlag K} {δ : ℝ}
    (h : UnitFamily z δ) (hdir : ∀ i, ‖(z i).A‖ ≤ ‖(z i).B‖) :
    Bounded (fun i => graph (z i)) ∧ Separated (fun i => graph (z i)) δ := by
  have hb (i : ι) : 0 < ‖(z i).B‖ ∧ ‖(z i).B‖ ≤ 1 := by
    constructor
    · by_contra! hle
      have ha : ‖(z i).A‖ = 0 := le_antisymm ((hdir i).trans hle) (norm_nonneg _)
      have hz : ‖(z i).B‖ = 0 := le_antisymm hle (norm_nonneg _)
      have hu := h.unit i
      rw [ha, hz] at hu
      norm_num at hu
    · nlinarith [h.unit i, sq_nonneg ‖(z i).A‖]
  constructor
  · intro i
    refine ⟨(h.box i).1, (h.box i).2, ?_⟩
    change ‖-((z i).A / (z i).B)‖ ≤ 1
    rw [norm_neg, norm_div, div_le_iff₀ (hb i).1, one_mul]
    exact hdir i
  · intro i j hij
    have hg := h.gap i j hij
    rw [← graph_residual (z i) (z j) (norm_pos_iff.mp (hb i).1), norm_mul] at hg
    exact hg.trans_le (mul_le_of_le_one_left (norm_nonneg _) (hb i).2)

variable [Fintype ι]

/-- A single choice of axes works for at least half of the indexed flags.
The choice works for the empty family and for vertical lines too. -/
theorem choose_axes (z : ι → NormalFlag K) :
    ∃ (s : Finset ι) (swap : Bool), Fintype.card ι ≤ 2 * s.card ∧
      ∀ i : s, ‖(orient swap (z i)).A‖ ≤ ‖(orient swap (z i)).B‖ := by
  classical
  let good : ι → Prop := fun i => ‖(z i).A‖ ≤ ‖(z i).B‖
  let s := Finset.univ.filter good
  let t := Finset.univ.filter (fun i => ¬good i)
  have hsum : s.card + t.card = Fintype.card ι :=
    (Finset.card_filter_add_card_filter_not good).trans Finset.card_univ
  by_cases hs : Fintype.card ι ≤ 2 * s.card
  · refine ⟨s, false, hs, fun i => ?_⟩
    exact (Finset.mem_filter.mp i.property).2
  · refine ⟨t, true, by omega, fun i => ?_⟩
    exact le_of_not_ge (Finset.mem_filter.mp i.property).2

/-- The full finite reduction from separated normalized lines to bounded graph
flags and their shifted tests. The surviving family uses the original indices. -/
theorem unit_family_to_test {z : ι → NormalFlag K} {δ : ℝ}
    (hδ : 0 < δ) (hsmall : δ < 8) (h : UnitFamily z δ) :
    ∃ (s : Finset ι) (swap : Bool), Fintype.card ι ≤ 2 * s.card ∧
      let x := fun i : s => graph (orient swap (z i))
      Bounded x ∧ Separated x δ ∧ TestData x (fun i => shifted δ (x i)) (δ / 8) := by
  obtain ⟨s, swap, hcard, hdir⟩ := choose_axes z
  obtain ⟨hb, hs⟩ := (h.restrict_orient s swap).to_graph hdir
  exact ⟨s, swap, hcard, hb, hs, separated_to_test hδ hsmall hs⟩

open scoped ComplexConjugate

def OnLine (p : NormalFlag K) (X Y : K) : Prop :=
  p.A * (X - p.x) + p.B * (Y - p.y) = 0

/-- Projection onto a line with unit normal gives a point on that line at
squared distance equal to the squared norm of the residual. -/
theorem projection (p q : NormalFlag K) (hu : ‖p.A‖ ^ 2 + ‖p.B‖ ^ 2 = 1) :
    ∃ X Y : K, OnLine p X Y ∧
      ‖q.x - X‖ ^ 2 + ‖q.y - Y‖ ^ 2 = ‖evaluate p q‖ ^ 2 := by
  have hcast : p.A * conj p.A + p.B * conj p.B = 1 := by
    rw [RCLike.mul_conj, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_add, hu, RCLike.ofReal_one]
  refine ⟨q.x - conj p.A * evaluate p q, q.y - conj p.B * evaluate p q, ?_, ?_⟩
  · unfold OnLine
    calc
      _ = (1 - (p.A * conj p.A + p.B * conj p.B)) * evaluate p q := by
        unfold evaluate
        ring
      _ = 0 := by rw [hcast, sub_self, zero_mul]
  · rw [sub_sub_cancel, sub_sub_cancel, norm_mul, norm_mul, RCLike.norm_conj,
      RCLike.norm_conj, mul_pow, mul_pow, ← add_mul, hu, one_mul]

def length (p : NormalFlag K) : ℝ := Real.sqrt (‖p.A‖ ^ 2 + ‖p.B‖ ^ 2)

def normalize (p : NormalFlag K) : NormalFlag K :=
  ⟨p.x, p.y, p.A / (length p : K), p.B / (length p : K)⟩

theorem normal_sq_pos (p : NormalFlag K) (hp : p.A ≠ 0 ∨ p.B ≠ 0) :
    0 < ‖p.A‖ ^ 2 + ‖p.B‖ ^ 2 := by
  rcases hp with ha | hb
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr ha) _) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hb) _)

theorem normalize_unit (p : NormalFlag K) (hp : p.A ≠ 0 ∨ p.B ≠ 0) :
    ‖(normalize p).A‖ ^ 2 + ‖(normalize p).B‖ ^ 2 = 1 := by
  have hpos := normal_sq_pos p hp
  change ‖p.A / (length p : K)‖ ^ 2 + ‖p.B / (length p : K)‖ ^ 2 = 1
  rw [norm_div, norm_div, RCLike.norm_of_nonneg (show 0 ≤ length p from Real.sqrt_nonneg _),
    div_pow, div_pow, ← add_div, length, Real.sq_sqrt hpos.le, div_self hpos.ne']

theorem normalize_line (p : NormalFlag K) (hp : p.A ≠ 0 ∨ p.B ≠ 0)
    {X Y : K} (h : OnLine (normalize p) X Y) : OnLine p X Y := by
  have hpos := normal_sq_pos p hp
  have hn : (length p : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  change p.A / (length p : K) * (X - p.x) + p.B / (length p : K) * (Y - p.y) = 0 at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff] at h
  exact h.resolve_right hn

/-- Start with arbitrary nonzero normals and squared distances to every point on
each line. No graph, normalization, slope bound or residual bound is assumed. -/
theorem metric_to_test {z : ι → NormalFlag K} {δ : ℝ}
    (hδ : 0 < δ) (hsmall : δ < 8)
    (hne : ∀ i, (z i).A ≠ 0 ∨ (z i).B ≠ 0)
    (hbox : ∀ i, ‖(z i).x‖ ≤ 1 ∧ ‖(z i).y‖ ≤ 1)
    (hgap : ∀ i j, i ≠ j → ∀ X Y : K, OnLine (z i) X Y →
      δ ^ 2 < ‖(z j).x - X‖ ^ 2 + ‖(z j).y - Y‖ ^ 2) :
    ∃ (s : Finset ι) (swap : Bool), Fintype.card ι ≤ 2 * s.card ∧
      let x := fun i : s => graph (orient swap (normalize (z i)))
      Bounded x ∧ Separated x δ ∧ TestData x (fun i => shifted δ (x i)) (δ / 8) := by
  apply unit_family_to_test (z := fun i => normalize (z i)) hδ hsmall
  refine ⟨fun i => normalize_unit _ (hne i), hbox, ?_⟩
  intro i j hij
  obtain ⟨X, Y, hxy, hd⟩ :=
    projection (normalize (z i)) (normalize (z j)) (normalize_unit _ (hne i))
  have hsq : δ ^ 2 < ‖evaluate (normalize (z i)) (normalize (z j))‖ ^ 2 :=
    (hgap i j hij X Y (normalize_line _ (hne i) hxy)).trans_eq hd
  exact lt_of_not_ge (fun hle => hsq.not_ge (pow_le_pow_left₀ (norm_nonneg _) hle 2))

#print axioms Projective.Shift.box_residual
#print axioms Projective.Shift.TestData.no_incidence
#print axioms Projective.Shift.separated_to_test
#print axioms Projective.Shift.unit_family_to_test
#print axioms Projective.Shift.metric_to_test

end Projective.Shift
