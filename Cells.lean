module

public import Shift

/-!
# Sheared cells for finite families of flags

The middle label is the slope cube. Its corner determines the shear for the
last label. Bounding the last coordinate separately for each slope label
avoids any dependence on the location of the box. All estimates count
images of finite sets, so the index type can retain repeated flags.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells

open Finset Shift

/-- Number of real coordinates used by the scalar grid. -/
def dim (K : Type*) [RCLike K] : ℕ := by
  classical
  exact if (RCLike.I : K) = 0 then 1 else 2

@[simp] theorem dim_real : dim ℝ = 1 := by
  rw [dim, ite_eq_left (show (RCLike.I : ℝ) = 0 from rfl)]

@[simp] theorem dim_complex : dim ℂ = 2 := by
  rw [dim, ite_eq_right (show (RCLike.I : ℂ) ≠ 0 from Complex.I_ne_zero)]

variable {K : Type*} [RCLike K] {ι : Type*}

/-- The second component is always zero on the real grid. -/
abbrev Tag := ℤ × ℤ

def tag (d : ℝ) (z : K) : Tag :=
  (⌊RCLike.re z / d⌋, ⌊RCLike.im z / d⌋)

def corner (d : ℝ) (k : Tag) : K :=
  (((k.1 : ℝ) * d : ℝ) : K) + (((k.2 : ℝ) * d : ℝ) : K) * RCLike.I

private theorem interval_error {d : ℝ} (hd : 0 < d) (x : ℝ) :
    |x - (⌊x / d⌋ : ℝ) * d| ≤ d := by
  have h₁ := (le_div_iff₀ hd).mp (Int.floor_le (x / d))
  have h₂ := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / d))
  rw [abs_le]
  constructor <;> linarith only [hd, h₁, h₂]

theorem corner_error {d : ℝ} (hd : 0 < d) (z : K) :
    ‖z - corner d (tag d z)‖ ≤ 2 * d := by
  have hI : ‖(RCLike.I : K)‖ ≤ 1 := by
    rw [RCLike.norm_I]
    split <;> simp
  unfold corner tag
  dsimp only
  conv_lhs => arg 1; lhs; rw [← RCLike.re_add_im z]
  rw [add_sub_add_comm, ← sub_mul, ← RCLike.ofReal_sub, ← RCLike.ofReal_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, two_mul]
  exact add_le_add (interval_error hd _) ((mul_le_of_le_one_right (abs_nonneg _) hI).trans
    (interval_error hd _))

def intervals (d R a : ℝ) : Finset ℤ :=
  Icc ⌊(a - R) / d⌋ ⌊(a + R) / d⌋

private theorem mem_intervals {d R a x : ℝ} (hd : 0 < d) (hx : |x - a| ≤ R) :
    ⌊x / d⌋ ∈ intervals d R a := by
  rw [intervals, mem_Icc]
  rw [abs_le] at hx
  constructor <;> exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)

private theorem card_intervals {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R) (a : ℝ) :
    ((intervals d R a).card : ℝ) ≤ 2 * (R / d) + 3 := by
  have h : ⌊(a - R) / d⌋ ≤ ⌊(a + R) / d⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  rw [intervals, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
    Int.cast_sub, Int.cast_add, Int.cast_one]
  have h₁ := Int.floor_le ((a + R) / d)
  have h₂ := Int.lt_floor_add_one ((a - R) / d)
  rw [add_div] at h₁ ⊢
  rw [sub_div] at h₂ ⊢
  linarith only [h₁, h₂]

/-- A finite cover by scalar labels, including both endpoints of a closed ball. -/
def tags (d R : ℝ) (o : K) : Finset Tag := by
  classical
  exact intervals d R (RCLike.re o) ×ˢ
    (if (RCLike.I : K) = 0 then {0} else intervals d R (RCLike.im o))

theorem mem_tags {d R : ℝ} {o z : K} (hd : 0 < d) (hz : ‖z - o‖ ≤ R) :
    tag d z ∈ tags d R o := by
  rw [tag, tags, mem_product]
  refine ⟨mem_intervals hd ?_, ?_⟩
  · rw [← map_sub]
    exact (RCLike.abs_re_le_norm _).trans hz
  · split
    next h => simp [RCLike.im_eq_zero h z]
    next =>
      apply mem_intervals hd
      rw [← map_sub]
      exact (RCLike.abs_im_le_norm _).trans hz

theorem card_tags {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R) (o : K) :
    ((tags d R o).card : ℝ) ≤ (2 * (R / d) + 3) ^ dim K := by
  rw [tags, card_product, Nat.cast_mul, dim]
  split
  · rw [card_singleton, Nat.cast_one, mul_one, pow_one]
    exact card_intervals hd hR _
  · rw [sq]
    exact mul_le_mul (card_intervals hd hR _) (card_intervals hd hR _) (by positivity)
      (by positivity)

/-- Scalar label count with exponent 1 for ℝ and 2 for ℂ. -/
theorem grid_count (s : Finset ι) (x : ι → K) {d R : ℝ} {o : K} (hd : 0 < d)
    (hR : 0 ≤ R) (hx : ∀ i ∈ s, ‖x i - o‖ ≤ R) :
    ((s.image fun i => tag d (x i)).card : ℝ) ≤ (2 * (R / d) + 3) ^ dim K := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (card_tags hd hR o)
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  exact mem_tags hd (hx i hi)

/-- A horizontal width, a slope width and a sheared vertical width. -/
structure Widths where
  u : ℝ
  w : ℝ
  v : ℝ
  hu : 0 < u
  hw : 0 < w
  shear : u * w ≤ v

theorem Widths.hv (p : Widths) : 0 < p.v := (mul_pos p.hu p.hw).trans_le p.shear

/-- Refinement of widths, without asserting nesting of the resulting cells. -/
def Refines (t p : Widths) : Prop := t.u ≤ p.u ∧ t.w ≤ p.w ∧ t.v ≤ p.v

theorem Refines.refl (p : Widths) : Refines p p := ⟨le_rfl, le_rfl, le_rfl⟩

/-- This corresponds to coordinatewise maximum of the exponents. -/
def join (p q : Widths) : Widths where
  u := min p.u q.u
  w := min p.w q.w
  v := min p.v q.v
  hu := lt_min p.hu q.hu
  hw := lt_min p.hw q.hw
  shear := le_min
    ((mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min p.hw.le q.hw.le) p.hu.le).trans
      p.shear)
    ((mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min p.hw.le q.hw.le) q.hu.le).trans
      q.shear)

abbrev Label := Tag × Tag × Tag

def label (p : Widths) (x : Flag K) : Label :=
  let c := tag p.w x.c
  (tag p.u x.a, c, tag p.v (x.b - corner p.w c * x.a))

def center (p : Widths) (l : Label) : Flag K :=
  let a : K := corner p.u l.1
  let c : K := corner p.w l.2.1
  ⟨a, corner p.v l.2.2 + c * a, c⟩

/-- The corner of a cell determines an exact sheared box containing it. -/
theorem cell_box (p : Widths) (x : Flag K) :
    InBox (center p (label p x)) (2 * p.u) (2 * p.w) (2 * p.v) x := by
  refine ⟨corner_error p.hu _, corner_error p.hw _, ?_⟩
  simp only [Shift.residual, intercept, center, label, add_sub_cancel_right]
  exact corner_error p.hv _

/-- Recenter at any member of a cell. No absolute coordinate bounds are used. -/
theorem same_cell (p : Widths) {x y : Flag K} (he : label p x = label p y) :
    InBox x (4 * p.u) (4 * p.w) (12 * p.v) y := by
  have hx := cell_box p x
  have hy := cell_box p y
  rw [← he] at hy
  refine ⟨?_, ?_, (box_residual hx hy).trans ?_⟩
  · rw [← sub_sub_sub_cancel_right y.a x.a (center p (label p x) : Flag K).a]
    exact (norm_sub_le _ _).trans ((add_le_add hy.1 hx.1).trans (by linarith only))
  · rw [← sub_sub_sub_cancel_right y.c x.c (center p (label p x) : Flag K).c]
    exact (norm_sub_le _ _).trans ((add_le_add hy.2.1 hx.2.1).trans (by linarith only))
  · linarith only [p.shear]

/-- For each slope label the vertical center may change. Only the difference
of the horizontal coordinates enters the error. -/
theorem vertical_error (p : Widths) {x o : Flag K} {U W V : ℝ} (hx : InBox o U W V x) :
    let c : K := corner p.w (tag p.w x.c)
    ‖(x.b - c * x.a) - (o.b - c * o.a)‖ ≤ V + (W + 2 * p.w) * U := by
  intro c
  have hw : ‖o.c - c‖ ≤ W + 2 * p.w := by
    rw [← sub_add_sub_cancel o.c x.c c]
    exact norm_add_le_of_le ((norm_sub_rev _ _).trans_le hx.2.1) (corner_error p.hw _)
  rw [show (x.b - c * x.a) - (o.b - c * o.a) =
    Shift.residual o (intercept o) x + (o.c - c) * (x.a - o.a) by
      unfold Shift.residual intercept
      ring]
  apply norm_add_le_of_le hx.2.2
  rw [norm_mul]
  exact mul_le_mul hw hx.1 (norm_nonneg _) ((norm_nonneg _).trans hw)

def occupied (s : Finset ι) (x : ι → Flag K) (p : Widths) : Finset Label :=
  s.image fun i => label p (x i)

/-- Count all cells meeting a box about an arbitrary flag. In particular, no
bound on the slope of the center or the position of the horizontal cube is needed. -/
theorem box_count (s : Finset ι) (x : ι → Flag K) (p : Widths)
    {o : Flag K} {U W V : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hx : ∀ i ∈ s, InBox o U W V (x i)) :
    ((occupied s x p).card : ℝ) ≤
      ((2 * (U / p.u) + 3) * (2 * (W / p.w) + 3) *
        (2 * ((V + (W + 2 * p.w) * U) / p.v) + 3)) ^ dim K := by
  let D := V + (W + 2 * p.w) * U
  have hw := p.hw
  have hD : 0 ≤ D := by unfold D; positivity
  let A := tags p.u U o.a
  let C := tags p.w W o.c
  let B (c : Tag) := tags p.v D (o.b - corner p.w c * o.a)
  let T (c : Tag) := A ×ˢ ({c} ×ˢ B c)
  have hsub : occupied s x p ⊆ C.biUnion T := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    have h := hx i hi
    refine mem_biUnion.mpr ⟨_, mem_tags p.hw h.2.1, mem_product.mpr
      ⟨mem_tags p.hu h.1, mem_product.mpr ⟨mem_singleton_self _, ?_⟩⟩⟩
    exact mem_tags p.hv (vertical_error p h)
  have hT (c : Tag) : ((T c).card : ℝ) ≤
      (2 * (U / p.u) + 3) ^ dim K * (2 * (D / p.v) + 3) ^ dim K := by
    unfold T
    rw [card_product, card_product, card_singleton, one_mul, Nat.cast_mul]
    have hu := p.hu
    exact mul_le_mul (card_tags p.hu hU _) (card_tags p.hv hD _) (by positivity)
      (by positivity)
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ (fun c _ => hT c)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_tags p.hw hW o.c) ?_).trans ?_
  · have hu := p.hu
    have hv := p.hv
    positivity
  · dsimp only [D]
    rw [mul_pow, mul_pow]
    exact le_of_eq (by ring)

/-- Uniform overlap constant, independent of widths, mesh and flag positions. -/
def overlap (K : Type*) [RCLike K] : ℝ := (9075 : ℝ) ^ dim K

theorem overlap_pos (K : Type*) [RCLike K] : 0 < overlap K := by
  unfold overlap
  positivity

def ratio (p t : Widths) : ℝ := (p.u / t.u) * (p.w / t.w) * (p.v / t.v)

theorem ratio_pos (p t : Widths) : 0 < ratio p t :=
  mul_pos (mul_pos (div_pos p.hu t.hu) (div_pos p.hw t.hw)) (div_pos p.hv t.hv)

/-- Uniform count in an enlarged box, including the factors for refinement. -/
theorem count_enlarged (s : Finset ι) (x : ι → Flag K) {p t : Widths} (ht : Refines t p)
    {o : Flag K} (hx : ∀ i ∈ s, InBox o (4 * p.u) (4 * p.w) (12 * p.v) (x i)) :
    ((occupied s x t).card : ℝ) ≤ overlap K * ratio p t ^ dim K := by
  have hu := p.hu
  have hw := p.hw
  have hv := p.hv
  have htu := t.hu
  have htw := t.hw
  have htv := t.hv
  have hu' := (one_le_div htu).mpr ht.1
  have hw' := (one_le_div htw).mpr ht.2.1
  have hv' := (one_le_div htv).mpr ht.2.2
  have h₁ : 2 * (4 * p.u / t.u) + 3 ≤ 11 * (p.u / t.u) := by
    rw [mul_div_assoc]
    linarith only [hu']
  have h₂ : 2 * (4 * p.w / t.w) + 3 ≤ 11 * (p.w / t.w) := by
    rw [mul_div_assoc]
    linarith only [hw']
  have h₃ : 2 * ((12 * p.v + (4 * p.w + 2 * t.w) * (4 * p.u)) / t.v) + 3 ≤
      75 * (p.v / t.v) := by
    have hv₁ : 12 * p.v + (4 * p.w + 2 * t.w) * (4 * p.u) ≤ 36 * p.v := by
      linarith only [mul_le_mul_of_nonneg_right ht.2.1 p.hu.le, p.shear]
    have hv₂ := div_le_div_of_nonneg_right hv₁ htv.le
    rw [mul_div_assoc] at hv₂
    linarith only [hv₂, hv']
  refine (box_count s x t (by positivity) (by positivity) (by positivity) hx).trans ?_
  rw [overlap, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
    (by positivity) (by positivity)).trans ?_
  unfold ratio
  exact le_of_eq (by ring)

theorem count_same_scale (s : Finset ι) (x : ι → Flag K) (p : Widths)
    {o : Flag K} (hx : ∀ i ∈ s, InBox o (4 * p.u) (4 * p.w) (12 * p.v) (x i)) :
    ((occupied s x p).card : ℝ) ≤ overlap K := by
  simpa only [ratio, div_self p.hu.ne', div_self p.hw.ne', div_self p.hv.ne', one_mul,
    one_pow, mul_one] using count_enlarged s x (Refines.refl p) hx

/-- At most a constant times the product of the three width ratios to the
field dimension many fine cells meet any one coarse cell. -/
theorem count_finer (s : Finset ι) (x : ι → Flag K) {p t : Widths} (ht : Refines t p)
    (hs : ∀ i ∈ s, ∀ j ∈ s, label p (x i) = label p (x j)) :
    ((occupied s x t).card : ℝ) ≤ overlap K * ratio p t ^ dim K := by
  rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h, occupied, image_empty, card_empty, Nat.cast_zero]
    exact mul_nonneg (overlap_pos K).le (pow_nonneg (ratio_pos p t).le _)
  · exact count_enlarged s x ht fun j hj => same_cell p (hs i hi j hj)

/-- Conversely, a single fine cell meets a bounded number of coarse cells. -/
theorem count_coarser (s : Finset ι) (x : ι → Flag K) {p t : Widths} (ht : Refines t p)
    (hs : ∀ i ∈ s, ∀ j ∈ s, label t (x i) = label t (x j)) :
    ((occupied s x p).card : ℝ) ≤ overlap K := by
  rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h, occupied, image_empty, card_empty, Nat.cast_zero]
    exact (overlap_pos K).le
  refine count_same_scale s x p (o := x i) ?_
  intro j hj
  have h := same_cell t (hs i hi j hj)
  exact ⟨h.1.trans (by linarith only [ht.1]), h.2.1.trans (by linarith only [ht.2.1]),
    h.2.2.trans (by linarith only [ht.2.2])⟩

/-- Cells at incomparable indices need not be nested. Recenter both at a
common member before taking the minimum of their widths. -/
theorem count_join (s : Finset ι) (x : ι → Flag K) (p q : Widths)
    (hp : ∀ i ∈ s, ∀ j ∈ s, label p (x i) = label p (x j))
    (hq : ∀ i ∈ s, ∀ j ∈ s, label q (x i) = label q (x j)) :
    ((occupied s x (join p q)).card : ℝ) ≤ overlap K := by
  rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h, occupied, image_empty, card_empty, Nat.cast_zero]
    exact (overlap_pos K).le
  refine count_same_scale s x (join p q) (o := x i) ?_
  intro j hj
  have h₁ := same_cell p (hp i hi j hj)
  have h₂ := same_cell q (hq i hi j hj)
  simp only [InBox, join]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4),
    mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4),
    mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 12)]
  exact ⟨le_min h₁.1 h₂.1, le_min h₁.2.1 h₂.2.1, le_min h₁.2.2 h₂.2.2⟩

end Projective.Cells
