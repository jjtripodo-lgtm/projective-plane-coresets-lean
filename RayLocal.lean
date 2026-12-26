module

public import Shift

/-!
# Branching increments on the triangle

The only submodularity tests used below have one zero horizontal increment.
The full inequality is assumed on pairs with an admissible meet.
-/

@[expose] public section
noncomputable section
namespace Projective.Ray

abbrev Profile := ℝ → ℝ → ℝ → ℝ

def Domain (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ z ≤ x + y

structure Regular (f : Profile) (η : ℝ) : Prop where
  inc : ∀ {x y z X Y Z}, Domain x y z → Domain X Y Z → x ≤ X → y ≤ Y → z ≤ Z →
    -η ≤ f X Y Z - f x y z ∧
      f X Y Z - f x y z ≤ (X-x) + (Y-y) + (Z-z) + η
  sub : ∀ {x y z X Y Z}, Domain x y z → Domain X Y Z →
    Domain (min x X) (min y Y) (min z Z) →
    f (max x X) (max y Y) (max z Z) + f (min x X) (min y Y) (min z Z) ≤
      f x y z + f X Y Z + η

def F (f : Profile) (x y : ℝ) := f x y (x+y)

def D (f : Profile) (x y t : ℝ) := f x (y+t) (x+y) - F f x y

def b (f : Profile) (x y t : ℝ) :=
  f (x+t) (y+t) (x+y+t) - F f (x+t) y - F f x (y+t) + F f x y + t

def E (f : Profile) (x y s : ℝ) :=
  (F f (x+s) y + F f x (y+s) - 2 * F f x y - 3*s) / 2

def defect (f : Profile) (η x y t : ℝ) :=
  D f x y t - D f (x+t) y t + η

def Good (f : Profile) (a η x y : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → x+y+u+v ≤ 1 →
    a*(u+v) - η ≤ F f (x+u) (y+v) - F f x y

structure Segment (f : Profile) (a η ℓ m X Y : ℝ) : Prop where
  slope : 0 ≤ m ∧ m ≤ 1
  line : ∀ x : ℝ, 0 ≤ x → x ≤ ℓ/2 →
    0 ≤ X+x ∧ 0 ≤ Y+m*x ∧ (X+x)+(Y+m*x) ≤ 1/16 ∧ Good f a η (X+x) (Y+m*x)

variable {f : Profile} {x y η t s m r a δ : ℝ}

theorem Regular.mono {η' : ℝ} (h : Regular f η) (he : η ≤ η') :
    Regular f η' := by
  constructor
  · intro x y z X Y Z h₁ h₂ hx hy hz
    obtain ⟨h₃, h₄⟩ := h.inc h₁ h₂ hx hy hz
    exact ⟨(neg_le_neg he).trans h₃, h₄.trans (by linarith)⟩
  · intro x y z X Y Z h₁ h₂ hm
    exact (h.sub h₁ h₂ hm).trans (by linarith)

theorem Regular.vertical (h : Regular f η) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hs : t ≤ s) (hxy : x+y+s ≤ 1) :
    F f x (y+s) ≤ F f x (y+t) + 2*(s-t) + η := by
  have hi := h.inc (x := x) (y := y+t) (z := x+(y+t))
    (X := x) (Y := y+s) (Z := x+(y+s))
    ⟨hx, by linarith, by linarith, by linarith, by linarith, by linarith, le_rfl⟩
    ⟨hx, by linarith, by linarith, by linarith, by linarith, by linarith, le_rfl⟩
    le_rfl (by linarith) (by linarith)
  unfold F
  linarith only [hi.2]

theorem Regular.D_bounds (h : Regular f η) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hxy : x+y ≤ 1) (hyt : y+t ≤ 1) :
    -η ≤ D f x y t ∧ D f x y t ≤ t + η := by
  have hi := h.inc (x := x) (y := y) (z := x+y) (X := x) (Y := y+t) (Z := x+y)
    ⟨hx,hy,by linarith,by linarith,by linarith,hxy,le_rfl⟩
    ⟨hx,by linarith,by linarith,by linarith,hyt,hxy,by linarith⟩
    le_rfl (by linarith) le_rfl
  exact ⟨hi.1, hi.2.trans (by linarith)⟩

theorem Regular.defect_bounds (h : Regular f η) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hxy : x+y+t ≤ 1) :
    0 ≤ defect f η x y t ∧ -b f x y t ≤ defect f η x y t := by
  have h₁ : Domain x (y+t) (x+y) :=
    ⟨hx, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h₂ : Domain (x+t) y (x+y+t) :=
    ⟨by linarith, hy, by linarith, by linarith, by linarith, hxy, by linarith⟩
  have h₀ : Domain x y (x+y) :=
    ⟨hx,hy,by linarith,by linarith,by linarith,by linarith,le_rfl⟩
  have hs := h.sub h₁ h₂ (by
    simpa only [min_eq_left (le_add_of_nonneg_right ht),
      min_eq_right (le_add_of_nonneg_right ht)] using h₀)
  simp only [max_eq_right (le_add_of_nonneg_right ht), max_eq_left (le_add_of_nonneg_right ht),
    min_eq_left (le_add_of_nonneg_right ht), min_eq_right (le_add_of_nonneg_right ht)] at hs
  have hi := h.inc h₁ (X := x) (Y := y+t) (Z := x+(y+t))
    ⟨hx, by linarith, by linarith, by linarith, by linarith, by linarith, le_rfl⟩
    le_rfl le_rfl (by linarith)
  unfold defect b D F
  rw [show x+t+y=x+y+t by ring]
  exact ⟨by linarith only [hs], by linarith only [hi.2]⟩

/-- Allow the geometric ratio r to exceed the slope m slightly. This avoids
a degenerate progression when the original line is horizontal. -/
theorem Regular.defect_translate (h : Regular f η) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hm : 0 ≤ m) (hr : m ≤ r) (hxy : x+y+(1+r)*t ≤ 1) :
    defect f η x (y+m*t) t ≤
      D f x y ((1+r)*t) - D f x y (r*t) - D f (x+t) (y+m*t) t +
        (r-m)*t + 4*η := by
  have hm₀ := mul_nonneg hm ht
  have hmr := mul_le_mul_of_nonneg_right hr ht
  have h₁ : Domain x (y+m*t+t) (x+y) :=
    ⟨hx,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  have h₂ : Domain x (y+m*t) (x+(y+m*t)) :=
    ⟨hx,by linarith,by linarith,by linarith,by linarith,by linarith,le_rfl⟩
  have h₀ : Domain x (y+m*t) (x+y) :=
    ⟨hx,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  have hzz : x+y ≤ x+(y+m*t) := by linarith
  have hs := h.sub h₁ h₂ (by
    simpa only [min_self, min_eq_left hzz,
      min_eq_right (le_add_of_nonneg_right ht)] using h₀)
  simp only [max_self, min_self, max_eq_right hzz, min_eq_left hzz,
    min_eq_right (le_add_of_nonneg_right ht), max_eq_left (le_add_of_nonneg_right ht)] at hs
  have hi := h.inc h₁ (X := x) (Y := y+(1+r)*t) (Z := x+y)
    ⟨hx,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
    le_rfl (by linarith) le_rfl
  have hj := h.inc h₀ (X := x) (Y := y+r*t) (Z := x+y)
    ⟨hx,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
    le_rfl (by linarith) le_rfl
  unfold defect D F
  linarith only [hs, hi.1, hj.2]

def meanD (f : Profile) (x y t : ℝ) := D f x y t / t

theorem Regular.meanD_bounds (h : Regular f η) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 < t) (hxy : x+y+t ≤ 1) (he : η ≤ t) :
    -1 ≤ meanD f x y t ∧ meanD f x y t ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := h.D_bounds hx hy ht.le (by linarith) (by linarith)
  exact ⟨(le_div_iff₀ ht).mpr (by linarith), (div_le_iff₀ ht).mpr (by linarith)⟩

theorem Regular.step {d : ℝ} (h : Regular f η) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 < t) (hm : 0 ≤ m) (hr : m ≤ r) (hr₀ : 0 < r) (hrd : r ≤ m+d)
    (he : η ≤ d*t) (hxy : x+y+(1+r)*t ≤ 1) :
    0 ≤ defect f η x (y+m*t) t / t ∧
      defect f η x (y+m*t) t / t ≤
        (1+r) * (meanD f x y ((1+r)*t) - meanD f x y t) +
          r * (meanD f x y t - meanD f x y (r*t)) +
          (meanD f x y t - meanD f (x+t) (y+m*t) t) + 5*d := by
  have hb := h.defect_bounds hx (add_nonneg hy (mul_nonneg hm ht.le)) ht.le
    (by linarith only [hxy, mul_le_mul_of_nonneg_right hr ht.le])
  refine ⟨div_nonneg hb.1 ht.le, (div_le_iff₀ ht).mpr ?_⟩
  have cancel (X Y u : ℝ) (hu : 0 < u) : meanD f X Y u * u = D f X Y u :=
    div_mul_cancel₀ _ hu.ne'
  have aux := h.defect_translate hx hy ht.le hm hr hxy
  linarith only [aux, he, cancel x y ((1+r)*t) (by positivity),
    cancel x y (r*t) (by positivity), cancel (x+t) (y+m*t) t ht,
    mul_le_mul_of_nonneg_right hrd ht.le]

/-- The lower bound for the sum of the two projected increments. If the
vertical displacement is small, no condition on the forward slope is needed. -/
theorem Regular.excess (h : Regular f η) (ha' : a < 2)
    (hd : 0 < δ) (hda : 100*δ = 2*a-3)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : Good f a η x y)
    (ht : 0 < t) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hs : t ≤ s) (hxy : x+(y+m*t)+s ≤ 1)
    (he : η ≤ δ*δ*t)
    (hslope : δ*s < m*t →
      (F f x (y+m*t) - F f x y) / (m*t) * (m*t+s) - 4*δ*(m*t+s) ≤
        F f x (y+(m*t+s)) - F f x y) :
    25*δ*s ≤ E f x (y+m*t) s := by
  have hs₀ := ht.trans_le hs
  have hmt := mul_nonneg hm ht.le
  have hms : m*t ≤ s := (mul_le_of_le_one_left ht.le hm').trans hs
  have he' : η ≤ δ*s := by
    have hδ : δ ≤ 1 := by linarith
    linarith only [he, mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left ht.le hδ).trans hs) hd.le]
  have h₁ := hg s (m*t) hs₀.le hmt (by linarith)
  unfold E
  rw [add_assoc y (m*t) s]
  rcases le_or_gt (m*t) (δ*s) with hsmall | hlarge
  · have h₂ := hg 0 (m*t+s) le_rfl (by linarith) (by linarith)
    have h₃ := h.vertical hx hy (t := 0) le_rfl hmt (by linarith)
    rw [add_zero] at h₂ h₃
    linarith only [h₁, h₂, h₃, he', hsmall, mul_nonneg (by linarith : 0 ≤ a) hmt,
      congrArg (fun z => z*s) hda, mul_pos hd hs₀]
  · let σ := (F f x (y+m*t) - F f x y) / (m*t)
    have hm₀ := (mul_pos hd hs₀).trans hlarge
    have hσ : σ * (m*t) = F f x (y+m*t) - F f x y :=
      div_mul_cancel₀ _ hm₀.ne'
    have h₂ := hg 0 (m*t) le_rfl hmt (by linarith)
    rw [add_zero, zero_add] at h₂
    have h₃ : a-δ ≤ σ := by
      apply (mul_le_mul_iff_of_pos_right hm₀).mp
      linarith only [hσ, h₂, he,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hd.le) hd.le,
        mul_le_mul_of_nonneg_left hlarge.le hd.le]
    have h₄ := hslope hlarge
    change σ * (m*t+s) - 4*δ*(m*t+s) ≤ _ at h₄
    linarith only [h₁, h₄, hσ, he', mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hms),
      mul_le_mul_of_nonneg_left hms hd.le, mul_nonneg hd.le hmt,
      congrArg (fun z => z*s) hda, mul_pos hd hs₀]

end Projective.Ray
