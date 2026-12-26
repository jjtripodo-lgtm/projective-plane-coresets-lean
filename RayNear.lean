module

public import Ray

/-!
# Moving the base point of an approximate increment bound
-/

@[expose] public section
noncomputable section
namespace Projective.Ray

variable {f : Profile} {a η x y X Y d H : ℝ}

private theorem on_face (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1) : Domain x y (x+y) :=
  ⟨hx, hy, add_nonneg hx hy, by linarith, by linarith, hxy, le_rfl⟩

theorem Regular.close (h : Regular f η)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X+Y ≤ 1)
    (hdx : |X-x| ≤ d) (hdy : |Y-y| ≤ d) :
    F f X Y ≤ F f x y + 4*d + 2*η := by
  have hm := on_face (le_min hx hX) (le_min hy hY)
    ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans hxy)
  have h₁ := h.inc hm (on_face hx hy hxy) (min_le_left _ _) (min_le_left _ _)
    (add_le_add (min_le_left _ _) (min_le_left _ _))
  have h₂ := h.inc hm (on_face hX hY hXY) (min_le_right _ _) (min_le_right _ _)
    (add_le_add (min_le_right _ _) (min_le_right _ _))
  have hd := (abs_nonneg _).trans hdx
  have hm₁ : X-d ≤ min x X := le_min (by linarith only [(abs_le.mp hdx).2]) (by linarith)
  have hm₂ : Y-d ≤ min y Y := le_min (by linarith only [(abs_le.mp hdy).2]) (by linarith)
  unfold F
  linarith only [hm₁,hm₂,h₁.1,h₂.2]

private theorem shrink {u : ℝ} (hu : 0 ≤ u) (hdx : |X-x| ≤ d) :
    |x+u - (X + max 0 (u-2*d))| ≤ 3*d := by
  have hd := (abs_nonneg _).trans hdx
  have h₁ : max 0 (u-2*d) ≤ u := max_le hu (by linarith)
  have h₂ := le_max_right (0:ℝ) (u-2*d)
  obtain ⟨hx,hy⟩ := abs_le.mp hdx
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Move a good point up to d in each coordinate, shortening the two
test increments as needed near the boundary of the triangle. -/
theorem Good.near (hg : Good f a H X Y) (h : Regular f η) (ha : a < 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X+Y ≤ 1)
    (hdx : |X-x| ≤ d) (hdy : |Y-y| ≤ d)
    {B : ℝ} (hB : 24*d + 4*η + H ≤ B) : Good f a B x y := by
  intro u v hu hv huv
  let U := max 0 (u-2*d)
  let V := max 0 (v-2*d)
  have hd := (abs_nonneg _).trans hdx
  have hU : 0 ≤ U := le_max_left _ _
  have hV : 0 ≤ V := le_max_left _ _
  have hU' : U ≤ u := max_le hu (by linarith)
  have hV' : V ≤ v := max_le hv (by linarith)
  have hUV : X+Y+U+V ≤ 1 := by
    have h₀ := (abs_le.mp hdx).2
    have h₁ := (abs_le.mp hdy).2
    rcases le_total 0 (u-2*d) with h₂ | h₂
    · rw [show U = u-2*d from max_eq_right h₂]
      linarith only [h₀,h₁,huv,hV']
    rw [show U = 0 from max_eq_left h₂]
    rcases le_total 0 (v-2*d) with h₃ | h₃
    · rw [show V = v-2*d from max_eq_right h₃]
      linarith only [h₀,h₁,huv,hu]
    rw [show V = 0 from max_eq_left h₃]
    linarith only [hXY]
  have h₁ := h.close hX hY hXY hx hy hxy (by rwa [abs_sub_comm] : |x-X| ≤ d)
    (by rwa [abs_sub_comm] : |y-Y| ≤ d)
  have h₂ := h.close (add_nonneg hx hu) (add_nonneg hy hv) (by linarith only [huv])
    (add_nonneg hX hU) (add_nonneg hY hV) (by linarith only [hUV])
    (by rw [abs_sub_comm]; exact shrink hu hdx : |X+U-(x+u)| ≤ 3*d)
    (by rw [abs_sub_comm]; exact shrink hv hdy : |Y+V-(y+v)| ≤ 3*d)
  have h₃ := mul_le_mul_of_nonneg_right ha.le
    (sub_nonneg.mpr (add_le_add hU' hV'))
  have h₄ : u-2*d ≤ U := le_max_right _ _
  have h₅ : v-2*d ≤ V := le_max_right _ _
  linarith only [h₁,h₂,h₃,h₄,h₅,hg U V hU hV hUV,hB]

theorem Good.swap (hg : Good f a H x y) : Good (Ray.swap f) a H y x := by
  intro u v hu hv huv
  have h := hg v u hv hu (by linarith only [huv])
  unfold F Ray.swap
  rw [add_comm (y+u) (x+v),add_comm y x,add_comm u v]
  exact h

end Projective.Ray
