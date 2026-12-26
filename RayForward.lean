module

public import RaySlope
public import RayLocal

/-!
# Selecting one member of a progression at a good base
-/

@[expose] public section
noncomputable section
namespace Projective.Ray

/-- The vertical increment can be controlled at every required s by
choosing a single k. The cutoff between regimes is δs = mt. -/
theorem forward {f : Profile} {x y η δ β a m : ℝ} {K J : ℕ}
    (h : Regular f η) (ha' : a < 2)
    (hd : 0 < δ) (hda : 100*δ = 2*a-3)
    (hb : 0 < β) (hb' : β * J ≤ δ) (hK : 4 ≤ β * K)
    (hJ : 1+δ ≤ δ*(1+δ)^J)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : Good f a η x y)
    (hm : 0 ≤ m) (hm' : m ≤ 1)
    (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (hs : ∀ k, t (k+1) = (1+δ) * t k)
    (hxy : ∀ k ≤ K, x+y+t k ≤ 1)
    (he : ∀ k ≤ K, η ≤ δ*δ*t k) :
    ∃ k ≤ K, ∀ s : ℝ, t k ≤ s → x+(y+m*t k)+s ≤ 1 →
      25*δ*s ≤ E f x (y+m*t k) s := by
  rcases le_or_gt m δ with hm₀ | hm₀
  · refine ⟨0, Nat.zero_le _, fun s ht' hxy' =>
      h.excess ha' hd hda hx hy hg (ht 0) hm hm' ht' hxy' (he 0 (Nat.zero_le _)) ?_⟩
    exact fun hlarge => False.elim (hlarge.not_ge
      (mul_le_mul hm₀ ht' (ht 0).le hd.le))
  let u (k : ℕ) := m*t k
  let H (v : ℝ) := F f x (y+v) - F f x y
  have hu (i : ℕ) : 0 < u i := mul_pos (hd.trans hm₀) (ht i)
  have hu' (i : ℕ) : u (i+1) = (1+δ)*u i := by unfold u; rw [hs]; ring
  have he' (i : ℕ) (hi : i ≤ K) : η ≤ δ*u i := by
    unfold u
    linarith only [he i hi, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm₀.le (ht i).le) hd.le]
  have hy' (i : ℕ) (hi : i ≤ K) : x+y+u i ≤ 1 :=
    (add_le_add_right (mul_le_of_le_one_left (ht i).le hm') _).trans (hxy i hi)
  have hf (i : ℕ) (hi : i ≤ K) : 0 ≤ H (u i) ∧ H (u i) ≤ 3 * u i := by
    have h₁ := hg 0 (u i) le_rfl (hu i).le (by linarith only [hy' i hi])
    have h₂ := h.vertical hx hy (t := 0) le_rfl (hu i).le (hy' i hi)
    rw [add_zero, zero_add] at h₁
    rw [add_zero] at h₂
    unfold H
    have hδ : δ ≤ 1 := by linarith
    have he'' := (he' i hi).trans (mul_le_of_le_one_left (hu i).le hδ)
    have ha₁ := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ a) (hu i).le
    exact ⟨by linarith only [h₁, he'', ha₁], by linarith only [h₂, he'']⟩
  have hl (i : ℕ) (hi : i ≤ K) (v : ℝ) (hv : u 0 ≤ v) (hv' : v ≤ u i) :
      H (u i) ≤ H v + 2*(u i-v)+η := by
    unfold H
    linarith only [h.vertical hx hy ((hu 0).le.trans hv) hv' (hy' i hi)]
  obtain ⟨k,hk,hf'⟩ := tilted_slope hd (by linarith) hb hb' hK u hu hu' H
    (he' 0 (Nat.zero_le _)) hf hl
  refine ⟨k, hk, fun s ht' hxy' =>
    h.excess ha' hd hda hx hy hg (ht k) hm hm' ht' hxy' (he k hk) ?_⟩
  intro hlarge
  apply hf' (u k+s) (by linarith only [ht', ht k])
  apply (mul_le_mul_iff_of_pos_left hd).mp
  change δ*s < u k at hlarge
  linarith only [hlarge, mul_le_mul_of_nonneg_right hJ (hu k).le]

end Projective.Ray
