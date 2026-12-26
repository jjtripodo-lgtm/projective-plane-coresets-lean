module

public import RayChain
public import RayChord
public import RayNear

/-!
# Existence of a segment of approximately good points

Grow the chain with small enough step h to see the interval guaranteed
by the chord lemma. The lower speed bound converts a relative error
in the time parameter into a relative error in the chord length.
-/

@[expose] public section
noncomputable section
namespace Projective.Ray

private theorem orient {f : Profile} {a H ℓ x y u v : ℝ}
    (hℓ : 0 < ℓ) (he : ℓ = u+v) (hv : 0 ≤ v) (hu : v ≤ u)
    (hg : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      0 ≤ x+θ*u ∧ 0 ≤ y+θ*v ∧ x+θ*u+(y+θ*v) ≤ 1/16 ∧
      Good f a H (x+θ*u) (y+θ*v)) :
    ∃ m : ℝ, Segment f a H ℓ m x y := by
  have hu' : 0 < u := by linarith
  refine ⟨v/u, ⟨div_nonneg hv hu'.le, (div_le_one hu').mpr hu⟩,fun t ht ht' => ?_⟩
  have hh := hg (t/u) (div_nonneg ht hu'.le) ((div_le_one hu').mpr (by linarith))
  rw [div_mul_cancel₀ _ hu'.ne', show t/u*v = v/u*t by ring] at hh
  exact hh

/-- The lower bound L for the length and the allowed tolerance η₀
are independent of the branching profile. -/
theorem segment {a A e : ℝ} (ha : 3/2 < a) (hA : a < A) (hA' : A < 2)
    (he : 0 < e) :
    ∃ L η₀ : ℝ, 0 < L ∧ 0 < η₀ ∧
      ∀ (f : Profile) (η : ℝ), η ≤ η₀ → Regular f η → Lower f A η →
      ∃ ℓ m X Y : ℝ, L ≤ ℓ ∧ ℓ ≤ 1/16 ∧
        (Segment f a (e*ℓ) ℓ m X Y ∨ Segment (swap f) a (e*ℓ) ℓ m X Y) := by
  let c := (A-a)/64
  have hc : 0 < c := by unfold c; linarith
  have hc' : c ≤ 1/16 := by unfold c; linarith
  let ρ := min (c/4) (e*c/100)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ₀ : ρ ≤ c/4 := min_le_left _ _
  have hρ₁ : ρ ≤ e*c/100 := min_le_right _ _
  obtain ⟨T,hT,hT',hch⟩ := chord hρ (by linarith)
  let H := ρ*T
  have hH : 0 < H := mul_pos hρ hT
  have hH' : H ≤ c/4 := (mul_le_of_le_one_right hρ.le hT').trans hρ₀
  obtain ⟨η₀,hη₀,hη₀',hp⟩ := path ha hA hc le_rfl hH (by linarith) (by linarith)
  refine ⟨c/2*T,η₀,by positivity,hη₀,fun f η hη hf hl => ?_⟩
  obtain ⟨X,Y,hX,hY,hg,hspan⟩ := hp f η hη hf hl
  obtain ⟨hx₀,hy₀,_,_⟩ := hg 0 le_rfl zero_le_one
  obtain ⟨hx₁,hy₁,hxy₁,_⟩ := hg 1 zero_le_one le_rfl
  obtain ⟨p,q,hp₀,hq₁,hpq,hclose⟩ := hch X Y hX hY (by linarith) (by linarith)
  have hpq' := sub_pos.mp (hT.trans_le hpq)
  obtain ⟨hx,hy,_,_⟩ := hg p hp₀ (hpq'.le.trans hq₁)
  have hq := (hg q (hp₀.trans hpq'.le) hq₁).2.2.1
  let u := X q-X p
  let v := Y q-Y p
  have hu : 0 ≤ u := sub_nonneg.mpr (hX hpq'.le)
  have hv : 0 ≤ v := sub_nonneg.mpr (hY hpq'.le)
  let ℓ := u+v
  let d := ρ*(q-p)
  have hd : 0 < d := mul_pos hρ (sub_pos.mpr hpq')
  have hd₀ : H ≤ d := mul_le_mul_of_nonneg_left hpq hρ.le
  have hℓ : c/2*(q-p) ≤ ℓ := by
    have hj : d ≤ c/4*(q-p) := mul_le_mul_of_nonneg_right hρ₀ (sub_pos.mpr hpq').le
    unfold ℓ u v
    linarith only [hspan p q hp₀ hpq'.le hq₁,hj,hd₀,hd]
  have hℓ₀ : 0 < ℓ := lt_of_lt_of_le (mul_pos (by positivity) (sub_pos.mpr hpq')) hℓ
  have hℓ₁ : ℓ ≤ 1/16 := by
    unfold ℓ u v
    linarith only [hx,hy,hq]
  have hℓ₂ : c/2*T ≤ ℓ := (mul_le_mul_of_nonneg_left hpq (by positivity)).trans hℓ
  have hB : 24*d+4*η+H ≤ e*ℓ := by
    have hde : d ≤ e*c/100*(q-p) :=
      mul_le_mul_of_nonneg_right hρ₁ (sub_pos.mpr hpq').le
    linarith only [hη.trans hη₀',hd₀,hde,hd,mul_le_mul_of_nonneg_left hℓ he.le]
  have hline (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
      0 ≤ X p+θ*u ∧ 0 ≤ Y p+θ*v ∧ X p+θ*u+(Y p+θ*v) ≤ 1/16 ∧
      Good f a (e*ℓ) (X p+θ*u) (Y p+θ*v) := by
    obtain ⟨t,ht,ht',hdx,hdy⟩ := hclose θ hθ hθ'
    obtain ⟨hXt,hYt,hXYt,hgt⟩ := hg t ht ht'
    have h₁ := add_nonneg hx (mul_nonneg hθ hu)
    have h₂ := add_nonneg hy (mul_nonneg hθ hv)
    have h₃ : X p+θ*u + (Y p+θ*v) ≤ 1/16 := by
      have hsum : X p+u+(Y p+v) ≤ 1/16 := by unfold u v; linarith only [hq]
      linarith only [hsum,mul_le_of_le_one_left hu hθ',mul_le_of_le_one_left hv hθ']
    exact ⟨h₁,h₂,h₃,hgt.near hf (hA.trans hA') h₁ h₂ (by linarith only [h₃])
      hXt hYt (by linarith only [hXYt]) hdx hdy hB⟩
  rcases le_total v u with h | h
  · obtain ⟨m,hm⟩ := orient hℓ₀ rfl hv h hline
    exact ⟨ℓ,m,X p,Y p,hℓ₂,hℓ₁,Or.inl hm⟩
  have hline' (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
      0 ≤ Y p+θ*v ∧ 0 ≤ X p+θ*u ∧ Y p+θ*v+(X p+θ*u) ≤ 1/16 ∧
      Good (swap f) a (e*ℓ) (Y p+θ*v) (X p+θ*u) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hline θ hθ hθ'
    exact ⟨h₂,h₁,by rwa [add_comm],h₄.swap⟩
  obtain ⟨m,hm⟩ := orient hℓ₀ (add_comm u v) hu h hline'
  exact ⟨ℓ,m,Y p,X p,hℓ₂,hℓ₁,Or.inr hm⟩

/-- The finite scale selection claim. The normalization of F at the origin
is arbitrary. No segment, chain, differentiability or continuity hypothesis
is required. -/
theorem select_from_lower {a A : ℝ} (ha : 3/2 < a) (hA : a < A) (hA' : A < 2) :
    ∃ η₀ τ ω : ℝ, 0 < η₀ ∧ 0 < τ ∧ 0 < ω ∧
      ∀ (f : Profile) (η : ℝ), η ≤ η₀ → Regular f η → Lower f A η →
        ∃ x y t : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1/8 ∧ τ ≤ t ∧ t ≤ 1/8 ∧
          ∀ s : ℝ, t ≤ s → s ≤ 1-x-y → ω ≤ b f x y t + E f x y s := by
  obtain ⟨e,he,hsel⟩ := select_uniform ha (hA.trans hA')
  obtain ⟨L,H,hL,hH,hseg⟩ := segment ha hA hA' he
  obtain ⟨τ,ω,hτ,hω,h⟩ := hsel L hL
  refine ⟨min H (e*L),τ,ω,lt_min hH (mul_pos he hL),hτ,hω,fun f η hη hf hl => ?_⟩
  obtain ⟨ℓ,m,X,Y,hℓ,hℓ',hg⟩ := hseg f η (hη.trans (min_le_left _ _)) hf hl
  exact h f η ℓ m X Y hℓ hℓ' (hη.trans (min_le_right _ _)) hf hg

end Projective.Ray
