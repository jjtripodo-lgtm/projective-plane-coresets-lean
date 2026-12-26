module

public import Shift

/-!
# An approximately straight chord of a finite monotone path

Time will be the normalized step number, with a constant path between
steps. No upper Lipschitz bound on this parametrization is needed.
The sum of two bounded convex functions of the chord speeds is almost
maximal on some interval. Every interior split then has a small loss
in the convexity inequality. Near an endpoint we simply use that endpoint.
-/

@[expose] public section
noncomputable section
namespace Projective.Ray

private def score (u : ℝ) := (max 0 (1-u))^2

private def gain (p u : ℝ) := score u - score p + 2*(1-p)*(u-p)

private theorem score_le {u : ℝ} (hu : 0 ≤ u) : score u ≤ 1 := by
  have h : max 0 (1-u) ≤ 1 := max_le zero_le_one (by linarith)
  exact pow_le_one₀ (le_max_left _ _) h

private theorem high_score {u v : ℝ} (hv : 0 ≤ v) (h : 3/2 ≤ score u + score v) :
    u ≤ 1/2 := by
  by_contra! h'
  have hh : max 0 (1-u) ≤ 1/2 := max_le (by norm_num) (by linarith)
  have hu : score u ≤ (1/2)^2 := pow_le_pow_left₀ (le_max_left _ _) hh 2
  linarith only [h, hu, score_le hv]

private theorem gain_quad {p u : ℝ} (hp : p ≤ 1/2) (hu : u ≤ 1) :
    gain p u = (u-p)^2 := by
  unfold gain score
  rw [max_eq_right (by linarith : 0 ≤ 1-u), max_eq_right (by linarith : 0 ≤ 1-p)]
  ring

private theorem gain_large {p u : ℝ} (hp : p ≤ 1/2) (hu : 1 ≤ u) :
    1/4 ≤ gain p u := by
  unfold gain score
  rw [max_eq_left (by linarith : 1-u ≤ 0), max_eq_right (by linarith : 0 ≤ 1-p)]
  have h₁ := mul_nonneg (by linarith : 0 ≤ 1-p) (sub_nonneg.mpr hu)
  have h₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/2) (by linarith : 1/2 ≤ 1-p) 2
  linarith only [h₁,h₂]

private theorem gain_nonneg {p : ℝ} (hp : p ≤ 1/2) (u : ℝ) : 0 ≤ gain p u := by
  rcases le_total u 1 with h | h
  · rw [gain_quad hp h]
    exact sq_nonneg _
  exact le_trans (by norm_num) (gain_large hp h)

private theorem gain_bound {p u ρ : ℝ} (hp : p ≤ 1/2)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hg : gain p u ≤ ρ^2) : |u-p| ≤ ρ := by
  rcases le_total u 1 with h | h
  · rw [gain_quad hp h] at hg
    apply (sq_le_sq₀ (abs_nonneg _) hρ.le).mp
    rwa [sq_abs]
  linarith only [hg,gain_large hp h,pow_le_pow_left₀ hρ.le hρ' 2]

private def speed (X : ℝ → ℝ) (p q : ℝ) := (X q-X p)/(q-p)

private def energy (X Y : ℝ → ℝ) (p q : ℝ) :=
  score (speed X p q) + score (speed Y p q)

private theorem energy_bounds {X Y : ℝ → ℝ} (hX : Monotone X) (hY : Monotone Y)
    {p q : ℝ} (hpq : p ≤ q) (h : 3/2 ≤ energy X Y p q) :
    speed X p q ≤ 1/2 ∧ speed Y p q ≤ 1/2 ∧ energy X Y p q ≤ 2 := by
  have hx : 0 ≤ speed X p q := div_nonneg (sub_nonneg.mpr (hX hpq)) (sub_nonneg.mpr hpq)
  have hy : 0 ≤ speed Y p q := div_nonneg (sub_nonneg.mpr (hY hpq)) (sub_nonneg.mpr hpq)
  unfold energy at h ⊢
  exact ⟨high_score hy h, high_score hx (by rwa [add_comm]),
    by linarith only [score_le hx,score_le hy]⟩

private theorem score_start {X : ℝ → ℝ} (hX : X 1-X 0 ≤ 1/16) :
    3/4 ≤ score (speed X 0 1) := by
  have h : 15/16 ≤ max 0 (1-speed X 0 1) := by
    apply le_trans _ (le_max_right _ _)
    simp only [speed, sub_zero, div_one]
    linarith
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 2)

private theorem stable {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4)
    {J : ℕ} (hJ : 1 < (J : ℝ)*(ρ*ρ^2))
    {X Y : ℝ → ℝ} (hX : Monotone X) (hY : Monotone Y)
    (hx : X 1-X 0 ≤ 1/16) (hy : Y 1-Y 0 ≤ 1/16) :
    ∃ p q : ℝ, 0 ≤ p ∧ q ≤ 1 ∧ ρ^J ≤ q-p ∧ 3/2 ≤ energy X Y p q ∧
      ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → ρ*(q-p) ≤ v-u →
        energy X Y u v ≤ energy X Y p q + ρ*ρ^2 := by
  by_contra! h
  have aux (j : ℕ) (hj : j ≤ J) :
      ∃ p q : ℝ, 0 ≤ p ∧ q ≤ 1 ∧ ρ^j ≤ q-p ∧
        3/2 + (j : ℝ)*(ρ*ρ^2) ≤ energy X Y p q := by
    induction j with
    | zero =>
      refine ⟨0,1,le_rfl,le_rfl,by norm_num,?_⟩
      unfold energy
      rw [Nat.cast_zero]
      linarith only [score_start hx, score_start hy]
    | succ j ih =>
      obtain ⟨p,q,hp,hq,hl,he⟩ := ih (Nat.le_of_succ_le hj)
      have he' : 3/2 ≤ energy X Y p q :=
        le_trans (le_add_of_nonneg_right (by positivity)) he
      obtain ⟨u,v,hu,hv,hvu,huv⟩ := h p q hp hq
        ((pow_le_pow_of_le_one hρ.le (by linarith) (Nat.le_of_succ_le hj)).trans hl) he'
      refine ⟨u,v,hu,hv,?_,?_⟩
      · rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hl hρ.le).trans hvu
      · rw [Nat.cast_succ]
        linarith only [he,huv]
  obtain ⟨p,q,_,_,hl,he⟩ := aux J le_rfl
  have hmax := (energy_bounds hX hY (p := p) (q := q)
    (by linarith only [hl,pow_pos hρ J]) (by linarith only [he,hJ])).2.2
  linarith only [he,hJ,hmax]

private theorem speed_eq (X : ℝ → ℝ) {p q : ℝ} (hpq : p < q) :
    speed X p q * (q-p) = X q-X p := div_mul_cancel₀ _ (sub_pos.mpr hpq).ne'

private theorem split {p q t θ : ℝ} (hpt : p < t) (htq : t < q)
    (he : t = p + θ*(q-p)) (X : ℝ → ℝ) :
    θ * gain (speed X p q) (speed X p t) +
      (1-θ) * gain (speed X p q) (speed X t q) =
      θ*score (speed X p t) + (1-θ)*score (speed X t q) - score (speed X p q) := by
  have h₀ := speed_eq X (hpt.trans htq)
  have h₁ := speed_eq X hpt
  have h₂ := speed_eq X htq
  rw [show t-p = θ*(q-p) by linarith only [he]] at h₁
  rw [show q-t = (1-θ)*(q-p) by linarith only [he]] at h₂
  have hmean : θ*speed X p t + (1-θ)*speed X t q = speed X p q := by
    apply (mul_left_inj' (sub_pos.mpr (hpt.trans htq)).ne').mp
    linarith only [h₀,h₁,h₂]
  unfold gain
  linarith only [congrArg (fun z => 2*(1-speed X p q)*z) hmean]

private theorem inside {p q t θ ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4)
    (hθ : ρ ≤ θ) (hθ' : ρ ≤ 1-θ) (hpq : p < q)
    (he : t = p + θ*(q-p)) {X Y : ℝ → ℝ}
    (hx : speed X p q ≤ 1/2) (hy : speed Y p q ≤ 1/2)
    (hl : energy X Y p t ≤ energy X Y p q + ρ*ρ^2)
    (hr : energy X Y t q ≤ energy X Y p q + ρ*ρ^2) :
    |X t - (X p + θ*(X q-X p))| ≤ ρ*(q-p) := by
  have hθ₀ := hρ.trans_le hθ
  have hθ₁ := hρ.trans_le hθ'
  have hpt : p < t := by linarith only [he, mul_pos hθ₀ (sub_pos.mpr hpq)]
  have htq : t < q := by linarith only [he, mul_pos hθ₁ (sub_pos.mpr hpq)]
  have hcomb : θ * gain (speed X p q) (speed X p t) ≤ ρ*ρ^2 := by
    unfold energy at hl hr
    linarith only [split hpt htq he X,split hpt htq he Y,
      mul_le_mul_of_nonneg_left hl hθ₀.le, mul_le_mul_of_nonneg_left hr hθ₁.le,
      mul_nonneg hθ₁.le (gain_nonneg hx (speed X t q)),
      mul_nonneg hθ₀.le (gain_nonneg hy (speed Y p t)),
      mul_nonneg hθ₁.le (gain_nonneg hy (speed Y t q))]
  have hsmall := gain_bound hx hρ hρ' ((mul_le_mul_iff_of_pos_left hθ₀).mp
    (hcomb.trans (mul_le_mul_of_nonneg_right hθ (sq_nonneg _))))
  have h₁ : X t - (X p + θ*(X q-X p)) =
      (speed X p t - speed X p q)*(t-p) := by
    linarith only [speed_eq X hpt,
      congrArg (fun z => θ*z) (speed_eq X hpq), congrArg (fun z => speed X p q*z) he]
  rw [h₁, abs_mul, abs_of_pos (sub_pos.mpr hpt)]
  exact mul_le_mul hsmall (by linarith only [htq])
    (sub_pos.mpr hpt).le hρ.le

private theorem endpoint {p q theta ρ : ℝ} {X : ℝ → ℝ}
    (hX : Monotone X) (hpq : p < q) (hx : speed X p q ≤ 1/2)
    (h : 0 ≤ theta) (h' : theta ≤ ρ) :
    |theta*(X q-X p)| ≤ ρ*(q-p) := by
  have h₀ := sub_nonneg.mpr (hX hpq.le)
  have h₁ : X q-X p ≤ q-p := by
    linarith only [speed_eq X hpq, hpq, mul_le_mul_of_nonneg_right hx (sub_pos.mpr hpq).le]
  rw [abs_of_nonneg (mul_nonneg h h₀)]
  exact mul_le_mul h' h₁ h₀ (h.trans h')

/-- An interval of length bounded below solely in terms of the accuracy.
Every point on its chord lies close to some value of the path. -/
theorem chord {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧
      ∀ (X Y : ℝ → ℝ), Monotone X → Monotone Y →
        X 1-X 0 ≤ 1/16 → Y 1-Y 0 ≤ 1/16 →
        ∃ p q : ℝ, 0 ≤ p ∧ q ≤ 1 ∧ L ≤ q-p ∧
          ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
              |X t - (X p + θ*(X q-X p))| ≤ ρ*(q-p) ∧
              |Y t - (Y p + θ*(Y q-Y p))| ≤ ρ*(q-p) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/(ρ*ρ^2))
  refine ⟨ρ^J, pow_pos hρ _, pow_le_one₀ hρ.le (by linarith), ?_⟩
  intro X Y hX hY hx hy
  obtain ⟨p,q,hp,hq,hl,he,hst⟩ :=
    stable hρ hρ' ((div_lt_iff₀ (by positivity)).mp hJ) hX hY hx hy
  have hpq := sub_pos.mp ((pow_pos hρ J).trans_le hl)
  obtain ⟨hx',hy',_⟩ := energy_bounds hX hY hpq.le he
  refine ⟨p,q,hp,hq,hl,fun θ hθ hθ' => ?_⟩
  rcases le_total θ ρ with hs | hs
  · refine ⟨p,hp,hpq.le.trans hq,?_,?_⟩
    · rw [show X p - (X p + θ*(X q-X p)) = -(θ*(X q-X p)) by ring,abs_neg]
      exact endpoint hX hpq hx' hθ hs
    · rw [show Y p - (Y p + θ*(Y q-Y p)) = -(θ*(Y q-Y p)) by ring,abs_neg]
      exact endpoint hY hpq hy' hθ hs
  rcases le_total (1-θ) ρ with hf | hf
  · refine ⟨q,hp.trans hpq.le,hq,?_,?_⟩
    · rw [show X q - (X p + θ*(X q-X p)) = (1-θ)*(X q-X p) by ring]
      exact endpoint hX hpq hx' (by linarith) hf
    · rw [show Y q - (Y p + θ*(Y q-Y p)) = (1-θ)*(Y q-Y p) by ring]
      exact endpoint hY hpq hy' (by linarith) hf
  let t := p + θ*(q-p)
  have hpt : ρ*(q-p) ≤ t-p := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hs (sub_pos.mpr hpq).le]
  have htq : ρ*(q-p) ≤ q-t := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hf (sub_pos.mpr hpq).le]
  have ht₀ : 0 ≤ t := by linarith only [hp,hpt,mul_pos hρ (sub_pos.mpr hpq)]
  have ht₁ : t ≤ 1 := by linarith only [hq,htq,mul_pos hρ (sub_pos.mpr hpq)]
  have hl' := hst p t hp ht₁ hpt
  have hr' := hst t q ht₀ hq htq
  refine ⟨t,ht₀,ht₁,inside hρ hρ' hs hf hpq rfl hx' hy' hl' hr',?_⟩
  apply inside hρ hρ' hs hf hpq rfl hy' hx'
  · unfold energy at *
    linarith only [hl']
  · unfold energy at *
    linarith only [hr']

end Projective.Ray
