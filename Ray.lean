module

public import RayForward
public import RayPair

/-!
# Selecting scales from a segment of approximately good points

For every 3/2 < a < 2 we obtain a tolerance e and relative lower scale τ.
They are fixed before the profile, segment length and slope are given.
The good segment and the two elementary branching inequalities are the
only functional hypotheses. The proof uses finite sums and a tilted
minimum over a finite geometric progression.
-/

@[expose] public section
noncomputable section
namespace Projective.Ray

/-- Uniform version of scale selection on a segment. The bound is valid
for the entire interval of test increments, including both endpoints. -/
theorem select {a : ℝ} (ha : 3/2 < a) (ha' : a < 2) :
    ∃ e τ : ℝ, 0 < e ∧ 0 < τ ∧
      ∀ (f : Profile) (η ℓ m X Y : ℝ),
        0 < ℓ → ℓ ≤ 1/16 → η ≤ e*ℓ →
        Regular f η → Segment f a (e*ℓ) ℓ m X Y →
        ∃ x y t : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1/8 ∧ τ*ℓ ≤ t ∧ t ≤ 1/8 ∧
          ∀ s : ℝ, t ≤ s → s ≤ 1-x-y →
            (2*a-3)*t/8 ≤ b f x y t + E f x y s := by
  let δ := (2*a-3)/100
  have hd : 0 < δ := by unfold δ; linarith
  have hd' : δ ≤ 1 := by unfold δ; linarith
  have hda : 100*δ = 2*a-3 := by unfold δ; ring
  obtain ⟨J,hJ₀⟩ := pow_unbounded_of_one_lt ((1+δ)/δ) (by linarith : 1 < 1+δ)
  have hJ : 1+δ ≤ δ*(1+δ)^J := (div_le_iff₀' hd).mp hJ₀.le
  let β := δ / (J+1 : ℝ)
  have hb : 0 < β := by unfold β; positivity
  have hb' : β * J ≤ δ := by
    have h : β * (J+1 : ℝ) = δ := div_mul_cancel₀ _ (by positivity)
    linarith only [h,hb]
  obtain ⟨K,hK₀⟩ := exists_nat_gt (4/β)
  have hK : 4 ≤ β * K := (div_le_iff₀' hb).mp hK₀.le
  let d := δ*δ / (K+1 : ℝ)
  have hd₀ : 0 < d := by unfold d; positivity
  have hd₁ : (K+1 : ℝ) * d = δ*δ := mul_div_cancel₀ _ (by positivity)
  have hd₂ : d ≤ δ*δ := by
    linarith only [hd₁, mul_nonneg (Nat.cast_nonneg K : 0 ≤ (K : ℝ)) hd₀.le]
  have hd₃ : d ≤ 1 :=
    hd₂.trans ((mul_le_of_le_one_left hd.le hd').trans hd')
  obtain ⟨N,hN₀⟩ := exists_nat_gt (12*(K+1 : ℝ)/δ)
  have hN : 0 < (N : ℝ) := lt_trans (by positivity) hN₀
  have hcost : (K+1 : ℝ) * (12/N + 5*d) ≤ 6*δ := by
    have h : (K+1 : ℝ) * (12/N) ≤ δ := by
      rw [← mul_div_assoc, div_le_iff₀ hN]
      linarith only [(div_le_iff₀ hd).mp hN₀.le]
    linarith only [h,hd₁,mul_le_of_le_one_left hd.le hd']
  let R := N * ((N : ℝ) * N * (K+1 : ℝ))
  let C := (1/4 : ℝ)/(R+1)
  have hR : 0 ≤ R := by unfold R; positivity
  have hC : 0 < C := by unfold C; positivity
  have hRC : (R+1)*C = 1/4 := mul_div_cancel₀ _ (by positivity)
  let B := C / ((2 : ℝ)^N * (1+δ)^K)
  have hB : 0 < B := by unfold B; positivity
  have hBC : B * ((2 : ℝ)^N * (1+δ)^K) = C := div_mul_cancel₀ _ (by positivity)
  let τ := B * d^N
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨d*τ, τ, mul_pos hd₀ hτ, hτ, ?_⟩
  intro f η ℓ m X Y hℓ hℓ' hη hf hseg
  have h := hf.mono hη
  let r := max m d
  have hr : m ≤ r := le_max_left _ _
  have hr₀ : 0 < r := hd₀.trans_le (le_max_right _ _)
  have hr' : r ≤ 1 := max_le hseg.slope.2 hd₃
  have hrd : r ≤ m+d :=
    max_le (le_add_of_nonneg_right hd₀.le) (le_add_of_nonneg_left hseg.slope.1)
  let T := C*ℓ
  have hT : T ≤ ℓ/4 := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_right
      (by linarith only [hRC, mul_nonneg hR hC.le] : C ≤ 1/4) hℓ.le]
  have hsize : R*T ≤ ℓ/4 := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_right
      (by linarith only [hRC,hC] : R*C ≤ 1/4) hℓ.le]
  let t (i j k : ℕ) := B * ℓ * r^i * (1+r)^j * (1+δ)^k
  have ht₀ (i j k : ℕ) : 0 < t i j k := by unfold t; positivity
  have hmin (i j k : ℕ) (hi : i ≤ N) : τ*ℓ ≤ t i j k := by
    have hp : d^N ≤ r^i := (pow_le_pow_of_le_one hd₀.le hd₃ hi).trans
      (pow_le_pow_left₀ hd₀.le (le_max_right _ _) i)
    calc
      τ*ℓ = B*ℓ*d^N := by unfold τ; ring
      _ ≤ B*ℓ*r^i := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ B*ℓ*r^i*(1+r)^j :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      _ ≤ t i j k :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have ht₁ (i j k : ℕ) (hj : j ≤ N) (hk : k ≤ K) : t i j k ≤ T := by
    calc
      t i j k ≤ B*ℓ * 1 * (2 : ℝ)^N * (1+δ)^K := by
        apply mul_le_mul _ (pow_le_pow_right₀ (by linarith) hk) (by positivity) (by positivity)
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left (pow_le_one₀ hr₀.le hr') (by positivity)
        · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+r ≤ 2) j).trans
            (pow_le_pow_right₀ (by norm_num) hj)
      _ = T := by unfold T; rw [← hBC]; ring
  have he (i j k : ℕ) (hi : i ≤ N) : d*τ*ℓ ≤ d*t i j k := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmin i j k hi) hd₀.le
  obtain ⟨x,i,j,hx,hx',hi,hj,hb₀⟩ :=
    choose_pair h hseg hℓ' hT hsize hN hcost hd₃ hr hr₀ hr' hrd t
      (fun i hi j hj k hk => ⟨ht₀ i j k, ht₁ i j k hj hk, he i j k hi⟩)
      (by intros; unfold t; rw [pow_succ]; ring)
      (by intros; unfold t; rw [pow_succ]; ring)
  obtain ⟨hX,hY,hXY,hg⟩ := hseg.line x hx (by linarith)
  obtain ⟨k,hk,hE⟩ :=
    forward h ha' hd hda hb hb' hK hJ hX hY hg hseg.slope.1 hseg.slope.2 (t i j)
      (ht₀ i j) (by intro k; unfold t; rw [pow_succ]; ring)
      (fun k hk => by linarith only [ht₁ i j k hj.le hk,hT,hℓ',hXY])
      (fun k _ => (he i j k hi.le).trans
        (mul_le_mul_of_nonneg_right hd₂ (ht₀ i j k).le))
  have ht₂ := ht₁ i j k hj.le hk
  have hm := mul_le_of_le_one_left (ht₀ i j k).le hseg.slope.2
  refine ⟨X+x, Y+m*x+m*t i j k, t i j k, hX,
    add_nonneg hY (mul_nonneg hseg.slope.1 (ht₀ i j k).le),
    by linarith only [ht₂,hm,hT,hℓ',hXY], hmin i j k hi.le,
    by linarith only [ht₂,hT,hℓ'], ?_⟩
  intro s hs hs'
  linarith only [hE s hs (by linarith only [hs']), hb₀ k hk,
    congrArg (fun z => z*t i j k) hda, mul_pos hd (ht₀ i j k),
    mul_le_mul_of_nonneg_left hs hd.le]

/-- Swap the two horizontal coordinates. The target below is invariant. -/
def swap (f : Profile) : Profile := fun x y z => f y x z

theorem Domain.swap {x y z : ℝ} (h : Domain x y z) : Domain y x z := by
  obtain ⟨hx,hy,hz,hx',hy',hz',h⟩ := h
  exact ⟨hy,hx,hz,hy',hx',hz',by rwa [add_comm]⟩

theorem Regular.swap {f : Profile} {η : ℝ} (h : Regular f η) :
    Regular (Ray.swap f) η := by
  constructor
  · intro x y z X Y Z h₁ h₂ hx hy hz
    obtain ⟨hl,hu⟩ := h.inc h₁.swap h₂.swap hy hx hz
    exact ⟨hl, hu.trans (by linarith)⟩
  · intro x y z X Y Z h₁ h₂ hm
    exact h.sub h₁.swap h₂.swap hm.swap

/-- A fixed positive scale threshold and margin valid for every segment
of length at least L, in either orientation. -/
theorem select_uniform {a : ℝ} (ha : 3/2 < a) (ha' : a < 2) :
    ∃ e : ℝ, 0 < e ∧ ∀ L : ℝ, 0 < L →
      ∃ τ ω : ℝ, 0 < τ ∧ 0 < ω ∧
        ∀ (f : Profile) (η ℓ m X Y : ℝ),
          L ≤ ℓ → ℓ ≤ 1/16 → η ≤ e*L →
          Regular f η →
          (Segment f a (e*ℓ) ℓ m X Y ∨ Segment (swap f) a (e*ℓ) ℓ m X Y) →
          ∃ x y t : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1/8 ∧ τ ≤ t ∧ t ≤ 1/8 ∧
            ∀ s : ℝ, t ≤ s → s ≤ 1-x-y → ω ≤ b f x y t + E f x y s := by
  obtain ⟨e,τ,he,hτ,h⟩ := select ha ha'
  refine ⟨e, he, fun L hL => ?_⟩
  have hk : 0 < 2*a-3 := by linarith
  refine ⟨τ*L, (2*a-3)*(τ*L)/8, by positivity, by positivity, ?_⟩
  intro f η ℓ m X Y hℓ hℓ' hη hf hseg
  have hη' := hη.trans (mul_le_mul_of_nonneg_left hℓ he.le)
  have bench (t : ℝ) (ht : τ*ℓ ≤ t) :
      (2*a-3)*(τ*L)/8 ≤ (2*a-3)*t/8 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hℓ hτ.le).trans ht) hk.le) (by norm_num)
  rcases hseg with hseg | hseg
  · obtain ⟨x,y,t,hx,hy,hxy,ht,ht',hb⟩ :=
      h f η ℓ m X Y (hL.trans_le hℓ) hℓ' hη' hf hseg
    exact ⟨x,y,t,hx,hy,hxy,(mul_le_mul_of_nonneg_left hℓ hτ.le).trans ht,ht',
      fun s hs hs' => (bench t ht).trans (hb s hs hs')⟩
  · obtain ⟨x,y,t,hx,hy,hxy,ht,ht',hb⟩ :=
      h (swap f) η ℓ m X Y (hL.trans_le hℓ) hℓ' hη' hf.swap hseg
    refine ⟨y,x,t,hy,hx,by linarith,(mul_le_mul_of_nonneg_left hℓ hτ.le).trans ht,ht',
      fun s hs hs' => (bench t ht).trans ((hb s hs (by linarith)).trans_eq ?_)⟩
    unfold b E F swap
    rw [add_comm x y, add_comm (x+t) y, add_comm x (y+t), add_comm (x+s) y, add_comm x (y+s)]
    ring

end Projective.Ray
