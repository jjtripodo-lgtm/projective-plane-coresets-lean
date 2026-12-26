module

public import RayLocal

/-!
# A chain of approximately good points

At each step minimize F(x,y)−a(x+y) approximately over successors at
distance at least h. Every further successor is in the same set.
Comparison to a single displacement of length h bounds the increase.
The lower bound with larger exponent A therefore keeps the entire
chain close to the origin. No grid or compactness argument is needed.
-/

@[expose] public section
noncomputable section
namespace Projective.Ray

def Lower (f : Profile) (A η : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 →
    F f 0 0 + A*(x+y) - η ≤ F f x y

private def G (f : Profile) (a x y : ℝ) := F f x y - F f 0 0 - a*(x+y)

private theorem near_min {B : Type} (S : B → Prop) (g : B → ℝ)
    {m h : ℝ} (hs : ∃ z, S z) (hl : ∀ z, S z → m ≤ g z) (hh : 0 < h) :
    ∃ z, S z ∧ ∀ w, S w → g z ≤ g w + h := by
  obtain ⟨z,hz⟩ := hs
  by_contra! hf
  have descend (n : ℕ) : ∃ w, S w ∧ g w + n*h ≤ g z := by
    induction n with
    | zero => exact ⟨z,hz,by simp⟩
    | succ n ih =>
      obtain ⟨w,hw,hg⟩ := ih
      obtain ⟨v,hv,hv'⟩ := hf w hw
      exact ⟨v,hv,by rw [Nat.cast_succ]; linarith⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((g z-m)/h)
  obtain ⟨w,hw,hg⟩ := descend N
  linarith only [(div_lt_iff₀ hh).mp hN,hl w hw,hg]

variable {f : Profile} {a A η x y h : ℝ}

private theorem step (ha : 3/2 < a) (hA : a < A)
    (hf : Regular f η) (hl : Lower f A η)
    (hh : 0 < h) (hh' : h ≤ 1/16) (he : η ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1/16) :
    ∃ X Y, x ≤ X ∧ y ≤ Y ∧ X+Y ≤ 1 ∧ x+y+h ≤ X+Y ∧
      G f a X Y ≤ G f a x y + 3*h ∧ Good f a h X Y := by
  let S (p : ℝ × ℝ) := x ≤ p.1 ∧ y ≤ p.2 ∧ p.1+p.2 ≤ 1 ∧ x+y+h ≤ p.1+p.2
  let g (p : ℝ × ℝ) := G f a p.1 p.2
  have hv : S (x,y+h) := ⟨le_rfl,by dsimp; linarith,by dsimp; linarith, by dsimp; linarith⟩
  have lb (p : ℝ × ℝ) (hp : S p) : -η ≤ g p := by
    have h₁ := hx.trans hp.1
    have h₂ := hy.trans hp.2.1
    unfold g G
    linarith only [hl _ _ h₁ h₂ hp.2.2.1, mul_le_mul_of_nonneg_right
      hA.le (add_nonneg h₁ h₂)]
  obtain ⟨⟨X,Y⟩,hP,hg⟩ := near_min S g ⟨_,hv⟩ lb hh
  refine ⟨X,Y,hP.1,hP.2.1,hP.2.2.1,hP.2.2.2,?_,?_⟩
  · have h₁ := hg _ hv
    have h₂ := hf.vertical hx hy (t := 0) le_rfl hh.le (by linarith)
    rw [add_zero] at h₂
    dsimp only [g,G] at h₁
    unfold G
    linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_right ha.le hh.le,hh]
  intro u v hu hv' huv
  have hsum : x+y+h ≤ X+Y := hP.2.2.2
  have hQ : S (X+u,Y+v) :=
    ⟨hP.1.trans (le_add_of_nonneg_right hu),hP.2.1.trans (le_add_of_nonneg_right hv'),
      by dsimp; linarith, by dsimp; linarith⟩
  have h₁ := hg _ hQ
  dsimp only [g,G] at h₁
  linarith only [h₁]

private def Fine (f : Profile) (a h : ℝ) (i : ℕ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1/16 ∧
    G f a p.1 p.2 ≤ 3*i*h ∧ Good f a h p.1 p.2

private theorem chain {N : ℕ} (ha : 3/2 < a) (hA : a < A)
    (hf : Regular f η) (hl : Lower f A η)
    (hh : 0 < h) (hh' : h ≤ 1/16) (he : η ≤ h)
    (hN : 3*(N : ℝ)*h + h ≤ (A-a)/16)
    (n : ℕ) (hn : n ≤ N) :
    ∃ P : ℕ → ℝ × ℝ, Monotone P ∧ (∀ i ≤ n, Fine f a h i (P i)) ∧
      ∀ i j : ℕ, i ≤ j → j ≤ n →
        ((j : ℝ) - i)*h ≤ (P j).1 + (P j).2 - ((P i).1 + (P i).2) := by
  induction n with
  | zero =>
    refine ⟨fun _ => (0,0),monotone_const,?_,?_⟩
    · intro i hi
      rw [Nat.eq_zero_of_le_zero hi]
      refine ⟨le_rfl,le_rfl,by norm_num,by simp [G],?_⟩
      intro u v hu hv huv
      simp only [zero_add] at huv ⊢
      linarith only [hl u v hu hv huv, he, mul_le_mul_of_nonneg_right hA.le (add_nonneg hu hv)]
    · intro i j hij hj
      rw [Nat.eq_zero_of_le_zero (hij.trans hj), Nat.eq_zero_of_le_zero hj]
      simp
  | succ n ih =>
    obtain ⟨P,hP,hfine,hspan⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨hx,hy,hxy,hg,_⟩ := hfine n le_rfl
    obtain ⟨X,Y,hX,hY,hXY,hjump,hG,hgood⟩ := step ha hA hf hl hh hh' he hx hy hxy
    have h₁ : G f a X Y ≤ 3*((n+1 : ℕ) : ℝ)*h := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hg,hG]
    have h₂ : X+Y ≤ 1/16 := by
      apply (mul_le_mul_iff_of_pos_left (sub_pos.mpr hA)).mp
      have h₀ := hl X Y (hx.trans hX) (hy.trans hY) hXY
      unfold G at h₁
      linarith only [h₀,h₁,hN,he,mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hn : ((n+1 : ℕ) : ℝ) ≤ N) hh.le]
    let Q (i : ℕ) := if i ≤ n then P i else (X,Y)
    have hQ (i : ℕ) (hi : i ≤ n) : Q i = P i := ite_eq_left hi
    have hlast : Q (n+1) = (X,Y) := ite_eq_right (Nat.not_succ_le_self _)
    refine ⟨Q,?_,?_,?_⟩
    · intro i j hij
      unfold Q
      by_cases hj : j ≤ n
      · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)]
        exact hP hij
      rw [ite_eq_right hj]
      split
      · rename_i hi
        exact (hP hi).trans (show P n ≤ (X,Y) from ⟨hX,hY⟩)
      exact le_rfl
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hi'
      · rw [hlast]
        exact ⟨hx.trans hX,hy.trans hY,h₂,h₁,hgood⟩
      rw [hQ i (Nat.le_of_lt_succ hi')]
      exact hfine i (Nat.le_of_lt_succ hi')
    · intro i j hij hj
      by_cases hj' : j ≤ n
      · rw [hQ j hj',hQ i (hij.trans hj')]
        exact hspan i j hij hj'
      have hj'' : j = n+1 := by omega
      subst j
      by_cases hi : i ≤ n
      · rw [hlast,hQ i hi,Nat.cast_add,Nat.cast_one]
        dsimp
        linarith only [hjump,hspan i n hi le_rfl]
      rw [show i=n+1 by omega]
      simp

/-- The path takes finitely many values. Its total displacement on any
interval dominates a fixed fraction of the interval length up to error H.
Every value on [0,1] is H-good. -/
theorem path {c H : ℝ} (ha : 3/2 < a) (hA : a < A)
    (hc : 0 < c) (hc' : c ≤ (A-a)/64)
    (hH : 0 < H) (hH' : H ≤ 1/16) (hHc : H ≤ c) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ H ∧ ∀ (f : Profile) (η : ℝ),
      η ≤ η₀ → Regular f η → Lower f A η →
      ∃ X Y : ℝ → ℝ, Monotone X ∧ Monotone Y ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ X t ∧ 0 ≤ Y t ∧ X t+Y t ≤ 1/16 ∧
          Good f a H (X t) (Y t)) ∧
        ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 →
          c*(q-p)-H ≤ X q+Y q-(X p+Y p) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (c/H)
  have hn : 0 < (N : ℝ) := lt_trans (by positivity) hN
  let h := c/N
  have hh : 0 < h := div_pos hc hn
  have hh' : h ≤ H := (div_le_iff₀ hn).mpr (by linarith only [(div_lt_iff₀ hH).mp hN])
  have hnc : (N : ℝ)*h = c := mul_div_cancel₀ _ hn.ne'
  refine ⟨h,hh,hh',fun f η he hf hl => ?_⟩
  obtain ⟨P,hP,hfine,hspan⟩ := chain ha hA hf hl hh (hh'.trans hH') he
    (N := N) (by linarith only [hnc,hc',hh',hHc]) N le_rfl
  let n (t : ℝ) := ⌊(N : ℝ)*t⌋₊
  have hm : Monotone n := fun _ _ ht => Nat.floor_mono (mul_le_mul_of_nonneg_left ht hn.le)
  have hlim (t : ℝ) (ht : t ≤ 1) : n t ≤ N := by
    simpa [n] using hm ht
  refine ⟨fun t => (P (n t)).1,fun t => (P (n t)).2,
    fun _ _ ht => (hP (hm ht)).1,fun _ _ ht => (hP (hm ht)).2,?_,?_⟩
  · intro t _ ht
    obtain ⟨hx,hy,hxy,_,hg⟩ := hfine (n t) (hlim _ ht)
    refine ⟨hx,hy,hxy,fun u v hu hv huv => ?_⟩
    exact (sub_le_sub_left hh' _).trans (hg u v hu hv huv)
  · intro p q hp hpq hq
    refine le_trans ?_ (hspan _ _ (hm hpq) (hlim _ hq))
    have h₁ : (n p : ℝ) ≤ (N : ℝ)*p := Nat.floor_le (mul_nonneg hn.le hp)
    have h₂ : (N : ℝ)*q < (n q : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← hnc]
    linarith only [hh',mul_le_mul_of_nonneg_right h₁ hh.le,mul_lt_mul_of_pos_right h₂ hh]

end Projective.Ray
