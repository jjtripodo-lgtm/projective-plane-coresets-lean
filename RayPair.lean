module

public import RaySum
public import RayLocal

/-!
# Simultaneously small defects along a good segment

The horizontal and two multiplicative averages choose a single base Q and
a single pair of exponents i,j with a lower bound for b at every k.
-/

@[expose] public section
noncomputable section
namespace Projective.Ray

theorem choose_pair {f : Profile} {η δ d a m r ℓ T X Y : ℝ} {K N : ℕ}
    (h : Regular f η) (hseg : Segment f a η ℓ m X Y)
    (hℓ : ℓ ≤ 1/16) (hT : T ≤ ℓ/4)
    (hsize : N * ((N : ℝ) * N * (K+1 : ℝ)) * T ≤ ℓ/4)
    (hN : 0 < (N : ℝ)) (hcost : (K+1 : ℝ) * (12/N + 5*d) ≤ 6*δ)
    (hd : d ≤ 1) (hr : m ≤ r) (hr₀ : 0 < r) (hr' : r ≤ 1) (hrd : r ≤ m+d)
    (t : ℕ → ℕ → ℕ → ℝ)
    (ht : ∀ i ≤ N, ∀ j ≤ N, ∀ k ≤ K,
      0 < t i j k ∧ t i j k ≤ T ∧ η ≤ d*t i j k)
    (hi : ∀ i j k, t (i+1) j k = r * t i j k)
    (hj : ∀ i j k, t i (j+1) k = (1+r) * t i j k) :
    ∃ (x : ℝ) (i j : ℕ), 0 ≤ x ∧ x ≤ ℓ/4 ∧ i < N ∧ j < N ∧
      ∀ k ≤ K, -6*δ*t i j k ≤ b f (X+x) (Y+m*x+m*t i j k) (t i j k) := by
  let g (x : ℝ) (i j k : ℕ) := meanD f (X+x) (Y+m*x) (t i j k)
  let c (x : ℝ) (i j k : ℕ) :=
    defect f η (X+x) (Y+m*x+m*t i j k) (t i j k) / t i j k
  let L := N * ((N : ℝ) * N * (K+1 : ℝ)) * T
  have hline (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ L) :=
    hseg.line x hx (by linarith only [hx, hx'.trans hsize] : x ≤ ℓ/2)
  have hg (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ L) (i : ℕ) (i' : i ≤ N)
      (j : ℕ) (j' : j ≤ N) (k : ℕ) (k' : k ≤ K) :
      -1 ≤ g x i j k ∧ g x i j k ≤ 2 := by
    obtain ⟨hx₀, hy₀, hxy, _⟩ := hline x hx hx'
    obtain ⟨ht₀,ht₁,he⟩ := ht i i' j j' k k'
    exact h.meanD_bounds hx₀ hy₀ ht₀ (by linarith only [hxy,ht₁,hT,hℓ])
      (he.trans (mul_le_of_le_one_left ht₀.le hd))
  have hc (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ L) (i : ℕ) (i' : i < N)
      (j : ℕ) (j' : j < N) (k : ℕ) (k' : k ≤ K) :
      0 ≤ c x i j k ∧ c x i j k ≤
        (1+r) * (g x i (j+1) k - g x i j k) + r * (g x i j k - g x (i+1) j k) +
        (g x i j k - g (x+t i j k) i j k) + 5*d := by
    obtain ⟨hx₀, hy₀, hxy, _⟩ := hline x hx hx'
    obtain ⟨ht₀,ht₁,he⟩ := ht i i'.le j j'.le k k'
    unfold g c
    rw [hi, hj, ← add_assoc X, mul_add m x, ← add_assoc Y]
    exact h.step hx₀ hy₀ ht₀ hseg.slope.1 hr hr₀ hrd he
      (by linarith only [hxy,ht₁,hT,hℓ,mul_le_of_le_one_left ht₀.le hr'])
  have ht' (i : ℕ) (i' : i < N) (j : ℕ) (j' : j < N) (k : ℕ) (k' : k ≤ K) :
      0 ≤ t i j k ∧ t i j k ≤ T :=
    ⟨(ht i i'.le j j'.le k k').1.le, (ht i i'.le j j'.le k k').2.1⟩
  obtain ⟨x,i,j,hx,hx',i',j',hc'⟩ := simultaneous hN hr₀.le hr' t ht' g c hg hc
  refine ⟨x, i, j, hx, hx'.trans hsize, i', j', fun k k' => ?_⟩
  obtain ⟨hx₀, hy₀, hxy, _⟩ := hline x hx hx'
  obtain ⟨ht₀,ht₁,_⟩ := ht i i'.le j j'.le k k'
  have hdef := h.defect_bounds hx₀ (add_nonneg hy₀ (mul_nonneg hseg.slope.1 ht₀.le))
    ht₀.le (by linarith only [hxy,ht₁,hT,hℓ,mul_le_of_le_one_left ht₀.le hseg.slope.2])
  have hc₀ := (div_le_iff₀ ht₀).mp ((hc' k k').trans hcost)
  linarith only [hdef.2,hc₀]

end Projective.Ray
