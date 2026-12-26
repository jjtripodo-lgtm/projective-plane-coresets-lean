module

public import Translate
public import Shells
public import Cells

/-!
# Counting the lines in the finite two-point estimate

A ball count for the slope and intercept grids controls the number of lines
incident to one or two points. The estimate applies to arbitrary finite subsets
of the grid product. Its constants allow the lattice mesh to be absorbed into
the parameter M. We sum with counting measure throughout.
-/

@[expose] public section
noncomputable section
namespace Projective.HighLow

open Finset
open scoped Classical

variable {K : Type} [RCLike K]

/-- A bound on the number of grid sites in each field ball of radius at least r. -/
def GridCount (U : Finset K) (h : ℕ) (M r : ℝ) : Prop :=
  ∀ x : K, ∀ R : ℝ, r ≤ R →
    ((U.filter fun y => ‖x - y‖ ≤ R).card : ℝ) ≤ (M * R) ^ h

/-- The lines need only lie in the product of two grids. -/
structure LineGrid (S : Finset (K × K)) (h : ℕ) (M r : ℝ) : Prop where
  pos : 0 < M
  radius : 0 < r
  small : r ≤ 1
  grids : ∃ U V : Finset K, S ⊆ U ×ˢ V ∧ GridCount U h M r ∧ GridCount V h M r

variable {S : Finset (K × K)} {h : ℕ} {M r D T : ℝ}
  {a b a' b' u v : K} {φ : K → ℝ}

theorem GridCount.mono {U : Finset K} {ρ : ℝ} (hu : GridCount U h M ρ) (hr : ρ ≤ r) :
    GridCount U h M r := fun x R hR => hu x R (hr.trans hR)

/-- Restrict the slope to one ball, then the intercept to a ball depending on the slope. -/
theorem LineGrid.card_le (G : LineGrid S h M r) (Z : Finset (K × K)) (hz : Z ⊆ S)
    (x : K) (y : K → K) {R W : ℝ} (hR : r ≤ R) (hW : r ≤ W)
    (hs : ∀ z ∈ Z, ‖x - z.1‖ ≤ R ∧ ‖y z.1 - z.2‖ ≤ W) :
    (Z.card : ℝ) ≤ (M * R) ^ h * (M * W) ^ h := by
  obtain ⟨U, V, hsub, hU, hV⟩ := G.grids
  let U' := U.filter fun c => ‖x - c‖ ≤ R
  have hu : Set.MapsTo Prod.fst (↑Z : Set (K × K)) (↑U' : Set K) := by
    intro z hzl
    exact mem_filter.mpr ⟨(mem_product.mp (hsub (hz hzl))).1, (hs z hzl).1⟩
  have hv (c : K) : ((Z.filter fun z => z.1 = c).card : ℝ) ≤ (M * W) ^ h := by
    let V' := V.filter fun d => ‖y c - d‖ ≤ W
    have hle : (Z.filter fun z => z.1 = c).card ≤ V'.card := by
      apply card_le_card_of_injOn Prod.snd
      · intro z hzl
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hzl
        exact mem_filter.mpr ⟨(mem_product.mp (hsub (hz h₁))).2, h₂ ▸ (hs z h₁).2⟩
      · intro z hz₁ w hw₁ he
        exact Prod.ext ((mem_filter.mp hz₁).2.trans (mem_filter.mp hw₁).2.symm) he
    exact (Nat.cast_le.mpr hle).trans (hV (y c) W hW)
  have hp := G.pos
  have hw := G.radius.trans_le hW
  rw [card_eq_sum_card_fiberwise hu, Nat.cast_sum]
  calc
    _ ≤ ∑ _c ∈ U', (M * W) ^ h := sum_le_sum (fun c _ => hv c)
    _ = (U'.card : ℝ) * (M * W) ^ h := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hU x R hR) (by positivity)

/-- Simultaneous incidence forces a ball of slopes even in the complex plane. -/
theorem residual_slope_ball {R : ℝ} (ha : a ≠ a') {z : K × K}
    (hp : ‖evalAt a b z‖ ≤ R) (hq : ‖evalAt a' b' z‖ ≤ R) :
    ‖(b - b') / (a - a') - z.1‖ ≤ (2 * R) / ‖a - a'‖ := by
  rw [div_sub' (sub_ne_zero.mpr ha), norm_div,
    show b - b' - (a - a') * z.1 = evalAt a b z - evalAt a' b' z by
      unfold evalAt
      ring]
  exact div_le_div_of_nonneg_right
    (by linarith only [norm_sub_le (evalAt a b z) (evalAt a' b' z), hp, hq]) (norm_nonneg _)

/-- The simultaneous incidence count for residuals of radius T r. -/
theorem LineGrid.two_points (G : LineGrid S h M r) (hT : 1 ≤ T)
    (ha : r ≤ ‖a - a'‖) (ht : ‖a - a'‖ ≤ 2 * T) (b b' : K) :
    ((S.filter fun z => ‖evalAt a b z‖ ≤ T * r ∧
      ‖evalAt a' b' z‖ ≤ T * r).card : ℝ) ≤
      (M * (2 * (T * r) / ‖a - a'‖)) ^ h * (M * (T * r)) ^ h := by
  have hx := G.radius.trans_le ha
  have hr : r ≤ 2 * (T * r) / ‖a - a'‖ := (le_div_iff₀ hx).mpr
    (by linarith only [mul_le_mul_of_nonneg_left ht G.radius.le])
  apply G.card_le _ (filter_subset _ _) ((b - b') / (a - a')) (fun c => b - c * a) hr
    (le_mul_of_one_le_left G.radius.le hT)
  intro z hz
  obtain ⟨hp, hq⟩ := (mem_filter.mp hz).2
  exact ⟨residual_slope_ball (sub_ne_zero.mp (norm_pos_iff.mp hx)) hp hq, hp⟩

/-- A single residual restriction with a bounded slope. -/
theorem LineGrid.one_point (G : LineGrid S h M r) {R : ℝ} (hR : r ≤ R) (hT : 1 ≤ T)
    (a b : K) :
    ((S.filter fun z => ‖z.1‖ ≤ R ∧ ‖evalAt a b z‖ ≤ T * r).card : ℝ) ≤
      (M * R) ^ h * (M * (T * r)) ^ h := by
  apply G.card_le _ (filter_subset _ _) 0 (fun c => b - c * a) hR
    (le_mul_of_one_le_left G.radius.le hT)
  intro z hz
  obtain ⟨hp, hq⟩ := (mem_filter.mp hz).2
  exact ⟨by simpa using hp, hq⟩

/-- Common bounds for the cutoff and for the shifted residuals. -/
structure CutoffAt (φ : K → ℝ) (D T r B : ℝ) : Prop where
  Dpos : 0 < D
  large : D + 1 ≤ T
  Bnn : 0 ≤ B
  bound : ∀ x, |φ x| ≤ B
  supp : ∀ x, φ x ≠ 0 → ‖x‖ ≤ T * r

variable {B A : ℝ}

theorem CutoffAt.one (P : CutoffAt φ D T r B) : 1 ≤ T := by
  linarith only [P.Dpos, P.large]

theorem CutoffAt.pos (P : CutoffAt φ D T r B) : 0 < T :=
  zero_lt_one.trans_le P.one

theorem CutoffAt.slope (P : CutoffAt φ D T r B) {c : K} (hc : eta D c ≠ 0) :
    ‖c‖ ≤ T := by
  have he : ‖c‖ ^ 2 < D := lt_of_not_ge fun hh => hc (eta_zero hh)
  linarith only [P.large, he, sq_nonneg (‖c‖ - 1 / 2)]

def diffAt (φ : K → ℝ) (a b u : K) (z : K × K) : ℝ :=
  φ (evalAt a b z - u) - φ (evalAt a b z)

def pairTerm (φ : K → ℝ) (D : ℝ) (a b a' b' u v : K) (z : K × K) : ℝ :=
  eta D z.1 * (diffAt φ a b u z * diffAt φ a' b' v z)

theorem CutoffAt.diff_bound (P : CutoffAt φ D T r B) (a b u : K) (z : K × K) :
    |diffAt φ a b u z| ≤ 2 * B := by
  unfold diffAt
  exact (abs_sub _ _).trans (by linarith only [P.bound (evalAt a b z - u), P.bound (evalAt a b z)])

theorem CutoffAt.diff_support (P : CutoffAt φ D T r B) (hu : ‖u‖ ≤ T * r)
    {z : K × K} (hn : diffAt φ a b u z ≠ 0) : ‖evalAt a b z‖ ≤ 2 * T * r := by
  by_cases he : φ (evalAt a b z) = 0
  · have h' : φ (evalAt a b z - u) ≠ 0 := by simpa only [diffAt, he, sub_zero] using hn
    linarith only [P.supp _ h', hu, norm_le_norm_sub_add (evalAt a b z) u]
  · linarith only [P.supp _ he, hu, norm_nonneg u]

theorem CutoffAt.pair_support (P : CutoffAt φ D T r B)
    (hu : ‖u‖ ≤ T * r) (hv : ‖v‖ ≤ T * r)
    {z : K × K} (hn : pairTerm φ D a b a' b' u v z ≠ 0) :
    ‖z.1‖ ≤ T ∧ ‖evalAt a b z‖ ≤ 2 * T * r ∧ ‖evalAt a' b' z‖ ≤ 2 * T * r := by
  unfold pairTerm at hn
  obtain ⟨hc, h⟩ := mul_ne_zero_iff.mp hn
  exact ⟨P.slope hc, P.diff_support hu (mul_ne_zero_iff.mp h).1,
    P.diff_support hv (mul_ne_zero_iff.mp h).2⟩

/-- Vertical support comes from the original, untransformed summand. -/
theorem CutoffAt.vertical (P : CutoffAt φ D T r B)
    (hu : ‖u‖ ≤ T * r) (hv : ‖v‖ ≤ T * r)
    {z : K × K} (hn : pairTerm φ D a b a' b' u v z ≠ 0) :
    ‖b - b'‖ ≤ 5 * T * max r ‖a - a'‖ := by
  obtain ⟨hc, hp, hq⟩ := P.pair_support hu hv hn
  have he : b - b' = (evalAt a b z - evalAt a' b' z) + z.1 * (a - a') := by
    unfold evalAt
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have h₁ := mul_le_mul_of_nonneg_right hc (norm_nonneg (a - a'))
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right r ‖a - a'‖) P.pos.le
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left r ‖a - a'‖) P.pos.le
  linarith only [h₁, h₂, h₃, hp, hq, norm_sub_le (evalAt a b z) (evalAt a' b' z)]

omit [RCLike K] in
private theorem sum_on_support (Z : Finset (K × K)) (hz : Z ⊆ S)
    (f : K × K → ℝ) (hs : ∀ z ∈ S, f z ≠ 0 → z ∈ Z)
    {U V : ℝ} (hu : (Z.card : ℝ) ≤ U) (hv : 0 ≤ V) (hb : ∀ z, |f z| ≤ V) :
    ∑ z ∈ S, |f z| ≤ U * V := by
  have he : ∑ z ∈ Z, |f z| = ∑ z ∈ S, |f z| := by
    apply sum_subset hz
    intro z hm hn
    exact abs_eq_zero.mpr (by_contra fun hne => hn (hs z hm hne))
  rw [← he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu hv)
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun z _ => hb z)

/-- One-point estimate. No separation of the two horizontal coordinates is required. -/
theorem LineGrid.near_bound (G : LineGrid S h M r) (P : CutoffAt φ D T r B)
    (hu : ‖u‖ ≤ T * r) (hv : ‖v‖ ≤ T * r) (a b a' b' : K) :
    |∑ z ∈ S, pairTerm φ D a b a' b' u v z| ≤
      (M * T) ^ h * (M * (2 * T * r)) ^ h * (D ^ 2 * (2 * B) ^ 2) := by
  have ht : 1 ≤ 2 * T := by linarith only [P.one]
  have hc := G.one_point (G.small.trans P.one) ht a b
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_on_support _ (filter_subset _ _) _ ?_ hc (by positivity) ?_
  · intro z hz hn
    obtain ⟨h₁, h₂, _⟩ := P.pair_support hu hv hn
    exact mem_filter.mpr ⟨hz, h₁, h₂⟩
  · intro z
    rw [pairTerm, abs_mul, abs_of_nonneg (eta_nonneg _ _), abs_mul, sq (2 * B)]
    have hb := P.Bnn
    exact mul_le_mul (eta_le P.Dpos.le _) (mul_le_mul
      (P.diff_bound _ _ _ _) (P.diff_bound _ _ _ _) (abs_nonneg _) (by positivity))
      (by positivity) (sq_nonneg _)

/-- Counting the simultaneous incidences left over by the two translations. -/
theorem LineGrid.block_bound (G : LineGrid S h M r) (P : CutoffAt φ D T r B)
    (ha : r ≤ ‖a - a'‖) (ht : ‖a - a'‖ ≤ 2 * T) (b b' : K) :
    ∑ z ∈ S, |block φ a b a' b' 0 0 z| ≤
      (M * (2 * (T * r) / ‖a - a'‖)) ^ h * (M * (T * r)) ^ h * B ^ 2 := by
  refine sum_on_support _ (filter_subset _ _) _ ?_ (G.two_points P.one ha ht b b')
    (sq_nonneg _) ?_
  · intro z hz hn
    simp only [block, sub_zero] at hn
    obtain ⟨hp, hq⟩ := mul_ne_zero_iff.mp hn
    exact mem_filter.mpr ⟨hz, P.supp _ hp, P.supp _ hq⟩
  · intro z
    simp only [block, sub_zero, abs_mul, sq]
    exact mul_le_mul (P.bound _) (P.bound _) (abs_nonneg _) P.Bnn

/-- With counting measure the scale of this bound is M^(2h) r^h B². -/
def pairBudget (h : ℕ) (M r D T B : ℝ) : ℝ :=
  (M * T) ^ h * (M * (2 * T * r)) ^ h *
    (D ^ 2 * (2 * B) ^ 2 + cutoffCoeff D T * T ^ 2 * B ^ 2)

theorem pairBudget_nonneg (h : ℕ) (B : ℝ) (hm : 0 ≤ M) (hr : 0 ≤ r) (hd : 0 < D)
    (ht : 0 ≤ T) : 0 ≤ pairBudget h M r D T B := by
  have hp := cutoffCoeff_pos hd T
  unfold pairBudget
  positivity

/-- Two-point estimate including the cancellation in the translated sums. -/
theorem LineGrid.far_bound (G : LineGrid S h M r) (P : CutoffAt φ D T r B)
    (ha : r ≤ ‖a - a'‖) (ht : ‖a - a'‖ ≤ 2 * T)
    (hu : ‖u‖ ≤ T * r) (hv : ‖v‖ ≤ T * r)
    (h₁ : Covers S φ D a b a' b' u v) (h₂ : Covers S φ D a b a' b' u 0)
    (h₃ : Covers S φ D a b a' b' 0 v) :
    |∑ z ∈ S, pairTerm φ D a b a' b' u v z| ≤
      pairBudget h M r D T B * (r / ‖a - a'‖) ^ (h + 2) := by
  have hpos := cutoffCoeff_pos P.Dpos T
  have hM := G.pos
  have hr := G.radius
  have hT := P.pos
  apply (kernel_pair_bound P.Dpos hT.le hr ha hu hv h₁ h₂ h₃).trans
  apply (mul_le_mul_of_nonneg_left (G.block_bound P ha ht b b') (by positivity :
    0 ≤ cutoffCoeff D T * T ^ 2 * (r / ‖a - a'‖) ^ 2)).trans
  calc
    _ = (M * T) ^ h * (M * (2 * T * r)) ^ h *
        (cutoffCoeff D T * T ^ 2 * B ^ 2) * (r / ‖a - a'‖) ^ (h + 2) := by
      simp only [pow_add, div_pow, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
      (by positivity)

/-- A common estimate for an entire shell, including the innermost one. -/
theorem LineGrid.pair_bound (G : LineGrid S h M r) (P : CutoffAt φ D T r B)
    (hA : 1 ≤ A) (ha : A * r ≤ max r ‖a - a'‖) (ht : ‖a - a'‖ ≤ 2 * T)
    (hu : ‖u‖ ≤ T * r) (hv : ‖v‖ ≤ T * r)
    (hc : r ≤ ‖a - a'‖ → Covers S φ D a b a' b' u v ∧
      Covers S φ D a b a' b' u 0 ∧ Covers S φ D a b a' b' 0 v) :
    |∑ z ∈ S, pairTerm φ D a b a' b' u v z| ≤
      pairBudget h M r D T B / A ^ (h + 2) := by
  have hr := G.radius
  have hM := G.pos
  have hT := P.pos
  rcases le_total r ‖a - a'‖ with hs | hs
  · obtain ⟨h₁, h₂, h₃⟩ := hc hs
    rw [max_eq_right hs] at ha
    have hp := hr.trans_le hs
    have hq : r / ‖a - a'‖ ≤ 1 / A := by
      rw [div_le_div_iff₀ hp (zero_lt_one.trans_le hA), one_mul, mul_comm r]
      exact ha
    apply (G.far_bound P hs ht hu hv h₁ h₂ h₃).trans
    have hi := pow_le_pow_left₀ (div_nonneg hr.le hp.le) hq (h + 2)
    rw [div_pow (1 : ℝ), one_pow] at hi
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hi
      (pairBudget_nonneg h B hM.le hr.le P.Dpos hT.le)
  · rw [max_eq_left hs] at ha
    have he : A = 1 := le_antisymm ((mul_le_mul_iff_left₀ hr).mp
      (by simpa only [one_mul] using ha)) hA
    rw [he, one_pow, div_one]
    have hp := cutoffCoeff_pos P.Dpos T
    exact (G.near_bound P hu hv a b a' b').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

variable {ι σ : Type} [Fintype σ]

/-- An arbitrary convex average of signed residual differences, including
the uniform average over the sign vectors of a dyadic subdivision. -/
def weightedDiff (φ : K → ℝ) (a b : ι → K) (w : σ → ℝ) (u : ι → σ → K)
    (i : ι) (z : K × K) : ℝ :=
  ∑ k, w k * diffAt φ (a i) (b i) (u i k) z

theorem kernel_weightedDiff (S : Finset (K × K)) (D : ℝ) (φ : K → ℝ)
    (a b : ι → K) (w : σ → ℝ) (u : ι → σ → K) (i j : ι) :
    kernel (fun z : S => eta D z.val.1) (fun l z => weightedDiff φ a b w u l z.val) i j =
      ∑ k, w k * ∑ l, w l *
        ∑ z ∈ S, pairTerm φ D (a i) (b i) (a j) (b j) (u i k) (u j l) z := by
  let f (z : K × K) := eta D z.1 * weightedDiff φ a b w u i z * weightedDiff φ a b w u j z
  have he (z : K × K) : f z =
      ∑ k, w k * ∑ l, w l * pairTerm φ D (a i) (b i) (a j) (b j) (u i k) (u j l) z := by
    unfold f weightedDiff
    rw [mul_sum _ _ (eta D z.1), sum_mul]
    apply sum_congr rfl
    intro k _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro l _
    unfold pairTerm
    ring
  change ∑ z : S, f z.val = _
  rw [← sum_subtype S (fun _ => Iff.rfl) f]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl ?_
  intro l _
  rw [mul_sum]

private theorem abs_weighted {w f : σ → ℝ} (hw : ∀ k, 0 ≤ w k) (h₁ : ∑ k, w k = 1)
    (hf : ∀ k, |f k| ≤ B) : |∑ k, w k * f k| ≤ B := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k, w k * B := sum_le_sum fun k _ => by
      rw [abs_mul, abs_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_left (hf k) (hw k)
    _ = B := by rw [← sum_mul, h₁, one_mul]

variable {x y : ι → K} {w : σ → ℝ} {e : ι → σ → K} {i j : ι}

/-- These hypotheses need only hold for pairs outside the innermost scale. -/
def PairCovers (S : Finset (K × K)) (φ : K → ℝ) (D r : ℝ) (a b a' b' : K)
    (u v : σ → K) : Prop :=
  r ≤ ‖a - a'‖ → ∀ k l, Covers S φ D a b a' b' (u k) (v l) ∧
    Covers S φ D a b a' b' (u k) 0 ∧ Covers S φ D a b a' b' 0 (v l)

theorem LineGrid.weighted_bound (G : LineGrid S h M r) (P : CutoffAt φ D T r B)
    (hw : ∀ k, 0 ≤ w k) (h₁ : ∑ k, w k = 1)
    (he : ∀ i k, ‖e i k‖ ≤ T * r)
    (hA : 1 ≤ A) (ha : A * r ≤ max r ‖x i - x j‖) (ht : ‖x i - x j‖ ≤ 2 * T)
    (hc : PairCovers S φ D r (x i) (y i) (x j) (y j) (e i) (e j)) :
    |kernel (fun z : S => eta D z.val.1)
      (fun l z => weightedDiff φ x y w e l z.val) i j| ≤
      pairBudget h M r D T B / A ^ (h + 2) := by
  rw [kernel_weightedDiff]
  refine abs_weighted hw h₁ fun k => abs_weighted hw h₁ fun l => ?_
  exact G.pair_bound P hA ha ht (he i k) (he j l) (fun h' => hc h' k l)

theorem CutoffAt.kernel_support (P : CutoffAt φ D T r B)
    (he : ∀ i k, ‖e i k‖ ≤ T * r)
    (hn : kernel (fun z : S => eta D z.val.1)
      (fun l z => weightedDiff φ x y w e l z.val) i j ≠ 0) :
    ‖y i - y j‖ ≤ 5 * T * max r ‖x i - x j‖ := by
  by_contra h'
  rw [kernel_weightedDiff] at hn
  apply hn
  refine sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
  refine sum_eq_zero fun l _ => mul_eq_zero_of_right _ ?_
  exact sum_eq_zero fun z _ => by_contra fun hne => h' (P.vertical (he i k) (he j l) hne)

/-- A separated scalar grid has the required ball counts at or above its mesh.
The dimension in the exponent is one over the reals and two over the complex numbers. -/
theorem GridCount.of_separated {U : Finset K} {d : ℝ} (hd : 0 < d) (hr : d ≤ r)
    (hs : ∀ z ∈ U, ∀ w ∈ U, z ≠ w → d ≤ ‖z - w‖) :
    GridCount U (Cells.dim K) (13 / d) r := by
  intro x R hR
  let V := U.filter fun z => ‖x - z‖ ≤ R
  have ht : 0 < d / 5 := by positivity
  have hinj : Set.InjOn (Cells.tag (d / 5)) (↑V : Set K) := by
    intro z hz w hw he
    by_contra hn
    have h₁ := Cells.corner_error ht z
    have h₂ := Cells.corner_error ht w
    rw [he] at h₁
    have h₃ := hs z (mem_filter.mp hz).1 w (mem_filter.mp hw).1 hn
    have h₄ := norm_sub_le (z - (Cells.corner (d / 5) (Cells.tag (d / 5) w) : K))
      (w - (Cells.corner (d / 5) (Cells.tag (d / 5) w) : K))
    rw [sub_sub_sub_cancel_right] at h₄
    linarith only [hd, h₁, h₂, h₃, h₄]
  have hpos := hd.trans_le (hr.trans hR)
  change (V.card : ℝ) ≤ _
  rw [← card_image_of_injOn hinj]
  apply (Cells.grid_count V id ht hpos.le (o := x)
    (fun z hz => (norm_sub_rev _ _).trans_le (mem_filter.mp hz).2)).trans
  apply pow_le_pow_left₀ (by positivity)
  have h' := hr.trans hR
  field_simp
  linarith only [h']

variable [Fintype ι]

/-- Multiplicity is retained in the base-scale point concentration. -/
def PointBalls (x y : ι → K) (r C : ℝ) : Prop :=
  ∀ a b : K, ((univ.filter fun i => ‖x i - a‖ ≤ r ∧ ‖y i - b‖ ≤ r).card : ℝ) ≤ C

variable {C : ℝ}

theorem PointBalls.enlarged (H : PointBalls x y r C) (hr : 0 < r) (hC : 0 ≤ C)
    {A : ℝ} (hA : 1 ≤ A) {a b : K} (Z : Finset ι)
    (hz : ∀ j ∈ Z, ‖x j - a‖ ≤ A * r ∧ ‖y j - b‖ ≤ A * r) :
    (Z.card : ℝ) ≤ C * (7 * A) ^ (2 * Cells.dim K) := by
  let d := r / 2
  let L (j : ι) := (Cells.tag d (x j), Cells.tag d (y j))
  let W := Cells.tags d (A * r) a ×ˢ Cells.tags d (A * r) b
  have hd : 0 < d := half_pos hr
  have hw : Set.MapsTo L (↑Z : Set ι) (↑W : Set (Cells.Tag × Cells.Tag)) := by
    intro j hj
    exact mem_product.mpr ⟨Cells.mem_tags hd (hz j hj).1, Cells.mem_tags hd (hz j hj).2⟩
  have hc (k : Cells.Tag × Cells.Tag) : ((Z.filter fun j => L j = k).card : ℝ) ≤ C := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      (H (Cells.corner d k.1) (Cells.corner d k.2))
    intro j hj
    have he := (mem_filter.mp hj).2
    rw [← he]
    have hd' : 2 * d = r := by unfold d; ring
    exact mem_filter.mpr ⟨mem_univ _,
      (Cells.corner_error hd (x j)).trans hd'.le, (Cells.corner_error hd (y j)).trans hd'.le⟩
  have hA' := zero_lt_one.trans_le hA
  have hsize (z : K) : ((Cells.tags d (A * r) z).card : ℝ) ≤ (7 * A) ^ Cells.dim K := by
    apply (Cells.card_tags hd (by positivity) z).trans
    apply pow_le_pow_left₀ (by positivity)
    rw [show A * r / d = 2 * A by unfold d; field_simp]
    linarith only [hA]
  rw [card_eq_sum_card_fiberwise hw, Nat.cast_sum]
  apply (sum_le_card_nsmul _ _ _ (fun k _ => hc k)).trans
  rw [nsmul_eq_mul, mul_comm, show 2 * Cells.dim K = Cells.dim K + Cells.dim K by omega,
    pow_add, show W = _ ×ˢ _ from rfl, card_product, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hsize a) (hsize b) (by positivity)
    (by positivity)) hC

private theorem dyadic_window {z : ℝ} {s : ℕ} (hr : 0 < r) (h₁ : r ≤ z)
    (h₂ : z < 2 ^ s * r) : ∃ k < s, (2 : ℝ)^k * r ≤ z ∧ z < 2 * 2 ^ k * r := by
  obtain ⟨k, ha, hb⟩ := exists_nat_pow_near ((one_le_div hr).mpr h₁)
    (by norm_num : (1 : ℝ) < 2)
  have hk : k < s := by
    by_contra! hh
    exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh).trans ha))
      ((div_lt_iff₀ hr).mpr h₂)
  rw [pow_succ', div_lt_iff₀ hr] at hb
  exact ⟨k, hk, (le_div_iff₀ hr).mp ha, hb⟩

/-- The finite shell count times the bound for one shell. Here C is the
number of points in a ball of radius r, without probability normalization. -/
def rowBudget (s h : ℕ) (M r D T B C : ℝ) : ℝ :=
  s * ((C * (70 * T) ^ (2 * h)) * pairBudget h M r D T B)

variable {s : ℕ}

/-- Sum a row of the signed Gram matrix by grouping the indices into dyadic
shells. The concentration at just the base radius suffices. -/
theorem LineGrid.row_bound (G : LineGrid S (Cells.dim K) M r) (P : CutoffAt φ D T r B)
    (hw : ∀ k, 0 ≤ w k) (h₁ : ∑ k, w k = 1)
    (he : ∀ i k, ‖e i k‖ ≤ T * r)
    (hs : 2 * T < 2 ^ s * r) (hC : 0 ≤ C) (H : PointBalls x y r C)
    (hb : ∀ i, ‖x i‖ ≤ T ∧ ‖y i‖ ≤ T)
    (hc : ∀ i j, PairCovers S φ D r (x i) (y i) (x j) (y j) (e i) (e j)) (i : ι) :
    ∑ j, kernel (fun z : S => eta D z.val.1)
      (fun l z => weightedDiff φ x y w e l z.val) i j ≤
      rowBudget s (Cells.dim K) M r D T B C := by
  let f (j : ι) := kernel (fun z : S => eta D z.val.1)
    (fun l z => weightedDiff φ x y w e l z.val) i j
  let d (j : ι) := max (max r ‖x i - x j‖) (‖y i - y j‖ / (5 * T))
  let shell (k : ℕ) := univ.filter fun j => 2 ^ k * r ≤ d j ∧ d j < 2 * 2 ^ k * r
  have hr := G.radius
  have hT := P.pos
  have hT' : 1 ≤ 5 * T := by linarith only [P.one]
  have hT'' : 0 < 5 * T := by positivity
  have hx (j : ι) : ‖x i - x j‖ ≤ 2 * T := by
    linarith only [(hb i).1, (hb j).1, norm_sub_le (x i) (x j)]
  have hy (j : ι) : ‖y i - y j‖ ≤ 2 * T := by
    linarith only [(hb i).2, (hb j).2, norm_sub_le (y i) (y j)]
  have hdim : Cells.dim K ≤ 2 := by unfold Cells.dim; split <;> decide
  have hpow (k : ℕ) : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  refine shells f s (Cells.dim K) hdim shell (fun k => 2 ^ k)
    (C * (70 * T) ^ (2 * Cells.dim K)) (pairBudget (Cells.dim K) M r D T B)
    (by positivity) (pairBudget_nonneg _ _ G.pos.le hr.le P.Dpos hT.le)
    (fun k _ => hpow k) ?_ ?_ ?_
  · intro j
    have hlo : r ≤ d j := le_trans (le_max_left _ _) (le_max_left _ _)
    have hup : d j ≤ 2 * T := max_le (max_le (by linarith only [G.small, P.one]) (hx j))
      ((div_le_self (norm_nonneg _) hT').trans (hy j))
    obtain ⟨k, hk, hk₁, hk₂⟩ := dyadic_window hr hlo (hup.trans_lt hs)
    exact ⟨k, hk, mem_filter.mpr ⟨mem_univ _, hk₁, hk₂⟩⟩
  · intro k _
    have hp : 1 ≤ 10 * T * 2 ^ k := one_le_mul_of_one_le_of_one_le
      (by linarith only [P.one]) (hpow k)
    rw [mul_assoc C, ← mul_pow, show 70 * T * 2 ^ k = 7 * (10 * T * 2 ^ k) by ring]
    refine H.enlarged hr hC hp (a := x i) (b := y i) _ ?_
    intro j hj
    have hd := (mem_filter.mp hj).2.2.le
    have ha : ‖x i - x j‖ ≤ 2 * 2 ^ k * r :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hd
    have hb' : ‖y i - y j‖ ≤ 2 * 2 ^ k * r * (5 * T) :=
      (div_le_iff₀ hT'').mp ((le_max_right _ _).trans hd)
    rw [norm_sub_rev (x j), norm_sub_rev (y j)]
    exact ⟨by linarith only [ha,
      le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 * 2 ^ k * r by positivity) hT'],
      by linarith only [hb']⟩
  · intro k _ j hj
    by_cases hf : f j = 0
    · rw [hf, abs_zero]
      exact div_nonneg (pairBudget_nonneg _ _ G.pos.le hr.le P.Dpos hT.le) (by positivity)
    have hv : ‖y i - y j‖ ≤ 5 * T * max r ‖x i - x j‖ := P.kernel_support he hf
    have hh : d j = max r ‖x i - x j‖ :=
      max_eq_left ((div_le_iff₀ hT'').mpr (by rw [mul_comm]; exact hv))
    exact G.weighted_bound P hw h₁ he (hpow k) ((mem_filter.mp hj).2.1.trans hh.le)
      (hx j) (hc i j)

variable {c d : ι → K} {μ : ι → S → ℝ} {R W Y : ℝ}

/-- At most one unit of mass per line, spread at density at most W inside
a pair of radius R balls about its original slope and intercept. -/
structure SmoothLines (S : Finset (K × K)) (c d : ι → K) (μ : ι → S → ℝ)
    (R W : ℝ) : Prop where
  nonneg : ∀ i z, 0 ≤ μ i z
  mass : ∀ i, ∑ z, μ i z ≤ 1
  density : 0 ≤ W
  bound : ∀ i z, μ i z ≤ W
  support : ∀ i z, μ i z ≠ 0 → ‖c i - z.val.1‖ ≤ R ∧ ‖d i - z.val.2‖ ≤ R

def lineDensity (μ : ι → S → ℝ) (z : S) : ℝ := ∑ i, μ i z

theorem SmoothLines.density_bound (L : SmoothLines S c d μ R W) (H : PointBalls c d R C)
    (z : S) : lineDensity μ z ≤ C * W := by
  let U := univ.filter fun i => ‖c i - z.val.1‖ ≤ R ∧ ‖d i - z.val.2‖ ≤ R
  have he : ∑ i ∈ U, μ i z = lineDensity μ z := by
    apply sum_subset (subset_univ _)
    intro i _ hn
    exact by_contra fun hne => hn (mem_filter.mpr ⟨mem_univ _, L.support i z hne⟩)
  rw [← he]
  apply (sum_le_card_nsmul _ _ _ (fun i _ => L.bound i z)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (H z.val.1 z.val.2) L.density

theorem SmoothLines.square_bound (L : SmoothLines S c d μ R W) (hC : 0 ≤ C)
    (H : PointBalls c d R C) :
    ∑ z, (lineDensity μ z) ^ 2 ≤ C * W * Fintype.card ι := by
  have hm : ∑ z, lineDensity μ z ≤ Fintype.card ι := by
    unfold lineDensity
    rw [sum_comm]
    apply (sum_le_card_nsmul _ _ _ (fun i _ => L.mass i)).trans
    simp
  calc
    _ ≤ ∑ z, C * W * lineDensity μ z := by
      refine sum_le_sum fun z _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (L.density_bound H z)
        (sum_nonneg fun i _ => L.nonneg i z)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hm (mul_nonneg hC L.density)

theorem SmoothLines.eta_support (L : SmoothLines S c d μ R W) (hc : ∀ i, ‖c i‖ ≤ Y)
    (hD : (Y + R) ^ 2 + 1 ≤ D) {z : S} (hz : lineDensity μ z ≠ 0) :
    1 ≤ eta D z.val.1 := by
  have hex : ∃ i, μ i z ≠ 0 := by
    by_contra! hn
    exact hz (sum_eq_zero fun i _ => hn i)
  obtain ⟨i, hi⟩ := hex
  have hs := (L.support i z hi).1
  rw [norm_sub_rev] at hs
  have hb : ‖z.val.1‖ ≤ Y + R := by
    linarith only [hc i, hs, norm_le_norm_sub_add z.val.1 (c i)]
  exact one_le_eta ((add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) 1).trans hD)

variable {N : ℝ}

/-- The full finite energy bound after shell summation and line smoothing.
The weights have counting normalization, with no lattice-volume factors. -/
theorem LineGrid.response_bound (G : LineGrid S (Cells.dim K) M r) (P : CutoffAt φ D T r B)
    (hw : ∀ k, 0 ≤ w k) (h₁ : ∑ k, w k = 1)
    (he : ∀ i k, ‖e i k‖ ≤ T * r)
    (hs : 2 * T < 2 ^ s * r) (hC : 0 ≤ C) (H : PointBalls x y r C)
    (hb : ∀ i, ‖x i‖ ≤ T ∧ ‖y i‖ ≤ T)
    (hc : ∀ i j, PairCovers S φ D r (x i) (y i) (x j) (y j) (e i) (e j))
    (L : SmoothLines S c d μ R W) (hN : 0 ≤ N) (H' : PointBalls c d R N)
    (hd : ∀ i, ‖c i‖ ≤ Y) (hD : (Y + R) ^ 2 + 1 ≤ D) :
    |response (lineDensity μ) (fun l z => weightedDiff φ x y w e l z.val)| ≤
      Real.sqrt (N * W * Fintype.card ι *
        (Fintype.card ι * rowBudget s (Cells.dim K) M r D T B C)) :=
  energy _ (fun z : S => eta D z.val.1) _ _ _ (fun _ => eta_nonneg _ _)
    (fun _ => L.eta_support hd hD) (L.square_bound hN H')
    (G.row_bound P hw h₁ he hs hC H hb hc)

/-- After normalizing the cutoff and the line density, all powers of M cancel. -/
def comparisonCoeff (h : ℕ) (A D T : ℝ) : ℝ :=
  A ^ (2 * h) * (70 * T) ^ (2 * h) * (2 * T ^ 2) ^ h *
    (4 * D ^ 2 + cutoffCoeff D T * T ^ 2)

theorem cancel_grid_volume (s h : ℕ) (A C D N T n : ℝ) (hM : 0 < M) (hr : 0 < r) :
    N * (A / (M * r)) ^ (2 * h) * n *
      (n * rowBudget s h M r D T (1 / r ^ h) C) =
    comparisonCoeff h A D T * n ^ 2 * s * C * N / r ^ (3 * h) := by
  unfold comparisonCoeff rowBudget pairBudget
  simp only [Nat.mul_comm 2 h, Nat.mul_comm 3 h, pow_mul, div_pow, mul_pow, one_pow]
  field_simp
  ring

/-- For a normalized sharp cutoff, a line weight bounded by (A/(Mr))^(2h)
and arbitrary finite convex averaging, the only radius loss in the square
of the comparison is r^(−3h) times the number of dyadic shells. -/
theorem LineGrid.comparison (G : LineGrid S (Cells.dim K) M r)
    (P : CutoffAt φ D T r (1 / r ^ Cells.dim K))
    (hw : ∀ k, 0 ≤ w k) (h₁ : ∑ k, w k = 1)
    (he : ∀ i k, ‖e i k‖ ≤ T * r)
    (hs : 2 * T < 2 ^ s * r) (hC : 0 ≤ C) (H : PointBalls x y r C)
    (hb : ∀ i, ‖x i‖ ≤ T ∧ ‖y i‖ ≤ T)
    (hc : ∀ i j, PairCovers S φ D r (x i) (y i) (x j) (y j) (e i) (e j))
    (L : SmoothLines S c d μ R ((A / (M * r)) ^ (2 * Cells.dim K)))
    (hN : 0 ≤ N) (H' : PointBalls c d R N)
    (hd : ∀ i, ‖c i‖ ≤ Y) (hD : (Y + R) ^ 2 + 1 ≤ D) :
    |response (lineDensity μ) (fun l z => weightedDiff φ x y w e l z.val)| ≤
      Real.sqrt (comparisonCoeff (Cells.dim K) A D T *
        (Fintype.card ι : ℝ) ^ 2 * s * C * N / r ^ (3 * Cells.dim K)) := by
  have hb' := G.response_bound P hw h₁ he hs hC H hb hc L hN H' hd hD
  rw [cancel_grid_volume _ _ _ _ _ _ _ _ G.pos G.radius] at hb'
  exact hb'

end Projective.HighLow
