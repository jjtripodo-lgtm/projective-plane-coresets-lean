module

public import Packing
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Packing with no prescribed vertical coordinate

At each site use a largest component of the gradient as the vertical
coordinate. Its sign orients the vertical axis, and its absolute value
normalizes the Taylor inequality. The resulting slopes have components
bounded by one. Only the vertical coordinate needs a fixed subdivision.
-/

noncomputable section
namespace Projective.Packing

variable {n : ℕ}

private def signOfChart (b : Bool) : ℝ := if b then 1 else -1

private theorem sign_abs (b : Bool) : |signOfChart b| = 1 := by
  cases b <;> simp [signOfChart]

private def InChart (p : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (b : Bool) : Prop :=
  0 < |p k| ∧ p k = |p k| * signOfChart b ∧ ∀ j, |p j| ≤ |p k|

private theorem chart_exists {p : Fin (n + 1) → ℝ} (hp : 1 ≤ sqLen p) :
    ∃ k b, InChart p k b := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => |p j|)
    Finset.univ_nonempty
  have hmax : ∀ j, |p j| ≤ |p k| := fun j => hk j (Finset.mem_univ j)
  have hpos : 0 < |p k| := by
    by_contra! h
    have hz : p = 0 := funext fun j => abs_nonpos_iff.mp ((hmax j).trans h)
    simp [hz, sqLen] at hp
    linarith only [hp]
  rcases le_total 0 (p k) with h | h
  · exact ⟨k, true, hpos, by simp [signOfChart, abs_of_nonneg h], hmax⟩
  · exact ⟨k, false, hpos, by simp [signOfChart, abs_of_nonpos h], hmax⟩

private def horiz (k : Fin (n + 1)) (y : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun j => y (k.succAbove j)

private def vert (k : Fin (n + 1)) (b : Bool) (y : Fin (n + 1) → ℝ) : ℝ :=
  signOfChart b * y k

private def slope (k : Fin (n + 1)) (p : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun j => p (k.succAbove j) / |p k|

private theorem slope_bound {p : Fin (n + 1) → ℝ} {k : Fin (n + 1)} {b : Bool}
    (h : InChart p k b) : sqLen (slope k p) ≤ n := by
  calc
    _ ≤ ∑ _j : Fin n, (1 : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [sq_le_sq, abs_one, slope, abs_div, abs_abs, div_le_one h.1]
      exact h.2.2 _
    _ = _ := by simp

private theorem chart_sqLen (k : Fin (n + 1)) (b : Bool) (y z : Fin (n + 1) → ℝ) :
    sqLen (z - y) = sqLen (horiz k z - horiz k y) + (vert k b z - vert k b y) ^ 2 := by
  have hs : (signOfChart b) ^ 2 = 1 := by rw [← sq_abs, sign_abs, one_pow]
  unfold sqLen vert
  rw [Fin.sum_univ_succAbove _ k, ← mul_sub, mul_pow, hs, one_mul, add_comm]
  rfl

private theorem chart_dot {p : Fin (n + 1) → ℝ} {k : Fin (n + 1)} {b : Bool}
    (h : InChart p k b) (y z : Fin (n + 1) → ℝ) :
    dot p (z - y) =
      |p k| * (vert k b z - vert k b y + dot (slope k p) (horiz k z - horiz k y)) := by
  unfold dot vert
  rw [Fin.sum_univ_succAbove _ k, mul_add, Finset.mul_sum]
  congr 1
  · rw [← mul_sub, ← mul_assoc, ← h.2.1]
    rfl
  · apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, slope, mul_div_cancel₀ _ h.1.ne']
    rfl

private theorem chart_taylor {p : Fin (n + 1) → ℝ} {k : Fin (n + 1)} {b : Bool}
    (h : InChart p k b) {y z : Fin (n + 1) → ℝ} {Q C t : ℝ}
    (hQ : 0 < Q) (hp : ∀ j, |p j| ≤ Q) (hlen : 1 ≤ sqLen p)
    (htay : t ^ 2 - C * sqLen (z - y) ≤ dot p (z - y)) :
    t ^ 2 / Q - ((n + 1 : ℝ) * Q * |C|) *
      (sqLen (horiz k z - horiz k y) + (vert k b z - vert k b y) ^ 2) ≤
      vert k b z - vert k b y + dot (slope k p) (horiz k z - horiz k y) := by
  have hlow : 1 ≤ |p k| * ((n + 1 : ℝ) * Q) := by
    calc
      _ ≤ sqLen p := hlen
      _ ≤ ∑ _j : Fin (n + 1), |p k| * Q := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs, sq]
        exact mul_le_mul (h.2.2 j) (hp j) (abs_nonneg _) h.1.le
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
        ring
  have hC : C ≤ |p k| * ((n + 1 : ℝ) * Q * |C|) := by
    rw [← mul_assoc]
    exact (le_abs_self C).trans (le_mul_of_one_le_left (abs_nonneg _) hlow)
  have hmargin : |p k| * (t ^ 2 / Q) ≤ t ^ 2 := by
    calc
      _ ≤ Q * (t ^ 2 / Q) := mul_le_mul_of_nonneg_right (hp k) (div_nonneg (sq_nonneg _) hQ.le)
      _ = _ := mul_div_cancel₀ _ hQ.ne'
  apply (mul_le_mul_iff_right₀ h.1).mp
  rw [← chart_sqLen, ← chart_dot h, mul_sub, ← mul_assoc]
  exact (sub_le_sub hmargin (mul_le_mul_of_nonneg_right hC (sqLen_nonneg _))).trans htay

/-- Extract a uniform power bound from the floor in the local packing estimate. -/
private theorem scaled_local_count (n : ℕ) {R Q K : ℝ}
    (hR : 0 ≤ R) (hQ : 0 < Q) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ι : Type) [Fintype ι] (y p : ι → Fin n → ℝ)
      (v : ι → ℝ) (t : ℝ), 0 < t → t ≤ 1 → (∀ i k, |y i k| ≤ R) →
      (∀ i, sqLen (p i) ≤ n) →
      (∀ i j, i ≠ j → 4 * K * |v j - v i| ≤ 1) →
      (∀ i j, i ≠ j → t ^ 2 / Q - K * (sqLen (y j - y i) + (v j - v i) ^ 2) ≤
        v j - v i + dot (p i) (y j - y i)) →
      (Fintype.card ι : ℝ) ≤ B * (1 / t) ^ n := by
  let D : ℝ := 1 + 2 * K * (2 * n + 2)
  let W : ℝ := 2 * (|D| * R + √(n : ℝ)) * √(Q * (n + 1 : ℝ))
  have hW : 0 ≤ W := by unfold W; positivity
  refine ⟨(W + 1) ^ n, by positivity, ?_⟩
  intro ι _ y p v t ht ht' hy hp hsmall htay
  have hc := local_count y p v (div_pos (pow_pos ht 2) hQ) hK hy hp hsmall htay
    (le_refl D)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_pow, Nat.cast_succ, div_div, Real.sqrt_div (sq_nonneg t),
    Real.sqrt_sq ht.le, div_div_eq_mul_div, ← mul_pow]
  change ((⌊W / t⌋₊ : ℝ) + 1) ^ n ≤ ((W + 1) * (1 / t)) ^ n
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc, mul_one, add_div]
  exact add_le_add (Nat.floor_le (div_nonneg hW ht.le)) ((le_div_iff₀ ht).mpr (by simpa using ht'))

private theorem bounded_fibers {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (f : ι → α) {M : ℝ} (h : ∀ a, (Fintype.card {i // f i = a} : ℝ) ≤ M) :
    (Fintype.card ι : ℝ) ≤ Fintype.card α * M := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _a : α, M := Finset.sum_le_sum fun a _ => h a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- An ambient family with bounded sites, bounded gradients of length at least
one, and a quadratic Taylor margin has packing exponent one below the ambient
dimension. All constants are independent of the family and of the scale. -/
public theorem vector_pack (n : ℕ) (R P C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ι : Type) [Fintype ι] (y p : ι → Fin (n + 1) → ℝ)
      (t : ℝ), 0 < t → t ≤ 1 → (∀ i k, |y i k| ≤ R) → (∀ i k, |p i k| ≤ P) →
      (∀ i, 1 ≤ sqLen (p i)) →
      (∀ i j, i ≠ j → t ^ 2 - C * sqLen (y j - y i) ≤ dot (p i) (y j - y i)) →
      (Fintype.card ι : ℝ) ≤ B * (1 / t) ^ n := by
  let Q := |P| + 1
  let K := (n + 1 : ℝ) * Q * |C|
  have hQ : 0 < Q := by unfold Q; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨B, hB, hlocal⟩ := scaled_local_count n (abs_nonneg R) hQ hK
  let δ := 1 / (4 * K + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hmesh : 4 * K * δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    linarith
  let Label := Fin (n + 1) × Bool × Fin (⌊2 * |R| / δ⌋₊ + 1)
  have hcard : 0 < (Fintype.card Label : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨Fintype.card Label * B, mul_pos hcard hB, ?_⟩
  intro ι _ y p t ht ht' hy hp hlen htay
  have hy' : ∀ i k, |y i k| ≤ |R| := fun i k => (hy i k).trans (le_abs_self R)
  have hp' : ∀ i k, |p i k| ≤ Q := fun i k =>
    (hp i k).trans ((le_abs_self P).trans (le_add_of_nonneg_right zero_le_one))
  choose axis side haxis using fun i => chart_exists (hlen i)
  let v (i : ι) := vert (axis i) (side i) (y i)
  have hv (i : ι) : |v i| ≤ |R| := by
    rw [show v i = signOfChart (side i) * y i (axis i) from rfl, abs_mul, sign_abs, one_mul]
    exact hy' i _
  let label : ι → Label := fun i =>
    ⟨axis i, side i, ⌊(v i + |R|) / δ⌋₊, by
      apply Nat.lt_succ_of_le
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right (by linarith only [le_of_abs_le (hv i)]) hδ.le⟩
  rw [mul_assoc]
  apply bounded_fibers label
  rintro ⟨k, b, c⟩
  let I := {i // label i = (k, b, c)}
  have inFiber (i : I) :
      InChart (p i.val) k b ∧ vert k b (y i.val) = v i.val ∧
        ⌊(v i.val + |R|) / δ⌋₊ = c.val := by
    obtain ⟨a, ha⟩ := i
    have hk : axis a = k := congrArg Prod.fst ha
    have hb : side a = b := congrArg (fun x : Label => x.2.1) ha
    change InChart (p a) k b ∧ vert k b (y a) = v a ∧ ⌊(v a + |R|) / δ⌋₊ = c.val
    rw [← hk, ← hb]
    exact ⟨haxis _, rfl, congrArg (fun x : Label => x.2.2.val) ha⟩
  apply hlocal I (fun i => horiz k (y i.val)) (fun i => slope k (p i.val))
    (fun i => vert k b (y i.val)) t ht ht'
  · exact fun i j => hy' i.val (k.succAbove j)
  · exact fun i => slope_bound (inFiber i).1
  · intro i j _
    rw [(inFiber j).2.1, (inFiber i).2.1]
    have hs := same_cell hδ (hv j.val) (hv i.val) ((inFiber j).2.2.trans (inFiber i).2.2.symm)
    exact (mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq hs hδ.le)
      (by positivity : 0 ≤ 4 * K)).trans hmesh
  · intro i j hij
    exact chart_taylor (inFiber i).1 hQ (hp' i.val) (hlen i.val)
      (htay i.val j.val (fun h => hij (Subtype.ext h)))

#print axioms vector_pack

end Projective.Packing
