module

public import Model
public import Cover

/-!
# Transferring an isolation bound to a uniform upper exponent

The query net may depend on the input catalogue. The exponent and the threshold
for sufficiently small tolerances must be uniform in that catalogue.
-/

@[expose] public section

namespace Projective

/-- The upper inequality in Sharp, uniform in the original finite catalogue. -/
def Upper {S : Type*} (keeps : Finset S → Finset S → ℝ → Prop) (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ V : Finset S, V.Nonempty →
      ∃ T, keeps V T ε ∧ (T.card : ℝ) ≤ (1 / ε) ^ (p + η)

variable {Q S : Type*}

/-- Each query has a representative approximating all original costs. -/
def CostNet (cost : Q → S → ℝ) (V : Finset S) (U : Finset Q) (ε : ℝ) : Prop :=
  ∀ x, ∃ q ∈ U, ∀ s ∈ V, |cost x s - cost q s| ≤ ε / 4

/-- A polynomial bound on the number of representatives. -/
def PolynomialNets (cost : Q → S → ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ V : Finset S, V.Nonempty →
      ∃ U : Finset Q, CostNet cost V U ε ∧ (U.card : ℝ) ≤ (1 / ε) ^ D

/-- The factor incurred by the greedy cover is smaller than any fixed power. -/
def SmallNets (cost : Q → S → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ V : Finset S, V.Nonempty → ∃ U : Finset Q, CostNet cost V U ε ∧
      2 * ((Nat.log 2 U.card : ℝ) + 1) ≤ (1 / ε) ^ η

/-- Uniform bound on the size of a family with private minimizers at margin ε/2. -/
def IsolationBound (cost : Q → S → ℝ) (p : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ A : Finset Q, ∀ f : Q → S,
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → cost i (f i) + ε / 2 < cost i (f j)) →
        (A.card : ℝ) ≤ (1 / ε) ^ (p + η)

variable [Nonempty Q]

/-- Half of the exponent slack pays for isolation and half for greedy selection. -/
theorem upper_of_small_nets (cost : Q → S → ℝ) (p : ℝ)
    (hnet : SmallNets cost) (hiso : IsolationBound cost p) : Upper (Keeps cost) p := by
  intro η hη
  obtain ⟨r, hr, hsmall⟩ := hnet (η / 2) (half_pos hη)
  obtain ⟨s, hs, hbound⟩ := hiso (η / 2) (half_pos hη)
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro ε hε hcut V hV
  obtain ⟨hr', hs'⟩ := lt_min_iff.mp hcut
  obtain ⟨U, hU, hu⟩ := hsmall ε hε hr' V hV
  let M := ⌊(1 / ε) ^ (p + η / 2)⌋₊
  have hM : (M : ℝ) ≤ (1 / ε) ^ (p + η / 2) :=
    Nat.floor_le (Real.rpow_nonneg (one_div_pos.mpr hε).le _)
  obtain ⟨T, hsub, hne, hcard, hkeep⟩ := Cover.uniform_cover cost V U (M := M) hV hU
    (fun A f _ h => Nat.le_floor (hbound ε hε hs' A f h))
  refine ⟨T, ⟨hsub, hne, hkeep⟩, ?_⟩
  calc
    (T.card : ℝ) ≤ ((2 * M * (Nat.log 2 U.card + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = (M : ℝ) * (2 * ((Nat.log 2 U.card : ℝ) + 1)) := by push_cast; ring
    _ ≤ (1 / ε) ^ (p + η / 2) * (1 / ε) ^ (η / 2) :=
      mul_le_mul hM hu (by positivity) (by positivity)
    _ = (1 / ε) ^ (p + η) := by
      rw [← Real.rpow_add (one_div_pos.mpr hε), add_assoc, add_halves]

#print axioms upper_of_small_nets

/-- The binary logarithm of a quantity bounded by x^D contributes at most
a fixed multiple of x^a. A second factor x^a absorbs that multiple. -/
private theorem log_cost {n : ℕ} {x D a : ℝ}
    (hn : n ≠ 0) (hx : 0 < x) (hD : 0 < D) (ha : 0 < a)
    (hcard : (n : ℝ) ≤ x ^ D)
    (hlarge : 2 * (D / a / Real.log 2 + 1) ≤ x ^ a) :
    2 * ((Nat.log 2 n : ℝ) + 1) ≤ x ^ (a + a) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn
  have hlog := Real.log_le_log (by positivity) (hpow.trans hcard)
  rw [Real.log_pow, Real.log_rpow hx] at hlog
  have hbound : (Nat.log 2 n : ℝ) ≤ D / a / Real.log 2 * x ^ a := by
    calc
      (Nat.log 2 n : ℝ) ≤ D * (x ^ a / a) / Real.log 2 :=
        (le_div_iff₀ hl).mpr
          (hlog.trans (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx.le ha) hD.le))
      _ = D / a / Real.log 2 * x ^ a := by ring
  have hone : 1 ≤ x ^ a := by
    have hc : 0 < D / a / Real.log 2 := by positivity
    linarith only [hlarge, hc]
  calc
    2 * ((Nat.log 2 n : ℝ) + 1) ≤ 2 * (D / a / Real.log 2 * x ^ a + x ^ a) :=
      mul_le_mul_of_nonneg_left (add_le_add hbound hone) zero_le_two
    _ = 2 * (D / a / Real.log 2 + 1) * x ^ a := by ring
    _ ≤ x ^ a * x ^ a := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hx.le _)
    _ = x ^ (a + a) := (Real.rpow_add hx _ _).symm

/-- A polynomial cardinality bound implies the required logarithmic estimate. -/
theorem PolynomialNets.small {cost : Q → S → ℝ} (hnet : PolynomialNets cost) :
    SmallNets cost := by
  obtain ⟨D, hD, ε₀, hε₀, hpoly⟩ := hnet
  intro η hη
  let a := η / 2
  have ha : 0 < a := half_pos hη
  let C := 2 * (D / a / Real.log 2 + 1)
  have hC : 0 < C := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold C
    positivity
  refine ⟨min ε₀ (1 / (C ^ a⁻¹)), lt_min hε₀ (by positivity), ?_⟩
  intro ε hε hcut V hV
  obtain ⟨h₀, h₁⟩ := lt_min_iff.mp hcut
  obtain ⟨U, hU, hcard⟩ := hpoly ε hε h₀ V hV
  refine ⟨U, hU, ?_⟩
  obtain ⟨x⟩ := ‹Nonempty Q›
  obtain ⟨q, hq, _⟩ := hU x
  have hne := Finset.card_ne_zero.mpr (show U.Nonempty from ⟨q, hq⟩)
  have hx : C ^ a⁻¹ ≤ 1 / ε := by
    have h := one_div_lt_one_div_of_lt hε h₁
    rw [one_div_one_div] at h
    exact h.le
  have hlarge : C ≤ (1 / ε) ^ a := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) hx ha.le
    rw [Real.rpow_inv_rpow hC.le ha.ne'] at h
    exact h
  have h := log_cost hne (one_div_pos.mpr hε) hD ha hcard hlarge
  rw [show a + a = η from add_halves η] at h
  exact h

/-- Polynomial nets and isolated-family bounds imply the uniform upper exponent. -/
theorem upper_of_polynomial_nets (cost : Q → S → ℝ) (p : ℝ)
    (hnet : PolynomialNets cost) (hiso : IsolationBound cost p) : Upper (Keeps cost) p :=
  upper_of_small_nets cost p hnet.small hiso

#print axioms PolynomialNets.small
#print axioms upper_of_polynomial_nets

end Projective
