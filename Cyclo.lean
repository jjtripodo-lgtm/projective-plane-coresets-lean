module

public import Mathlib.NumberTheory.NumberField.CMField

/-!
# CM fields of unbounded degree

The field of roots of unity of order 2^(N+2) has rational degree 2^(N+1).
Thus its maximal totally real subfield has degree 2^N, which exceeds N.
-/

@[expose] public section

namespace Projective.CM

/-- Use the power-of-two cyclotomic tower over the rationals. -/
theorem cyclo_unbounded (N : ℕ) :
    ∃ d : ℕ, N < d ∧ ∃ (K : Type) (_inst : Field K) (_num : NumberField K)
      (_cm : NumberField.IsCMField K), Module.finrank ℚ K = 2 * d := by
  let n := 2 ^ (N + 2)
  have hn : 2 < n :=
    lt_of_le_of_lt (Nat.le_add_left 2 N) (show N + 2 < 2 ^ (N + 2) from Nat.lt_two_pow_self)
  have hn₀ : 0 < n := lt_trans zero_lt_two hn
  have : NeZero n := ⟨hn₀.ne'⟩
  have hx : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have hcm : NumberField.IsCMField (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.Rat.isCMField _ (S := {n}) ⟨n, Set.mem_singleton n, hn⟩
  refine ⟨2 ^ N, Nat.lt_two_pow_self, CyclotomicField n ℚ, inferInstance,
    inferInstance, hcm, ?_⟩
  rw [IsCyclotomicExtension.finrank (CyclotomicField n ℚ)
    (Polynomial.cyclotomic.irreducible_rat hn₀)]
  change Nat.totient (2 ^ (N + 1 + 1)) = 2 * 2 ^ N
  rw [Nat.totient_prime_pow_succ Nat.prime_two (N + 1), pow_succ, mul_comm (2 ^ N) 2]
  exact mul_one _

#print axioms Projective.CM.cyclo_unbounded

end Projective.CM
