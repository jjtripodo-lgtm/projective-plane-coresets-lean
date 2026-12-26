module

public import Cyclo
public import BasisCount
public import Mathlib.NumberTheory.NumberField.Norm

/-! # Totally real fields of unbounded degree -/

@[expose] public section

namespace Projective.CM

open NumberField

/-- A CM field of degree 2d has a totally real subfield of degree d. -/
theorem real_unbounded (N : ℕ) :
    ∃ d : ℕ, N < d ∧ ∃ (K : Type) (_inst : Field K) (_num : NumberField K)
      (_tr : NumberField.IsTotallyReal K), Module.finrank ℚ K = d := by
  obtain ⟨d, hd, K, inst, num, cm, hr⟩ := cyclo_unbounded N
  refine ⟨d, hd, maximalRealSubfield K, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ (maximalRealSubfield K) K,
    Algebra.IsQuadraticExtension.finrank_eq_two _ K, mul_comm] at hr
  exact Nat.mul_left_cancel zero_lt_two hr

#print axioms Projective.CM.real_unbounded

end Projective.CM

namespace Projective.RealLower

open NumberField
open scoped ComplexConjugate

/-- For a totally real field use every embedding, each fixed by conjugation.
The shared squared-modulus convention gives the square of the absolute
integer norm. The paired trace is twice the ordinary trace. -/
def BasisAtDegree (d : ℕ) : Prop :=
  ∃ (E : Type) (_inst : Field E) (σ : Fin d → E →+* ℂ) (O : Subring E),
    (∀ i x, σ i x = conj (σ i x)) ∧
    (∀ x ∈ O, ∃ m : ℕ, ∏ i, Complex.normSq (σ i x) = (m : ℝ)) ∧
    (∀ x ∈ O, ∃ z : ℤ, CM.pairedTrace σ x = (z : ℝ)) ∧
    Nonempty (Module.Basis (Fin d) ℤ O)

/-- Every totally real number field supplies the arithmetic data. -/
theorem basis_of_totally_real (E : Type) [Field E] [NumberField E] [IsTotallyReal E] :
    BasisAtDegree (Module.finrank ℚ E) := by
  let e := (Fintype.equivFinOfCardEq (AlgHom.card ℚ E ℂ)).symm
  let σ := fun i => (e i).toRingHom
  refine ⟨E, inferInstance, σ, (integralClosure ℤ E).toSubring, ?_, ?_, ?_, ?_⟩
  · intro i x
    have h := ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal (σ i))
    exact (congrArg (fun f : E →+* ℂ => f x) h).symm
  · intro x hx
    let a : 𝓞 E := ⟨x, hx⟩
    let m := Algebra.norm ℤ a
    have hp : ∏ i, σ i x = (m : ℂ) := by
      change ∏ i, e i (a : E) = ((Algebra.norm ℤ a : ℤ) : ℂ)
      rw [e.prod_comp (fun φ => φ (a : E)), ← Algebra.norm_eq_prod_embeddings,
        ← Algebra.coe_norm_int, map_intCast]
    refine ⟨m.natAbs * m.natAbs, ?_⟩
    rw [← map_prod, hp, Complex.normSq_intCast]
    have hm := congrArg (fun k : ℤ => (k : ℝ)) (Int.natAbs_mul_self (a := m))
    simpa only [Int.cast_natCast, Int.cast_mul] using hm.symm
  · intro x hx
    let a : 𝓞 E := ⟨x, hx⟩
    let z := Algebra.trace ℤ (𝓞 E) a
    have ht : ∑ i, σ i x = (z : ℂ) := by
      change ∑ i, e i (a : E) = ((Algebra.trace ℤ (𝓞 E) a : ℤ) : ℂ)
      rw [e.sum_comp (fun φ => φ (a : E)), ← trace_eq_sum_embeddings,
        ← Algebra.coe_trace_int, map_intCast]
    refine ⟨2 * z, ?_⟩
    rw [CM.pairedTrace, ← Complex.re_sum, ht, Complex.intCast_re, Int.cast_mul, Int.cast_ofNat]
  · exact ⟨Module.finBasisOfFinrankEq ℤ (𝓞 E) (RingOfIntegers.rank E)⟩

theorem unbounded (N : ℕ) : ∃ d : ℕ, N < d ∧ BasisAtDegree d := by
  obtain ⟨d, hd, E, inst, num, tr, hr⟩ := CM.real_unbounded N
  exact ⟨d, hd, hr ▸ basis_of_totally_real E⟩

#print axioms Projective.RealLower.basis_of_totally_real
#print axioms Projective.RealLower.unbounded

end Projective.RealLower
