module

public import BasisCount
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Norm

/-!
# Arithmetic input from an arbitrary CM number field

Use one complex embedding at each infinite place. Its squared modulus
accounts for the two conjugate norm factors, and twice its real part
accounts for the two conjugate trace terms.
-/

@[expose] public section
noncomputable section

namespace Projective.CM

open NumberField
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

/-- The rational trace is the sum of the real parts of all complex embeddings. -/
theorem sum_embedding_re (x : K) :
    ∑ φ : K →+* ℂ, (φ x).re = ((Algebra.trace ℚ K x : ℚ) : ℝ) := by
  have ht := congrArg Complex.re (trace_eq_sum_embeddings (K := ℚ) (x := x) ℂ)
  rw [eq_ratCast, Complex.ratCast_re, Complex.re_sum] at ht
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ)
    (fun φ => (φ x).re) (fun φ => (φ x).re) (fun _ => rfl)).trans ht.symm

variable [NumberField.IsCMField K]

/-- The number of infinite places is half the degree. -/
theorem places_card {d : ℕ} (hd : Module.finrank ℚ K = 2 * d) :
    Fintype.card (InfinitePlace K) = d := by
  have h := InfinitePlace.sum_mult_eq (K := K)
  simp only [IsTotallyComplex.mult_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd] at h
  omega

/-- Group the trace sum over the two embeddings at each infinite place. -/
theorem trace_places (x : K) :
    2 * ∑ w : InfinitePlace K, (w.embedding x).re =
      ((Algebra.trace ℚ K x : ℚ) : ℝ) := by
  classical
  rw [← sum_embedding_re, Finset.mul_sum,
    ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => (φ x).re)]
  apply Finset.sum_congr rfl
  intro w _
  have hs (φ : K →+* ℂ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      (φ x).re = (w.embedding x).re := by
    rw [← (Finset.mem_filter.mp hφ).2]
    rcases InfinitePlace.embedding_mk_eq φ with h | h
    · rw [h]
    · rw [h, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]
  rw [Finset.sum_congr rfl hs, Finset.sum_const, InfinitePlace.card_filter_mk_eq,
    IsTotallyComplex.mult_eq, nsmul_eq_mul, Nat.cast_ofNat]

/-- For an algebraic integer, the paired trace is the integer trace on the order. -/
theorem trace_int {d : ℕ} (e : Fin d ≃ InfinitePlace K) (x : 𝓞 K) :
    pairedTrace (fun i => (e i).embedding) (x : K) =
      ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℝ) := by
  rw [pairedTrace, e.sum_comp (fun w => (w.embedding (x : K)).re), trace_places,
    ← Algebra.coe_trace_int, Rat.cast_intCast]

/-- The product of squared moduli is the absolute value of the integer norm. -/
theorem norm_nat {d : ℕ} (e : Fin d ≃ InfinitePlace K) (x : 𝓞 K) :
    ∏ i, Complex.normSq ((e i).embedding (x : K)) =
      ((Algebra.norm ℤ x).natAbs : ℝ) := by
  rw [e.prod_comp (fun w => Complex.normSq (w.embedding (x : K)))]
  have h := InfinitePlace.prod_eq_abs_norm (x : K)
  simp only [IsTotallyComplex.mult_eq] at h
  simp only [Complex.normSq_eq_norm_sq, InfinitePlace.norm_embedding_eq]
  rw [h, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast, Nat.cast_natAbs, Int.cast_abs]

/-- The full arithmetic hypotheses hold for every CM number field of degree 2d. -/
theorem field_basis (K : Type) [Field K] [NumberField K] [NumberField.IsCMField K]
    {d : ℕ} (hd : Module.finrank ℚ K = 2 * d) : BasisAtDegree d := by
  let e := (Fintype.equivFinOfCardEq (places_card hd)).symm
  refine ⟨K, inferInstance, IsCMField.complexConj K, fun i => (e i).embedding,
    (integralClosure ℤ K).toSubring, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => IsCMField.complexEmbedding_complexConj K _ _
  · intro x hx
    exact (IsCMField.ringOfIntegersComplexConj K (⟨x, hx⟩ : 𝓞 K)).property
  · intro x hx
    exact ⟨_, norm_nat e (⟨x, hx⟩ : 𝓞 K)⟩
  · intro x hx
    exact ⟨_, trace_int e (⟨x, hx⟩ : 𝓞 K)⟩
  · exact ⟨Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hd)⟩

#print axioms sum_embedding_re
#print axioms trace_places
#print axioms trace_int
#print axioms norm_nat
#print axioms field_basis

end Projective.CM
