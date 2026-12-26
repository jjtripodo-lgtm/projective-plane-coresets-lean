module

public import VectorPack
public import Mathlib.Analysis.Complex.Basic

/-!
# Packing pairs of real or complex scalars

In complex coordinates, negating the imaginary parts of the coefficients
represents the real part of the bilinear pairing by a real dot product.
-/

@[expose] public section
noncomputable section

namespace Projective

open Packing

/-- Packing bound for a pair of scalars with a quadratic support inequality. -/
def PairPack (K : Type) [RCLike K] (n : ℕ) : Prop :=
  ∀ R P C : ℝ, ∃ B : ℝ, 0 < B ∧
    ∀ (ι : Type) [Fintype ι] (a b u v : ι → K) (t : ℝ), 0 < t → t ≤ 1 →
      (∀ i, ‖a i‖ ≤ R ∧ ‖b i‖ ≤ R) →
      (∀ i, ‖u i‖ ≤ P ∧ ‖v i‖ ≤ P) →
      (∀ i, 1 ≤ ‖u i‖ ^ 2 + ‖v i‖ ^ 2) →
      (∀ i j, i ≠ j → t ^ 2 - C * (‖a j - a i‖ ^ 2 + ‖b j - b i‖ ^ 2) ≤
        RCLike.re (u i * (a j - a i) + v i * (b j - b i))) →
      (Fintype.card ι : ℝ) ≤ B * (1 / t) ^ n

theorem real_pairPack : PairPack ℝ 1 := by
  intro R P C
  obtain ⟨B, hB, hpack⟩ := vector_pack 1 R P C
  refine ⟨B, hB, ?_⟩
  intro ι _ a b u v t ht ht' hy hp hlen hsep
  refine hpack ι (fun i => ![a i, b i]) (fun i => ![u i, v i]) t ht ht' ?_ ?_ ?_ ?_
  · intro i k
    fin_cases k
    · exact (hy i).1
    · exact (hy i).2
  · intro i k
    fin_cases k
    · exact (hp i).1
    · exact (hp i).2
  · intro i
    rw [sqLen, Fin.sum_univ_two]
    simpa only [Real.norm_eq_abs, sq_abs] using! hlen i
  · intro i j hij
    rw [sqLen, Fin.sum_univ_two, dot, Fin.sum_univ_two]
    simpa only [Real.norm_eq_abs, sq_abs] using! hsep i j hij

theorem complex_pairPack : PairPack ℂ 3 := by
  intro R P C
  obtain ⟨B, hB, hpack⟩ := vector_pack 3 R P C
  refine ⟨B, hB, ?_⟩
  intro ι _ a b u v t ht ht' hy hp hlen hsep
  let y (i : ι) := ![(a i).re, (a i).im, (b i).re, (b i).im]
  let p (i : ι) := ![(u i).re, -(u i).im, (v i).re, -(v i).im]
  refine hpack ι y p t ht ht' ?_ ?_ ?_ ?_
  · intro i k
    fin_cases k
    · exact (Complex.abs_re_le_norm _).trans (hy i).1
    · exact (Complex.abs_im_le_norm _).trans (hy i).1
    · exact (Complex.abs_re_le_norm _).trans (hy i).2
    · exact (Complex.abs_im_le_norm _).trans (hy i).2
  · intro i k
    fin_cases k
    · exact (Complex.abs_re_le_norm _).trans (hp i).1
    · exact (abs_neg _).le.trans ((Complex.abs_im_le_norm _).trans (hp i).1)
    · exact (Complex.abs_re_le_norm _).trans (hp i).2
    · exact (abs_neg _).le.trans ((Complex.abs_im_le_norm _).trans (hp i).2)
  · intro i
    simp only [sqLen, Fin.sum_univ_succ, p, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, neg_sq]
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, add_assoc] using hlen i
  · intro i j hij
    simp only [sqLen, dot, Fin.sum_univ_succ, Pi.sub_apply, p, y, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have h := hsep i j hij
    simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.re_to_complex,
      Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im] at h
    simpa only [← sq, add_assoc, neg_mul, sub_eq_add_neg] using h

end Projective
