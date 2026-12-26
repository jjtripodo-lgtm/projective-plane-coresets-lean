module

public import Shells
public import Marginal

/-!
# From a nonempty cell to a constraint on all changes of radius

B k is the unnormalized matrix of pair contributions at the kth radius.
The first scale has lower bound L on every occupied pair of marginal cells.
If the last total vanishes, the sum of the intervening bounds on changes has
to pay for that first scale. The statement exposes the exact finite inequality
needed from the choice of scales.
-/

@[expose] public section
namespace Projective.HighLow

theorem radius_obstruction {ι Ω α β : Type}
    [Fintype ι] [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : ι → α) (b : ι → β) (B : ℕ → ι → ι → ℝ)
    (L M : ℝ) (hL : 0 ≤ L) (hM : 0 < M) (hb : ∀ i j, 0 ≤ B 0 i j)
    (hstart : ∀ i j k, a i = a k → b j = b k → L ≤ B 0 i j)
    (hj : ∀ x y, ((Finset.univ.filter (fun i => a i = x ∧ b i = y)).card : ℝ) ≤ M)
    (m : ℕ) (ν η : ℕ → Ω → ℝ) (F : ℕ → ι → Ω → ℝ) (S R : ℕ → ℝ)
    (hB : ∀ i j, B m i j = 0)
    (hd : ∀ k < m, (∑ i, ∑ j, B k i j) - (∑ i, ∑ j, B (k+1) i j) =
      response (ν k) (F k))
    (hη : ∀ k < m, ∀ w, 0 ≤ η k w)
    (hs : ∀ k < m, ∀ w, ν k w ≠ 0 → 1 ≤ η k w)
    (hn : ∀ k < m, ∑ w, (ν k w)^2 ≤ S k)
    (hk : ∀ k < m, ∀ i, ∑ j, kernel (η k) (F k) i j ≤ R k) :
    L * (Fintype.card ι : ℝ)^3 ≤
      32 * (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * M *
        ∑ k ∈ Finset.range m, Real.sqrt (S k * ((Fintype.card ι : ℝ) * R k)) := by
  have hu := changes m (fun k => ∑ i, ∑ j, B k i j) ν η F S R
    (by simp only [hB, Finset.sum_const_zero]) hd hη hs hn hk
  exact (marginal_lower a b (B 0) L M hL hM hb hstart hj).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))

end Projective.HighLow
