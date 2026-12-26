module

public import BandProof
public import Sparse

/-!
# Consequences for the catalogue sizes

The exponents below are upper exponents, with arbitrarily small positive slack.
Only the first implication uses the sharp sparse estimates.
-/

@[expose] public section
namespace Projective

theorem from_sparse (hr : SparseUpper ℝ (3 / 2)) (hc : SparseUpper ℂ 3) :
    Theorem1 ∧ Theorem2 ∧ Theorem7 :=
  from_incidence hr.incidence hc.incidence

def UpperBounds (K : Type) [RCLike K] (p : ℝ) : Prop :=
  FlagUpper K p ∧ Upper (Keeps (@far K _)) p ∧ Upper (Keeps (@amp K _)) p ∧
  Upper (Keeps (@affine K _)) p ∧ Upper (@KeepsZero K _) (p/((2 : ℕ) : ℝ)) ∧
  Upper (Keeps (@born K _)) (p/((2 : ℕ) : ℝ))

theorem upper_bounds {K : Type} [RCLike K] {p : ℝ} {n : ℕ}
    (h : SparseUpper K p) (hp : PairPack K n) (hn : (n : ℝ) ≤ p) : UpperBounds K p := by
  have hf := flag_upper_of_test_upper h.incidence.test
  have ha := amp_upper_of_flags hf
  have hi := born_isolation_of_bands (amp_isolation_of_flags hf) (h.incidence.bands hp hn)
  have : Nonempty (Line K) := line_nonempty K
  have : Nonempty (Site K) := Project.site_nonempty
  exact ⟨hf, far_upper_of_flags hf, ha,
    upper_of_polynomial_nets _ _ (affine_polynomial_nets K) (affine_isolation_of_flags hf),
    zero_upper ha, upper_of_polynomial_nets _ _ (born_polynomial_nets K) hi⟩

end Projective
