module

public import CellsRay
public import Heavy

/-!
# Counts indexed by three real exponents

Extend counts by one outside the admissible domain so their logarithms vanish.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells
open Shift

variable {K X : Type} [RCLike K] [Fintype X]

open scoped Classical in
def N (x : X → Flag K) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (u v w : ℝ) : ℝ :=
  if h : Ray.Domain u v w then number x ((ofDomain h).grid r hr hr1.le) else 1

variable (x : X → Flag K) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)

theorem N_pos [Nonempty X] (u v w : ℝ) : 0 < N x r hr hr1 u v w := by
  unfold N
  split
  · exact number_pos _ _
  · exact one_pos

theorem ray_log (u v w : ℝ) :
    ray x r hr hr1 u v w = Real.log (N x r hr hr1 u v w) / normalizer K r := by
  unfold ray N
  split
  · rfl
  · rw [Real.log_one, zero_div]

theorem N_eq {u v w : ℝ} (h : Ray.Domain u v w) :
    N x r hr hr1 u v w = number x ((ofDomain h).grid r hr hr1.le) := by
  simp only [N, dite_eq_left h]

end Projective.Cells
