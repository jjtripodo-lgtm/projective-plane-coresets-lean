module

public import Failure
public import LogGap
public import CellsRaw
public import Dyadic
public import Radii
public import Lattice
public import Wide

/-!
# Sharp exponents on the two projective planes

If the incidence bound fails, the selected scales have a positive
margin even after all losses. The finite two-radius bound forces an
intermediate scale with at most those losses, a contradiction.
-/

@[expose] public section
namespace Projective
open Cells

theorem sharp_incidence {K : Type} [RCLike K] {p q H : ℝ} (hH : 1 ≤ H)
    (hp : p = 3/2 * dim K) (hq : 0 ≤ q) (hrough : SparseUpperAt K q H) :
    IncidenceAt K p H := by
  by_contra h
  obtain ⟨η,hη,hbad⟩ := margin_of_failure h hp hq hrough
  obtain ⟨C,R,hC,hR,hcount⟩ := raw_count ((HighLow.one_step K).estimate hH) hη
  obtain ⟨r,hr,hr1,hcut,X,_,_,x,d,a,u,v,t,hf,hun,hu,hv,huv,ht,ht',hmargin⟩ :=
    hbad (min (R^2) (1 / C^(η⁻¹))) (by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hcut
  obtain ⟨s,hs,hs',hraw⟩ := hcount r hr hr1 X x d a _ u v t hf hun (by positivity)
    hu hv huv ht ht' (local_small hr hr1 hR h₁ huv)
  exact (hmargin s hs hs').not_ge (log_gap x hr hr1 hC hη hu hv h₂ hraw)

theorem real_incidence_at (H : ℝ) (hH : 1 ≤ H) : IncidenceAt ℝ (3 / 2) H :=
  sharp_incidence hH (by simp) (by norm_num) (real_sparse_rough_at H)

theorem complex_incidence_at (H : ℝ) (hH : 1 ≤ H) : IncidenceAt ℂ 3 H :=
  sharp_incidence hH (by norm_num) (by norm_num) (complex_sparse_rough_at H)

theorem real_incidence : Incidence ℝ (3 / 2) := by
  simpa only [Incidence, IncidenceAt, div_one] using real_incidence_at 1 le_rfl

theorem complex_incidence : Incidence ℂ 3 := by
  simpa only [Incidence, IncidenceAt, div_one] using complex_incidence_at 1 le_rfl

theorem real_two_radii : WideIncidence ℝ (3 / 2) := widen real_incidence_at

theorem complex_two_radii : WideIncidence ℂ 3 := widen complex_incidence_at

theorem projective_sharp : Theorem1 ∧ Theorem2 ∧ Theorem7 :=
  from_incidence real_incidence complex_incidence

theorem theorem1 : Theorem1 := projective_sharp.1
theorem theorem2 : Theorem2 := projective_sharp.2.1
theorem theorem7 : Theorem7 := projective_sharp.2.2

end Projective
