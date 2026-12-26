module

public import RaySegment
public import CellsRay

/-!
# A fixed positive margin from failure of incidence

First fix a pair of intermediate exponents and obtain a uniform margin.
Only then choose the error budget. The counterexample scale can still be
taken arbitrarily small after all of these choices.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells
open Shift

variable {K : Type} [RCLike K] {p q H : ℝ}

theorem local_small {r R u v : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hR : 0 < R) (hrR : r < R^2) (huv : u+v ≤ 1/8) :
    r/(r^u*r^v) < R := by
  rw [← Real.rpow_add hr, show r/r^(u+v) = r^((1:ℝ)-(u+v)) by
    rw [Real.rpow_sub hr, Real.rpow_one]]
  apply (Real.rpow_le_rpow_of_exponent_ge hr hr1.le
    (show (1:ℝ)/2 ≤ 1-(u+v) by linarith)).trans_lt
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_lt hr.le hR.le).mpr hrR

theorem margin_of_failure (h : ¬IncidenceAt K p H) (hp : p = 3/2 * dim K)
    (hq : 0 ≤ q) (hrough : SparseUpperAt K q H) :
    ∃ η : ℝ, 0 < η ∧ ∀ r₀ : ℝ, 0 < r₀ →
      ∃ (r : ℝ) (hr : 0 < r) (hr1 : r < 1), r < r₀ ∧
        ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (x : X → Flag K) (d : X → K)
          (a u v t : ℝ), Zoom.Family x d r H ∧ Uniform x r hr hr1 a ((1/r)^η) ∧
          0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1/8 ∧ 0 < t ∧ t ≤ 1/8 ∧
          ∀ s : ℝ, t ≤ s → s ≤ 1-u-v →
            6*η < Ray.b (ray x r hr hr1) u v t + Ray.E (ray x r hr hr1) u v s := by
  have hd := dim_pos K
  obtain ⟨a,ha,hbad⟩ := bad_of_failure h (by rw [hp]; positivity) hq hrough
  have h₀ : 3/2 < a / dim K := (lt_div_iff₀ hd).mpr (hp ▸ ha)
  obtain ⟨A,hA,hA'⟩ := exists_between (lt_min h₀ (by norm_num : (3:ℝ)/2 < 2))
  obtain ⟨b,hb,hb'⟩ := exists_between hA
  obtain ⟨tol,τ,ω,htol,hτ,hω,hsel⟩ :=
    Ray.select_from_lower hb hb' (hA'.trans_le (min_le_right _ _))
  let δ := min tol ω
  have hδ : 0 < δ := lt_min htol hω
  obtain ⟨s₀,hs₀,hbounds⟩ := ray_bounds K hδ
  refine ⟨δ/16,by positivity,?_⟩
  intro r₀ hr₀
  obtain ⟨r,hr,hr1,hcut,X,_,_,x,d,hf,hu⟩ :=
    uniform_examples hbad hq hrough (show 0 < δ/16 by positivity) (lt_min hs₀ hr₀)
  obtain ⟨hh,hl⟩ := hbounds r hr hr1 (lt_min_iff.mp hcut).1 X x a A hu hf.box
    (hA'.le.trans (min_le_left _ _))
  obtain ⟨u,v,t,hu₀,hv₀,hbase,ht,ht',hmargin⟩ :=
    hsel _ δ (min_le_left _ _) hh hl
  refine ⟨r,hr,hr1,(lt_min_iff.mp hcut).2,X,_,inferInstance,x,d,a,u,v,t,
    hf,hu,hu₀,hv₀,hbase,hτ.trans_le ht,ht',?_⟩
  intro s hs hs'
  exact lt_of_lt_of_le (by linarith only [hδ,show δ ≤ ω from min_le_right _ _])
    (hmargin s hs hs')

end Projective.Cells
