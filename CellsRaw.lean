module

public import CellsN
public import CellsStep

/-!
# Local estimate at a chosen real scale

The same pair of constants works for every admissible base and starting
exponent. The returned radius has the form r^s with both endpoints
allowed. No mesh or rounding error occurs in this step.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells
open Shift

variable {u v s t r : ℝ} (hr : 0 < r) (hr1 : r < 1)

theorem local_power (hr : 0 < r) (u v : ℝ) :
    r / (r^u * r^v) = r^(1-u-v) := by
  rw [Real.rpow_sub hr, Real.rpow_sub hr, Real.rpow_one, div_div]

include hr hr1 in
private theorem exponent_exists {w : ℝ} (hw : 0 < w) (hw₁ : r/(r^u*r^v) ≤ w)
    (hw₂ : w ≤ r^t) : ∃ s, t ≤ s ∧ s ≤ 1-u-v ∧ w = r^s := by
  rw [local_power hr] at hw₁
  have hn := Real.log_neg hr hr1
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hr _) hw₁
  have hu := Real.log_le_log hw hw₂
  rw [Real.log_rpow hr] at hl hu
  exact ⟨Real.log w / Real.log r, (le_div_iff_of_neg hn).mpr hu,
    (div_le_iff_of_neg hn).mpr hl, by
      rw [Real.rpow_def_of_pos hr, mul_div_cancel₀ _ hn.ne, Real.exp_log hw]⟩

private theorem point_domain (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s) (hs' : s ≤ 1-u-v) :
    Ray.Domain (u+s) v (u+v+s) := by
  unfold Ray.Domain
  refine ⟨by linarith, hv, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem line_domain (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s) (hs' : s ≤ 1-u-v) :
    Ray.Domain u (v+s) (u+v+s) := by
  unfold Ray.Domain
  refine ⟨hu, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem base_eq (h : Ray.Domain u v (u+v)) :
    (ofDomain h).grid r hr hr1.le =
      baseGrid (Real.rpow_pos_of_pos hr u) (Real.rpow_pos_of_pos hr v) := by
  simp only [Index.grid, Index.toWidths, baseGrid, ofDomain, Real.rpow_add hr]

private theorem point_eq (h : Ray.Domain (u+s) v (u+v+s)) :
    (ofDomain h).grid r hr hr1.le =
      pointGrid (Real.rpow_pos_of_pos hr u) (Real.rpow_pos_of_pos hr v)
        (Real.rpow_pos_of_pos hr s) := by
  simp only [Index.grid, Index.toWidths, pointGrid, pointWidths, ofDomain, Real.rpow_add hr]

private theorem line_eq (h : Ray.Domain u (v+s) (u+v+s)) :
    (ofDomain h).grid r hr hr1.le =
      lineGrid (Real.rpow_pos_of_pos hr u) (Real.rpow_pos_of_pos hr v)
        (Real.rpow_pos_of_pos hr s) := by
  simp only [Index.grid, Index.toWidths, lineGrid, lineWidths, ofDomain, Real.rpow_add hr]

private theorem joint_eq (hs : 0 ≤ s) (hp : Ray.Domain (u+s) v (u+v+s))
    (hl : Ray.Domain u (v+s) (u+v+s)) (h : Ray.Domain (u+s) (v+s) (u+v+s)) :
    (ofDomain h).grid r hr hr1.le =
      join (pointGrid (Real.rpow_pos_of_pos hr u) (Real.rpow_pos_of_pos hr v)
        (Real.rpow_pos_of_pos hr s))
        (lineGrid (Real.rpow_pos_of_pos hr u) (Real.rpow_pos_of_pos hr v)
          (Real.rpow_pos_of_pos hr s)) := by
  have he : ofDomain h = Index.sup (ofDomain hp) (ofDomain hl) := by
    apply Index.ext <;> simp only [ofDomain, Index.sup, max_self,
      max_eq_left (le_add_of_nonneg_right hs), max_eq_right (le_add_of_nonneg_right hs)]
  rw [he, Index.grid_sup, point_eq hr hr1 hp, line_eq hr hr1 hl]

/-- Count inequality at a selected base. All cell counts are evaluated on
the original uniform family, at their exact real indices. -/
theorem raw_count {K : Type} [RCLike K] {H : ℝ} (h : HighLow.Estimate K H) {η : ℝ} (hη : 0 < η) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
      (X : Type) [Fintype X] [Nonempty X] (x : X → Flag K) (d : X → K) (a D u v t : ℝ),
      Zoom.Family x d r H → Uniform x r hr hr1 a D → 0 < D →
      0 ≤ u → 0 ≤ v → u+v ≤ 1/8 → 0 < t → t ≤ 1/8 → r/(r^u*r^v) < r₀ →
      ∃ s, t ≤ s ∧ s ≤ 1-u-v ∧
        let n := N x r hr hr1
        1 ≤ C*(1/(r/(r^u*r^v)))^η*D^4*(r^t)^dim K *
          (n (u+t) v (u+v+t) * n u (v+t) (u+v+t) /
            (n u v (u+v) * n (u+t) (v+t) (u+v+t))) *
          Real.sqrt ((n u v (u+v) / n (u+s) v (u+v+s)) *
            (n u v (u+v) / n u (v+s) (u+v+s)) / (r^s)^(3*dim K)) := by
  obtain ⟨C, r₀, hC, h₀, count⟩ := geometric_count K h hη
  refine ⟨C, r₀, hC, h₀, ?_⟩
  intro r hr hr1 X _ _ x d a D u v t hf hun hD hu hv huv ht ht' hcut
  have hlen : t ≤ 1-u-v := by linarith only [huv, ht']
  have hU := Real.rpow_pos_of_pos hr u
  have hW := Real.rpow_pos_of_pos hr v
  have hT := Real.rpow_pos_of_pos hr t
  have hρ : r/(r^u*r^v) ≤ r^t := by
    rw [local_power hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le hlen
  have hbase : Ray.Domain u v (u+v) :=
    ⟨hu,hv,add_nonneg hu hv,by linarith,by linarith,by linarith,le_rfl⟩
  have hp := point_domain hu hv ht.le hlen
  have hl := line_domain hu hv ht.le hlen
  have hj : Ray.Domain (u+t) (v+t) (u+v+t) :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hb := hun.balanced _ (unit_of_domain hbase)
  have hjb := hun.balanced _ (unit_of_domain hj)
  rw [base_eq hr hr1 hbase] at hb
  rw [joint_eq hr hr1 ht.le hp hl hj] at hjb
  have hbal (w : ℝ) (hw : 0 < w) (hw₁ : r/(r^u*r^v) ≤ w) (hw₂ : w ≤ r^t) :
      Balanced x (pointGrid hU hW hw) D ∧ Balanced x (lineGrid hU hW hw) D := by
    obtain ⟨s,hs,hs',rfl⟩ := exponent_exists hr hr1 hw hw₁ hw₂
    have he := point_domain hu hv (ht.le.trans hs) hs'
    have he' := line_domain hu hv (ht.le.trans hs) hs'
    have h₁ := hun.balanced _ (unit_of_domain he)
    have h₂ := hun.balanced _ (unit_of_domain he')
    rw [point_eq hr hr1 he] at h₁
    rw [line_eq hr hr1 he'] at h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨w,hw,hw₁,hw₂,hw'⟩ := count X x d r _ _ _ D hU hW hT
    (Real.rpow_le_one hr.le hr1.le hu) (Real.rpow_le_one hr.le hr1.le hv)
    (Real.rpow_le_one hr.le hr1.le ht.le) hD hf hcut hρ hb hjb hbal
  obtain ⟨s,hs,hs',rfl⟩ := exponent_exists hr hr1 hw hw₁ hw₂
  have he := point_domain hu hv (ht.le.trans hs) hs'
  have he' := line_domain hu hv (ht.le.trans hs) hs'
  refine ⟨s,hs,hs',?_⟩
  dsimp only
  rw [N_eq x hr hr1 hbase, N_eq x hr hr1 hp, N_eq x hr hr1 hl, N_eq x hr hr1 hj,
    N_eq x hr hr1 he, N_eq x hr hr1 he', base_eq hr hr1 hbase, point_eq hr hr1 hp,
    line_eq hr hr1 hl, joint_eq hr hr1 ht.le hp hl hj, point_eq hr hr1 he, line_eq hr hr1 he']
  exact hw'

end Projective.Cells
