module

public import RoundInput
public import Bands
public import Marginal

/-!
# Bounding the cost of a sequence of halvings

Choose the first rational radius just below the desired one, and stop
as soon as the support bound is below half the residual gap. Enlarging
the radius constant by H makes this stopping rule use the gap ρ/H.
Ball concentrations are still needed only for radii at least ρ.
-/

@[expose] public section
noncomputable section
namespace Projective.HighLow
open Finset Shift Cells

variable {C η ρ t w : ℝ}

private theorem depth_bound (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ ρ : ℝ, 0 < ρ → ∀ k : ℕ, (2:ℝ)^k ≤ 2*C^2/ρ →
      ((k:ℝ)+1)^2 ≤ L * (1/ρ)^η := by
  let a := η/2
  let B := (1/a/Real.log 2+1) * (2*C^2)^a
  have ha := half_pos hη
  have hp : 0 < C := by linarith
  have hb : 0 < B := by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold B a
    positivity
  refine ⟨B^2,by positivity,?_⟩
  intro r hr k hk
  have ht := Bands.band_number ha hk
  rw [div_eq_mul_one_div (2*C^2), Real.mul_rpow (by positivity) (by positivity),
    ← mul_assoc] at ht
  apply (pow_le_pow_left₀ (by positivity) ht 2).trans
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem radii (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ ρ t : ℝ, 0 < ρ → ρ ≤ t → t ≤ 1 →
      ∃ (w : ℚ) (m s : ℕ), 0 < (w:ℝ) ∧ (w:ℝ) ≤ t ∧ t/2 ≤ (w:ℝ) ∧ 0 < m ∧
        C*((w:ℝ)/2^m) < ρ/2 ∧ (m:ℝ)*Real.sqrt s ≤ L*(1/ρ)^η ∧
        ∀ k < m, C < 2^s*((w:ℝ)/2^k) ∧ ρ ≤ (2*C)*((w:ℝ)/2^k) ∧ (w:ℝ)/2^k ≤ t := by
  obtain ⟨L,hl,hl'⟩ := depth_bound hC hη
  refine ⟨L,hl,?_⟩
  intro r u hr hu hu'
  have hp : 0 < C := by linarith
  obtain ⟨z,hz,hz'⟩ := exists_rat_btwn (show u/2 < u by linarith)
  have hz₀ : 0 < (z:ℝ) := by linarith
  have h₁ : 1 ≤ 2*C*z/r := by
    rw [le_div_iff₀ hr, one_mul]
    linarith only [hu,hz,mul_le_mul_of_nonneg_right hC hz₀.le]
  have h₂ : 2*C*z/r ≤ 2*C^2/r := by
    apply div_le_div_of_nonneg_right _ hr.le
    linarith only [mul_le_mul_of_nonneg_left (hz'.le.trans (hu'.trans hC)) hp.le]
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near h₁ (by norm_num : (1:ℝ)<2)
  obtain ⟨s,hs,hs'⟩ := exists_nat_pow_near (h₁.trans h₂) (by norm_num : (1:ℝ)<2)
  refine ⟨z,m+1,s+1,hz₀,hz'.le,hz.le,Nat.succ_pos _,?_,?_,?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hr).mp hm']
  · have hm₁ : m ≤ s := by
      have hx : (2:ℝ)^m < 2^(s+1) := (hm.trans h₂).trans_lt hs'
      exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hx)
    have hr₁ : Real.sqrt ((s+1 : ℕ) : ℝ) ≤ (s:ℝ)+1 := by
      rw [Real.sqrt_le_iff]
      push_cast
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) s]
    apply le_trans _ (hl' r hr s hs)
    rw [sq]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hm₁) hr₁
      (Real.sqrt_nonneg _) (by positivity)
  · intro k hk
    have hv : r ≤ 2*C*((z:ℝ)/2^k) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm r]
      exact (le_div_iff₀ hr).mp ((pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ hk)).trans hm)
    have hk' : 0 < (z:ℝ)/2^k := by positivity
    refine ⟨?_,hv,(div_le_self hz₀.le (one_le_pow₀ one_le_two)).trans hz'.le⟩
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hs' hk')
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left hv hp.le]


private theorem big_change (B : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (he : B m = 0) :
    ∃ k < m, B 0 ≤ m * |B k - B (k+1)| := by
  obtain ⟨k,hk,h⟩ := exists_max_image (range m) (fun k => |B k - B (k+1)|)
    (nonempty_range_iff.mpr hm.ne')
  refine ⟨k,mem_range.mp hk,?_⟩
  have hl := sum_le_sum (fun i hi => (le_abs_self (B i - B (i+1))).trans (h i hi))
  rwa [sum_range_sub', he, sub_zero, sum_const, card_range, nsmul_eq_mul] at hl

private theorem rescale_change {v P Q E n s D : ℝ} (h : ℕ)
    (hC : 0 < C) (hv : 0 < v) (hw : 0 < w) (hD : 0 < D) (hle : v ≤ D*w)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hs : 0 ≤ s) :
    Real.sqrt (C*n^2*s*(n*P*E)*(n*Q*E) / w^(3*h)) ≤
      n^2 * Real.sqrt s * Real.sqrt (C * E^2 * D^(3*h)) *
        Real.sqrt (P*Q/v^(3*h)) := by
  conv_rhs => rw [← Real.sqrt_sq (sq_nonneg n)]
  rw [← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hi := pow_le_pow_left₀ hv.le hle (3*h)
  rw [mul_pow] at hi
  apply (mul_le_mul_of_nonneg_left hi
    (show 0 ≤ C*n^2*s*(n*P*E)*(n*Q*E) by
      rw [show C*n^2*s*(n*P*E)*(n*Q*E) = C*n^4*s*P*Q*E^2 by ring]
      positivity)).trans
  apply le_of_eq
  ring


private theorem finish_change {L A B M n H Z U : ℝ} {m s h : ℕ}
    (hn : 0 < n) (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hu : 0 ≤ U) (hz : 0 ≤ Z) (hw : 0 < w) (ht : w ≤ t)
    (hdepth : (m:ℝ) * Real.sqrt s ≤ L)
    (h₁ : 1/w^h * n^3 ≤ 32*A*B*(n*M)*H)
    (h₂ : H ≤ m * (n^2 * Real.sqrt s * U * Z)) :
    1 ≤ 32*L*U*t^h*A*B*M*Z := by
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 32*A*B*(n*M) by positivity)
  have h₄ : n^3 ≤ 32*A*B*(n*M)*(m*(n^2*Real.sqrt s*U*Z))*w^h := by
    have hh := h₁.trans h₃
    rwa [one_div, inv_mul_le_iff₀ (by positivity), mul_comm (w^h)] at hh
  apply le_of_mul_le_mul_right _ (show 0 < n^3 by positivity)
  rw [one_mul]
  apply h₄.trans
  calc
    _ = 32 * ((m:ℝ) * Real.sqrt s * w^h) * U * A * B * M * Z * n^3 := by ring
    _ ≤ 32 * (L * t^h) * U * A * B * M * Z * n^3 := by
      have hv := mul_le_mul hdepth (pow_le_pow_left₀ hw.le ht h) (by positivity)
        ((by positivity : 0 ≤ (m:ℝ)*Real.sqrt s).trans hdepth)
      gcongr
    _ = _ := by ring

theorem OneStep.estimate {K : Type} [RCLike K] {H : ℝ} (hyp : OneStep K)
    (hH : 1 ≤ H) : Estimate K H := by
  obtain ⟨C,hC,hstep⟩ := hyp
  have hcp : 0 < C := by linarith
  have hHp := zero_lt_one.trans_le hH
  have hCH : C ≤ C*H := le_mul_of_one_le_right hcp.le hH
  have hCH' := hC.trans hCH
  intro η hη
  obtain ⟨L,hL,hradii⟩ := radii hCH' hη
  let E := (7 * (C+1)) ^ (2 * dim K)
  let U := Real.sqrt (C * E^2 * (2*(C*H))^(3*dim K))
  have he : 0 < E := by unfold E; positivity
  have hu : 0 < U := by unfold U; positivity
  refine ⟨32*L*U,1,by positivity,one_pos,?_⟩
  intro ρ t hρ _ ht ht' X A B _ _ _ _ _ _ x d a b M P Q hf hm hcross hj hballs
  obtain ⟨w,m,s,hw,hw',hw₂,hmp,hend,hdepth,hscale⟩ := hradii ρ t hρ ht ht'
  have hgap : ρ/H ≤ ρ := div_le_self hρ.le hH
  obtain ⟨y,e,hy⟩ := rounded hf hH
  obtain ⟨F,hF,hf₀,hfm,hd⟩ := hstep X y e hy.rat hy.box w hw (hw'.trans ht') m
  have hstart (i j k : X) (hi : a i = a k) (hj' : b j = b k) :
      1/(w:ℝ)^dim K ≤ F 0 i j := by
    apply hf₀
    linarith only [hcross i j k hi hj', (abs_le.mp (hy.error i j)).1, ht, hw₂, hρ, hgap]
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlow := marginal_lower a b (F 0) _ _ (by positivity) (by positivity) hF hstart hj
  have hzero (i j : X) : F m i j = 0 := by
    apply hfm
    have hend' : C*((w:ℝ)/2^m) < ρ/H/2 := by
      rw [div_right_comm ρ, lt_div_iff₀ hHp]
      linarith only [hend]
    linarith only [hend', (abs_le.mp (hy.error i j)).2,hf.miss j i]
  obtain ⟨k,hk,hv⟩ := big_change (fun l => ∑ i, ∑ j, F l i j) hmp (by simp [hzero])
  obtain ⟨hs,hk₁,hk₂⟩ := hscale k hk
  let z := (w:ℝ) / 2^k
  let v := max ρ z
  have hz : 0 < z := by unfold z; positivity
  have hv₁ : ρ ≤ v := le_max_left _ _
  have hv₂ : v ≤ t := max_le ht hk₂
  have hv₃ : v ≤ 2*(C*H)*z := max_le hk₁ (le_mul_of_one_le_left hz.le (by linarith))
  have hvp := hρ.trans_le hv₁
  have hv₀ := hgap.trans hv₁
  have hr' : C*z ≤ C*v := mul_le_mul_of_nonneg_left (le_max_right _ _) hcp.le
  obtain ⟨hp,hq,hp',hq'⟩ := hballs v hv₁ hv₂
  have hp₀ := hp'.pullback hvp (by positivity) hC hr'
    (fun i => (hy.close i).1.trans hv₀) (fun i => (hy.close i).2.1.trans hv₀)
  have hq₀ := hq'.pullback hvp (by positivity) hC hr'
    (fun i => (hy.close i).2.2.1.trans hv₀) (fun i => (hy.close i).2.2.2.trans hv₀)
  have hd' := hd k hk s _ _ (by positivity) (by positivity) (hCH.trans_lt hs) hp₀ hq₀
  have hb := hd'.trans (rescale_change (dim K) hcp hvp hz (by positivity) hv₃ hp hq (Nat.cast_nonneg s))
  have hf' := hv.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m))
  refine ⟨v,hv₁,hv₂,?_⟩
  have hfinal := finish_change hn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm.le
    hu.le (Real.sqrt_nonneg _) hw hw' hdepth hlow hf'
  convert hfinal using 1
  ring

end Projective.HighLow
