module

public import CellsLocal
public import Heavy
public import Estimate

/-!
# The two-radius estimate on a single occupied label

Only the two starting marginals enter the selection of the large label.
Later point and line masses use the uniform bounds on the full family.
This gives an estimate in terms of occupied counts at geometric widths.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells
open Finset Shift

variable {K X : Type} [RCLike K] [Fintype X] {x : X → Flag K} {d : X → K}
  {U W t v r D : ℝ}

def baseGrid (hU : 0 < U) (hW : 0 < W) : Widths := half ⟨U, W, U*W, hU, hW, le_rfl⟩

def pointGrid (hU : 0 < U) (hW : 0 < W) (hv : 0 < v) : Widths :=
  half (pointWidths hU hW hv)

def lineGrid (hU : 0 < U) (hW : 0 < W) (hv : 0 < v) : Widths :=
  half (lineWidths hU hW hv)

theorem base_refinements (hU : 0 < U) (hW : 0 < W) (hv : 0 < v) (hv' : v ≤ 1) :
    Refines (pointGrid hU hW hv) (baseGrid hU hW) ∧
      Refines (lineGrid hU hW hv) (baseGrid hU hW) := by
  have hh (a : ℝ) (ha : 0 < a) : a*v/2 ≤ a/2 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le hv') zero_le_two
  exact ⟨⟨hh _ hU, le_rfl, hh _ (mul_pos hU hW)⟩, ⟨le_rfl, hh _ hW, hh _ (mul_pos hU hW)⟩⟩

variable [Nonempty X] {S : Finset X} {p q l : Widths}

omit [Nonempty X] in
theorem Heavy.box (hU : 0 < U) (hW : 0 < W) (h : Heavy x (baseGrid hU hW) S)
    (hs : S.Nonempty) : ∃ o, ∀ i : S, InBox o U W (U*W) (x i) := by
  obtain ⟨i,hi⟩ := hs
  refine ⟨center (baseGrid hU hW) (label (baseGrid hU hW) (x i)), fun j => ?_⟩
  rw [h.one i hi j j.property]
  exact half_box ⟨U,W,U*W,hU,hW,le_rfl⟩ _

theorem Heavy.joint (h : Heavy x p S) (hj : Balanced x (join q l) D) (hd : 0 ≤ D)
    (a : LocalBins x S q) (b : LocalBins x S l) :
    ((univ.filter fun i : S => localLabel x S q i = a ∧ localLabel x S l i = b).card : ℝ)
      ≤ Fintype.card S * (2 * overlap K * D * number x p / number x (join q l)) := by
  apply h.population hj hd
  apply count_join
  · intro i hi j hj
    exact congrArg Subtype.val ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm)
  · intro i hi j hj
    exact congrArg Subtype.val ((mem_filter.mp hi).2.2.trans (mem_filter.mp hj).2.2.symm)

theorem Heavy.point (h : Heavy x p S) (o : Flag K) (hU : 0 < U) (hW : 0 < W)
    (hv : 0 < v) (hx : ∀ i : S, InBox o U W (U*W) (x i))
    (hb : Balanced x (pointGrid hU hW hv) D) (hd : 0 ≤ D) :
    HighLow.PointBalls (fun i : S => (Zoom.flag o U W (x i)).a)
      (fun i : S => (Zoom.flag o U W (x i)).b) v
      (Fintype.card S * (2 * localCost K * D * number x p / number x (pointGrid hU hW hv))) := by
  intro a b
  apply h.population hb hd
  exact point_ball_count _ (fun i : S => x i) o hU hW hv (fun i _ => hx i)
    (A := a) (B := b) (fun _ hi => (mem_filter.mp hi).2.1) (fun _ hi => (mem_filter.mp hi).2.2)

theorem Heavy.line {H : ℝ} (h : Heavy x p S) (o : Flag K) (hU : 0 < U) (hW : 0 < W)
    (hv : 0 < v) (hx : ∀ i : S, InBox o U W (U*W) (x i))
    (hf : Zoom.Family x d r H) (hr : r/(U*W) ≤ v)
    (hb : Balanced x (lineGrid hU hW hv) D) (hd : 0 ≤ D) :
    HighLow.PointBalls (fun i : S => (Zoom.flag o U W (x i)).c)
      (fun i : S => Zoom.line o U W (x i) (d i)) v
      (Fintype.card S * (2 * localCost K * D * number x p / number x (lineGrid hU hW hv))) := by
  intro a b
  apply h.population hb hd
  exact line_ball_count _ (fun i : S => x i) (fun i : S => d i) o hU hW hv
    (fun i _ => hx i) (fun i _ => hf.shift i) hr (A := a) (B := b)
    (fun _ hi => (mem_filter.mp hi).2.1) (fun _ hi => (mem_filter.mp hi).2.2)

/-- The two selected counts, joint mass and square root of two later masses
cost four factors of D in total. -/
private theorem combine_costs {C Z T R A B M L n p q j s u : ℝ}
    (hc : 0 < C) (hz : 0 < Z) (ht : 0 < T) (hd : 0 < D) (hm : 0 < M) (hl : 0 < L)
    (hn : 0 < n) (hp : 0 < p) (hj : 0 < j) (hb : 0 ≤ B)
    (hA : A ≤ 4*M*D*p/n) (hB : B ≤ 4*M*D*q/n)
    (h : 1 ≤ C*Z*T*A*B*(2*M*D*n/j) *
      Real.sqrt ((2*L*D*n/s)*(2*L*D*n/u)/R)) :
    1 ≤ (64*M^3*L*C)*Z*D^4*T*(p*q/(n*j))*Real.sqrt ((n/s)*(n/u)/R) := by
  rw [show (2*L*D*n/s)*(2*L*D*n/u)/R = (2*L*D)^2 * ((n/s)*(n/u)/R) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
  have hpair : C*Z*T*A*B ≤ C*Z*T*(4*M*D*p/n)*(4*M*D*q/n) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hB hb (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpair (by positivity)) (by positivity)).trans ?_)
  apply le_of_eq
  conv_rhs => rw [← one_mul ((64*M^3*L*C)*Z*D^4*T*(p*q/(n*j))*Real.sqrt ((n/s)*(n/u)/R)),
    ← div_self hn.ne']
  ring

/-- Localize the estimate at arbitrary geometric widths. -/
theorem geometric_count (K : Type) [RCLike K] {H : ℝ} (h : HighLow.Estimate K H) {η : ℝ} (hη : 0 < η) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
    ∀ (X : Type) [Fintype X] [Nonempty X] (x : X → Flag K) (d : X → K)
      (r U W t D : ℝ) (hU : 0 < U) (hW : 0 < W) (ht : 0 < t),
      U ≤ 1 → W ≤ 1 → t ≤ 1 → 0 < D → Zoom.Family x d r H →
      r/(U*W) < r₀ → r/(U*W) ≤ t →
      Balanced x (baseGrid hU hW) D →
      Balanced x (join (pointGrid hU hW ht) (lineGrid hU hW ht)) D →
      (∀ v, ∀ hv : 0 < v, r/(U*W) ≤ v → v ≤ t →
        Balanced x (pointGrid hU hW hv) D ∧ Balanced x (lineGrid hU hW hv) D) →
      ∃ v, ∃ hv : 0 < v, r/(U*W) ≤ v ∧ v ≤ t ∧
        let n := number x (baseGrid hU hW)
        let p := number x (pointGrid hU hW ht)
        let q := number x (lineGrid hU hW ht)
        let j := number x (join (pointGrid hU hW ht) (lineGrid hU hW ht))
        1 ≤ C*(1/(r/(U*W)))^η*D^4*t^dim K*(p*q/(n*j)) *
          Real.sqrt ((n / number x (pointGrid hU hW hv)) *
            (n / number x (lineGrid hU hW hv)) / v^(3*dim K)) := by
  classical
  obtain ⟨C,r₀,hC,h₀,estimate⟩ := h η hη
  have hO := overlap_pos K
  have hL := localCost_pos K
  refine ⟨64 * overlap K ^ 3 * localCost K * C, r₀, by positivity, h₀, ?_⟩
  intro I _ _ y g r U W t D hU hW ht hU' hW' ht' hD hf hsmall hr hbase hj hb
  let p := baseGrid hU hW
  let q := pointGrid hU hW ht
  let l := lineGrid hU hW ht
  let n := number y p
  have hn := number_pos y p
  have hρ := div_pos hf.pos (mul_pos hU hW)
  have hh := base_refinements hU hW ht ht'
  obtain ⟨S,hS,hheavy,hA,hB⟩ := heavy hbase hh.1 hh.2
  have : Nonempty S := hS.to_subtype
  obtain ⟨o,ho⟩ := hheavy.box hU hW hS
  have hzoom := hf.restrict S (o := o) (fun i hi => by
    obtain ⟨ha,hc,hd⟩ := ho ⟨i,hi⟩
    exact ⟨ha,hc.trans (by linarith only [hW]),hd⟩)
    hU hW hU' hW' ((div_le_one (mul_pos hU hW)).mp (hr.trans ht'))
  let P (v : ℝ) := if hv : 0 < v then 2*localCost K*D*n / number y (pointGrid hU hW hv) else 0
  let Q (v : ℝ) := if hv : 0 < v then 2*localCost K*D*n / number y (lineGrid hU hW hv) else 0
  have hM : 0 < 2 * overlap K * D * n / number y (join q l) :=
    div_pos (mul_pos (by positivity) hn) (number_pos y _)
  have hest := estimate _ t hρ hsmall hr ht' S (LocalBins y S q) (LocalBins y S l) _ _
    (localLabel y S q) (localLabel y S l) _ P Q hzoom hM
    (fun i j k ha hb => cross_residual o (y i) (y j) (y k) (g j)
      hU hW ht ht' (hf.shift j) hr (congrArg Subtype.val ha) (congrArg Subtype.val hb))
    (hheavy.joint hj hD.le)
  have hfinal : ∃ v, r/(U*W) ≤ v ∧ v ≤ t ∧
      1 ≤ C * (1/(r/(U*W)))^η * t^(dim K) * Fintype.card (LocalBins y S q) *
        Fintype.card (LocalBins y S l) * (2 * overlap K * D * n / number y (join q l)) *
          Real.sqrt (P v * Q v / v^(3*dim K)) := by
    apply hest
    intro v hv₀ hvt
    have hv := hρ.trans_le hv₀
    obtain ⟨hp,hl⟩ := hb v hv hv₀ hvt
    simp only [P,Q,dite_eq_left hv]
    have hnum : 0 < 2 * localCost K * D * n := mul_pos (by positivity) hn
    exact ⟨(div_pos hnum (number_pos y _)).le, (div_pos hnum (number_pos y _)).le,
      hheavy.point o hU hW hv ho hp hD.le, hheavy.line o hU hW hv ho hf hv₀ hl hD.le⟩
  obtain ⟨v,hv₀,hvt,hv'⟩ := hfinal
  have hv := hρ.trans_le hv₀
  refine ⟨v,hv,hv₀,hvt,?_⟩
  simp only [P,Q,dite_eq_left hv,LocalBins,Fintype.card_coe] at hv'
  exact combine_costs hC (by positivity) (by positivity) hD hO hL hn
    (number_pos y _) (number_pos y _) (by positivity) hA hB hv'

end Projective.Cells
