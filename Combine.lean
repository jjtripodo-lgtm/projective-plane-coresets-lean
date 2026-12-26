module

public import Incidence
public import Frames
public import Away
public import Results

/-!
# Uniform bounds on positive amplitude bands

Pass to a single coordinate frame at a cost of at most six. When the lower
endpoint of the band is small, the frame also gives a lower bound on the
second affine coefficient. The packing bound applies directly at larger endpoints.
-/

@[expose] public section
namespace Projective

/-- The small positive bands, with one coefficient bounded away from zero. -/
def Near (K : Type) [RCLike K] (p : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] (s x : ι → Site K) (e : Project.Frame) (d r : ℝ),
      0 < d → d ≤ r → r ≤ 1 / 100 →
      (∀ i, Project.InChart e (s i)) →
      (∀ i, 1 / 5 ≤ ‖Chart.B e (x i)‖) →
      (∀ i, r ≤ amp (x i) (s i) ∧ amp (x i) (s i) < 2 * r) →
      (∀ i j, i ≠ j → born (x i) (s i) + d ^ 2 < born (x i) (s j)) →
      (Fintype.card ι : ℝ) ≤ C * (1 / d) ^ (p + ζ)

theorem bands_of_near {K : Type} [RCLike K] {p : ℝ} {n : ℕ}
    (hp : PairPack K n) (hn : (n : ℝ) ≤ p) (h : Near K p) : PositiveBandBound K p := by
  intro ζ hζ
  obtain ⟨C, hC, near⟩ := h ζ hζ
  obtain ⟨D, hD, far⟩ := away hp
  refine ⟨6 * (C + D), 1, by positivity, one_pos, ?_⟩
  intro d hd hd' r hdr _ A f hm hg
  obtain ⟨T, e, hT, hcard, he⟩ := common_frame A f
  let x : T → Site K := fun i => i.val
  let s : T → Site K := fun i => f i.val
  have hs (i : T) : Project.InChart e (s i) := (he i.val i.property).1
  have hband (i : T) : r ≤ amp (x i) (s i) ∧ amp (x i) (s i) < 2 * r :=
    hm i.val (hT i.property)
  have hgap (i j : T) (hij : i ≠ j) : born (x i) (s i) + d ^ 2 < born (x i) (s j) :=
    hg i.val (hT i.property) j.val (hT j.property) (fun h => hij (Subtype.ext h))
  have hc : (A.card : ℝ) ≤ 6 * (Fintype.card T : ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast hcard
  rw [mul_assoc]
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rcases le_total r (1 / 100) with hr | hr
  · have hb (i : T) : 1 / 5 ≤ ‖Chart.B e (x i)‖ := by
      apply (he i.val i.property).2
      change amp (x i) (s i) ≤ 1 / 20
      linarith only [(hband i).2, hr]
    exact (near T s x e d r hd hdr hr hs hb hband hgap).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity))
  · have hpow : (1 / d) ^ n ≤ (1 / d) ^ (p + ζ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hd).mpr hd'.le)
        (hn.trans (le_add_of_nonneg_right hζ.le))
    exact (far T s x e d hd hd'.le hs (fun i => hr.trans (hband i).1) hgap).trans
      (mul_le_mul (le_add_of_nonneg_left hC.le) hpow (by positivity) (by positivity))

end Projective
