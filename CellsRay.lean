module

public import Uniform
public import RayLocal

/-!
# The branching profile on the real domain

On the admissible domain the profile is the actual normalized logarithm of
the occupied count at each scale. Its arbitrary extension by zero outside
the domain has no role in the regularity or product inequalities.
-/

@[expose] public section
noncomputable section
namespace Projective.Cells

open Shift

variable {K X : Type} [RCLike K] [Fintype X] {u v w : ℝ}

def ofDomain (h : Ray.Domain u v w) : Index :=
  ⟨u, v, w, h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩

theorem unit_of_domain (h : Ray.Domain u v w) : UnitIndex (ofDomain h) :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

open scoped Classical in
def ray (x : X → Flag K) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) : Ray.Profile :=
  fun u v w => if h : Ray.Domain u v w then branch x r hr hr1.le (ofDomain h) else 0

variable {x : X → Flag K} {r a A D η : ℝ} {hr : 0 < r} {hr1 : r < 1}

theorem ray_eq (x : X → Flag K) (hr : 0 < r) (hr1 : r < 1) (h : Ray.Domain u v w) :
    ray x r hr hr1 u v w = branch x r hr hr1.le (ofDomain h) := by
  simp only [ray, dite_eq_left h]

theorem ray_label (x : X → Flag K) (hr : 0 < r) (hr1 : r < 1) (p : Index) (hp : UnitIndex p) :
    ray x r hr hr1 p.x p.y p.z = branch x r hr hr1.le p :=
  ray_eq x hr hr1 ⟨p.hx, p.hy, p.hz, hp.1, hp.2.1, hp.2.2, p.admissible⟩

variable [Nonempty X]

/-- All comparable pairs and all pairs with admissible meet satisfy the
scale-selection hypotheses with a common explicit error. -/
theorem Uniform.regular (h : Uniform x r hr hr1 a D) (hD : 1 ≤ D)
    (hη : loss K r (subFactor K D) ≤ η) :
    Ray.Regular (ray x r hr hr1) η := by
  constructor
  · intro u v w U V W hp hq hu hv hw
    rw [ray_eq x hr hr1 hp, ray_eq x hr hr1 hq]
    have hpq : ofDomain hp ≤ ofDomain hq := ⟨hu, hv, hw⟩
    have hε := (loss_bounds K hr hr1 hD).1.trans hη
    obtain ⟨hl, hU⟩ := log_increment x hr hr1 hpq
    exact ⟨(neg_le_neg hε).trans hl, hU.trans (add_le_add le_rfl hε)⟩
  · intro u v w U V W hp hq hm
    let p := ofDomain hp
    let q := ofDomain hq
    have hm' : min p.z q.z ≤ min p.x q.x + min p.y q.y := (ofDomain hm).admissible
    have hp' := unit_of_domain hp
    have hq' := unit_of_domain hq
    have hj : UnitIndex (Index.sup p q) :=
      ⟨max_le hp'.1 hq'.1, max_le hp'.2.1 hq'.2.1, max_le hp'.2.2 hq'.2.2⟩
    have hmax : Ray.Domain (max u U) (max v V) (max w W) :=
      ⟨(Index.sup p q).hx, (Index.sup p q).hy, (Index.sup p q).hz, hj.1, hj.2.1, hj.2.2,
        (Index.sup p q).admissible⟩
    rw [ray_eq x hr hr1 hp, ray_eq x hr hr1 hq, ray_eq x hr hr1 hm, ray_eq x hr hr1 hmax]
    exact (log_submodularity x hr hr1 (p := p) (q := q) hm' (zero_lt_one.trans_le hD)
      (h.balanced _ (unit_of_domain hm)) (h.balanced _ hj)).trans (add_le_add le_rfl hη)

/-- The product-face estimate includes x + y = 1. It compares to the
actual value at the origin, whose logarithm need not vanish. -/
theorem Uniform.lower (h : Uniform x r hr hr1 a D) (hD : 1 ≤ D)
    (hη : loss K r (subFactor K D) ≤ η)
    (hb : ∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 5)
    (hA : A ≤ a / dim K) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    Ray.F (ray x r hr hr1) 0 0 + A * (u + v) - η ≤ Ray.F (ray x r hr hr1) u v := by
  have h₀ : Ray.Domain 0 0 0 := by norm_num [Ray.Domain]
  have hp : Ray.Domain u v (u+v) :=
    ⟨hu, hv, add_nonneg hu hv, by linarith, by linarith, huv, le_rfl⟩
  unfold Ray.F
  rw [zero_add, ray_eq x hr hr1 h₀, ray_eq x hr hr1 hp]
  let p := ofDomain hp
  have h₁ := centered_product x hr hr1 (p := p) hD rfl hb (h.count p rfl huv)
  change a / (dim K : ℝ) * (u+v) - loss K r (subFactor K D) ≤
    branch x r hr hr1.le (ofDomain hp) - branch x r hr hr1.le (ofDomain h₀) at h₁
  linarith only [h₁, hη, mul_le_mul_of_nonneg_right hA (add_nonneg hu hv)]

/-- The same radius cutoff works for every finite family over the field. -/
theorem ray_bounds (K : Type) [RCLike K] {η : ℝ} (he : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, ∀ hr : 0 < r, ∀ hr1 : r < 1, r < r₀ →
      ∀ (X : Type) [Fintype X] [Nonempty X] (x : X → Flag K) (a A : ℝ),
      Uniform x r hr hr1 a ((1/r) ^ (η/16)) →
      (∀ i, ‖(x i).a‖ ≤ 1 ∧ ‖(x i).b‖ ≤ 1 ∧ ‖(x i).c‖ ≤ 5) →
      A ≤ a / dim K →
      Ray.Regular (ray x r hr hr1) η ∧
        ∀ u v, 0 ≤ u → 0 ≤ v → u+v ≤ 1 →
          Ray.F (ray x r hr hr1) 0 0 + A*(u+v) - η ≤ Ray.F (ray x r hr hr1) u v := by
  obtain ⟨r₀,h₀,hcut⟩ := loss_small K he
  refine ⟨r₀,h₀,?_⟩
  intro s hs hs' hsmall Y _ _ y b B h hb hB
  have hD := Real.one_le_rpow ((one_le_div hs).mpr hs'.le) (by positivity : 0 ≤ η/16)
  have hη := hcut s hs hs' hsmall
  exact ⟨h.regular hD hη, fun _ _ => h.lower hD hη hb hB⟩

end Projective.Cells
