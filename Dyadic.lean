module

public import OneStep

/-!
# Exact dyadic decomposition of residual and line cutoffs
-/

@[expose] public section
noncomputable section
namespace Projective.HighLow.Dyadic
open Finset Cells
open scoped Classical

variable {K : Type} [RCLike K]

def interval (r x : ℝ) : Prop := -r ≤ x ∧ x < r
def box (r : ℝ) (z : K) : Prop := interval r (RCLike.re z) ∧ interval r (RCLike.im z)
def side (x : ℝ) : ℝ := if x < 0 then -1 else 1
def bits : Finset ℝ := {-1, 1}
abbrev Sign := ℝ × ℝ
def signs (K : Type) [RCLike K] : Finset Sign :=
  bits ×ˢ (if (RCLike.I : K) = 0 then {0} else bits)
def quadrant (z : K) : Sign :=
  (side (RCLike.re z), if (RCLike.I : K) = 0 then 0 else side (RCLike.im z))
def offset (r : ℝ) (p : Sign) : K :=
  (((r * p.1 : ℝ) : K)) + (((r * p.2 : ℝ) : K)) * RCLike.I

theorem signs_card (K : Type) [RCLike K] :
    (signs K).card = 2 ^ dim K := by
  have hb : bits.card = 2 := by
    rw [bits, card_insert_of_notMem (by norm_num), card_singleton]
  rw [signs, card_product, hb, dim]
  split <;> simp [hb]

theorem side_mem (x : ℝ) : side x ∈ bits := by
  unfold side bits
  split <;> simp

theorem quadrant_mem (z : K) : quadrant z ∈ signs K := by
  rw [quadrant, signs, mem_product]
  refine ⟨side_mem _, ?_⟩
  split <;> simp [side_mem]

theorem interval_split {r p : ℝ} (hp : p ∈ bits) (x : ℝ) :
    interval r (x - r * p) ↔ interval (2 * r) x ∧ p = side x := by
  simp only [bits, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl <;> unfold interval side <;> split <;>
    norm_num <;> first | constructor <;> intro h <;> constructor <;> linarith | intro h; linarith

theorem im_I {K : Type} [RCLike K] (h : (RCLike.I : K) ≠ 0) :
    RCLike.im (RCLike.I : K) = 1 := by
  have hn : RCLike.im (RCLike.I : K) ≠ 0 := fun h' => h (RCLike.ext (by simp) (by simp [h']))
  exact mul_left_cancel₀ hn (by rw [RCLike.I_im, mul_one])

theorem box_split {r : ℝ} (hr : 0 < r) {p : Sign} (hp : p ∈ signs K) (z : K) :
    box r (z - offset r p) ↔ box (2 * r) z ∧ p = quadrant z := by
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
  rw [box, box, quadrant, Prod.ext_iff]
  simp only [offset, map_sub, map_add, RCLike.ofReal_re, RCLike.ofReal_im, RCLike.mul_re,
    RCLike.mul_im, RCLike.I_re, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
  rw [interval_split hp₁]
  by_cases h : (RCLike.I : K) = 0
  · rw [ite_eq_left h] at hp₂ ⊢
    have h₀ : p.2 = 0 := mem_singleton.mp hp₂
    have hr' : 0 < 2 * r := by positivity
    simp [RCLike.im_eq_zero h z, h₀, interval, hr, hr', hr.le, hr'.le]
  · rw [ite_eq_right h] at hp₂ ⊢
    rw [im_I h, mul_one, interval_split hp₂]
    tauto

def cutoff (r : ℝ) (z : K) : ℝ := if box (300 * r) z then 1 / r ^ dim K else 0

theorem cutoff_split {r : ℝ} (hr : 0 < r) (z : K) :
    cutoff (2 * r) z =
      (1 / ((signs K).card : ℝ)) * ∑ g ∈ signs K, cutoff r (z - offset (300 * r) g) := by
  have hp : 0 < 300 * r := by positivity
  rw [sum_eq_single_of_mem (quadrant z) (quadrant_mem z)]
  · rw [cutoff, cutoff, box_split hp (quadrant_mem z), and_iff_left rfl,
      show 300 * (2 * r) = 2 * (300 * r) by ring, signs_card, Nat.cast_pow, Nat.cast_ofNat]
    split
    · rw [mul_pow, one_div_mul_one_div]
    · rw [mul_zero]
  · intro g hg hne
    rw [cutoff, box_split hp hg, ite_eq_right (fun h => hne h.2)]

theorem box_norm {r : ℝ} {z : K} (hz : box r z) : ‖z‖ ≤ 2 * r := by
  have hI : ‖(RCLike.I : K)‖ ≤ 1 := by rw [RCLike.norm_I]; split <;> simp
  conv_lhs => arg 1; rw [← RCLike.re_add_im z]
  apply (norm_add_le _ _).trans
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, two_mul]
  exact add_le_add (abs_le.mpr ⟨hz.1.1, hz.1.2.le⟩)
    ((mul_le_of_le_one_right (abs_nonneg _) hI).trans (abs_le.mpr ⟨hz.2.1, hz.2.2.le⟩))

theorem cutoff_bounds {r : ℝ} (hr : 0 < r) :
    CutoffAt (cutoff r : K → ℝ) 100 1000 r (1 / r ^ dim K) := by
  refine ⟨by norm_num, by norm_num, by positivity, ?_, ?_⟩
  · intro z
    unfold cutoff
    split
    · exact (abs_of_nonneg (by positivity)).le
    · rw [abs_zero]; positivity
  · intro z hz
    have hb : box (300 * r) z := by_contra fun h => hz (ite_eq_right h)
    exact (box_norm hb).trans (by linarith)

variable {r : ℝ} {O : Finset (K × K)}

def Inside (r : ℝ) (O : Finset (K × K)) : Prop := ∀ z ∈ O, box r z.1 ∧ box r z.2

abbrev Jitter := Sign × Sign
def jitter (K : Type) [RCLike K] := signs K ×ˢ signs K
def delta (r : ℝ) (p : Jitter) : K × K := (offset r p.1, offset r p.2)
def expand (r : ℝ) (O : Finset (K × K)) :=
  (O ×ˢ jitter K).image fun z => z.1 + delta r z.2

theorem expand_info (hr : 0 < r) (hO : Inside r O)
    {z : (K × K) × Jitter} (hz : z ∈ O ×ˢ jitter K) :
    let b := z.1 + delta r z.2
    (box (2 * r) b.1 ∧ box (2 * r) b.2) ∧ z.2 = (quadrant b.1, quadrant b.2) := by
  intro b
  obtain ⟨ho, hp⟩ := mem_product.mp hz
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
  obtain ⟨h₁, h₂⟩ := hO _ ho
  have ha := (box_split hr hp₁ b.1).mp (by simpa only [b, delta, Prod.fst_add,
    add_sub_cancel_right] using h₁)
  have hb := (box_split hr hp₂ b.2).mp (by simpa only [b, delta, Prod.snd_add,
    add_sub_cancel_right] using h₂)
  exact ⟨⟨ha.1, hb.1⟩, Prod.ext ha.2 hb.2⟩

theorem expand_inj (hr : 0 < r) (hO : Inside r O) :
    Set.InjOn (fun z : (K × K) × Jitter => z.1 + delta (K := K) r z.2) ↑(O ×ˢ jitter K) := by
  intro x hx y hy he
  have h := (expand_info hr hO hx).2
  dsimp only at he
  rw [he, ← (expand_info hr hO hy).2] at h
  rw [h] at he
  exact Prod.ext (add_right_cancel he) h

theorem Inside.expand (hr : 0 < r) (hO : Inside r O) : Inside (2 * r) (expand r O) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  exact (expand_info hr hO hy).1

def avg {α : Type} (s : Finset α) (f : α → ℝ) : ℝ := 1 / (s.card : ℝ) * ∑ a ∈ s, f a

theorem avg_expand (hr : 0 < r) (hO : Inside r O) (f : K × K → ℝ) :
    avg (expand r O) f = avg O (fun z => avg (jitter K) (fun p => f (z + delta r p))) := by
  unfold avg expand
  rw [card_image_of_injOn (expand_inj hr hO), sum_image (expand_inj hr hO),
    card_product, Nat.cast_mul, sum_product, ← mul_sum, ← mul_assoc, one_div_mul_one_div]

abbrev Triple := Jitter × Sign
def triples (K : Type) [RCLike K] := jitter K ×ˢ signs K
def weight (_p : ↥(triples K)) : ℝ := 1 / ((triples K).card : ℝ)
def shift (r : ℝ) (a : K) (p : ↥(triples K)) : K :=
  offset r p.val.1.1 * a + offset r p.val.1.2 + offset (300 * r) p.val.2

theorem triples_card (K : Type) [RCLike K] : (triples K).card = 2 ^ (3 * dim K) := by
  rw [triples, jitter, card_product, card_product, signs_card, ← pow_add, ← pow_add]
  congr 1
  omega

theorem weight_sum (K : Type) [RCLike K] : ∑ p : ↥(triples K), weight p = 1 := by
  have hp : 0 < (triples K).card := by rw [triples_card]; positivity
  rw [show (∑ p : ↥(triples K), weight p) =
    ∑ _p : ↥(triples K), 1 / ((triples K).card : ℝ) from rfl,
    sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div,
    div_self (by positivity)]

theorem offset_bound (hr : 0 < r) {p : Sign} (hp : p ∈ signs K) :
    ‖(offset r p : K)‖ ≤ 2 * r := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp hp
  have hh : |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
    simp only [bits, mem_insert, mem_singleton] at h₁
    have h : p.2 = 0 ∨ p.2 = -1 ∨ p.2 = 1 := by
      split at h₂
      · exact Or.inl (mem_singleton.mp h₂)
      · exact Or.inr (by simpa only [bits, mem_insert, mem_singleton] using h₂)
    rcases h₁ with he | he <;> rcases h with hf | hf | hf <;> norm_num [he, hf]
  have hI : ‖(RCLike.I : K)‖ ≤ 1 := by rw [RCLike.norm_I]; split <;> simp
  unfold offset
  apply (norm_add_le _ _).trans
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_mul, abs_mul, abs_of_pos hr, two_mul]
  exact add_le_add (mul_le_of_le_one_right hr.le hh.1)
    ((mul_le_of_le_one_right (by positivity) hI).trans (mul_le_of_le_one_right hr.le hh.2))

theorem shift_bound (hr : 0 < r) {a : K} (ha : ‖a‖ ≤ 6) (p : ↥(triples K)) :
    ‖shift r a p‖ ≤ 1000 * r := by
  obtain ⟨he, hg⟩ := mem_product.mp p.property
  obtain ⟨he₁, he₂⟩ := mem_product.mp he
  have hu := mul_le_mul (offset_bound hr he₁) ha (norm_nonneg _) (by positivity)
  unfold shift
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul]
  linarith only [hu, offset_bound hr he₂, offset_bound (by positivity : 0 < 300 * r) hg, hr]

theorem coarse_at (hr : 0 < r) (a b : K) (z : K × K) :
    avg (jitter K) (fun p => cutoff (2 * r) (evalAt a b (z + delta r p))) =
    ∑ p : ↥(triples K), weight p * cutoff r (evalAt a b z - shift r a p) := by
  let f (p : Triple) := cutoff r (evalAt a b z -
    (offset r p.1.1 * a + offset r p.1.2 + offset (300 * r) p.2))
  change _ = ∑ p : ↥(triples K), (1 / ((triples K).card : ℝ)) * f p.val
  rw [← mul_sum, sum_coe_sort (triples K) f, triples, card_product, Nat.cast_mul,
    sum_product, ← one_div_mul_one_div, mul_assoc, mul_sum, avg]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [cutoff_split hr]
  congr 1
  apply sum_congr rfl
  intro g _
  unfold f
  congr 1
  simp only [evalAt, delta, Prod.fst_add, Prod.snd_add]
  ring

variable {X : Type} (x : X → Shift.Flag K) (d : X → K)

def line (j : X) : K × K := ((x j).c, d j)
def entry (O : Finset (K × K)) (r : ℝ) (i j : X) :=
  avg O (fun z => cutoff r (evalAt (x i).a (x i).b (line x d j + z)))

theorem difference (hr : 0 < r) (hO : Inside r O) (i j : X) :
    entry x d (expand r O) (2 * r) i j - entry x d O r i j =
      (1 / (O.card : ℝ)) * ∑ o ∈ O,
        weightedDiff (cutoff r) (fun i => (x i).a) (fun i => (x i).b)
          weight (fun i => shift r (x i).a) i (line x d j + o) := by
  rw [entry, entry, avg_expand hr hO, avg, avg, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro o _
  simp only [← add_assoc (line x d j) o, coarse_at hr, weightedDiff, diffAt, mul_sub,
    sum_sub_distrib]
  rw [← sum_mul, weight_sum, one_mul]

theorem entry_nonneg (O : Finset (K × K)) (r : ℝ) (hr : 0 < r) (i j : X) :
    0 ≤ entry x d O r i j := by
  unfold entry avg
  apply mul_nonneg (by positivity)
  refine sum_nonneg fun z _ => ?_
  unfold cutoff
  split <;> positivity

theorem residual_error {i j : X} (ha : ‖(x i).a‖ ≤ 6) {z : K × K}
    (hz : box r z.1 ∧ box r z.2) :
    ‖evalAt (x i).a (x i).b (line x d j + z) - Shift.residual (x j) (d j) (x i)‖ ≤
      14 * r := by
  rw [show evalAt (x i).a (x i).b (line x d j + z) - Shift.residual (x j) (d j) (x i) =
    -(z.1 * (x i).a + z.2) by
      simp only [evalAt, line, Prod.fst_add, Prod.snd_add, Shift.residual]
      ring, norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have h₁ := box_norm hz.1
  linarith only [mul_le_mul h₁ ha (norm_nonneg _) ((norm_nonneg _).trans h₁), box_norm hz.2]

theorem entry_lower (hr : 0 < r) (hO : Inside r O) (hp : 0 < O.card)
    (i j : X) (ha : ‖(x i).a‖ ≤ 6)
    (he : ‖Shift.residual (x j) (d j) (x i)‖ ≤ 250 * r) :
    1 / r ^ dim K ≤ entry x d O r i j := by
  have hm (z : K × K) (hz : z ∈ O) :
      cutoff r (evalAt (x i).a (x i).b (line x d j + z)) = 1 / r ^ dim K := by
    let a := evalAt (x i).a (x i).b (line x d j + z)
    have hn : ‖a‖ < 300 * r := by
      apply (norm_le_norm_sub_add a (Shift.residual (x j) (d j) (x i))).trans_lt
      linarith only [residual_error x d (j := j) ha (hO z hz), he, hr]
    have aux (t : ℝ) (ht : |t| ≤ ‖a‖) : interval (300 * r) t :=
      ⟨(abs_lt.mp (ht.trans_lt hn)).1.le, (abs_lt.mp (ht.trans_lt hn)).2⟩
    exact ite_eq_left ⟨aux _ (RCLike.abs_re_le_norm a), aux _ (RCLike.abs_im_le_norm a)⟩
  unfold entry avg
  rw [sum_congr rfl hm, sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel (by positivity),
    one_mul]

theorem entry_zero (hO : Inside r O) (i j : X) (ha : ‖(x i).a‖ ≤ 6)
    (he : 614 * r < ‖Shift.residual (x j) (d j) (x i)‖) :
    entry x d O r i j = 0 := by
  unfold entry avg
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun z hz => ite_eq_right ?_
  intro hm
  let v := Shift.residual (x j) (d j) (x i)
  let a := evalAt (x i).a (x i).b (line x d j + z)
  have h₁ := residual_error x d (j := j) ha (hO z hz)
  rw [norm_sub_rev] at h₁
  exact (not_le_of_gt he) (by linarith only [h₁, box_norm hm, norm_le_norm_sub_add v a])

/-! ## A finite family of offsets on the common lattice -/

variable {n : ℕ}

def slots (K : Type) [RCLike K] (m : ℕ) :=
  range m ×ˢ (if (RCLike.I : K) = 0 then {0} else range m)

def node (n : ℕ) (p : ℕ × ℕ) : K :=
  (((p.1 : ℝ) / n : ℝ) : K) + (((p.2 : ℝ) / n : ℝ) : K) * RCLike.I

theorem node_coordinates {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ slots K m) :
    RCLike.re (node n p : K) = (p.1 : ℝ) / n ∧
    RCLike.im (node n p : K) = (p.2 : ℝ) / n := by
  simp only [node, map_add, RCLike.ofReal_re, RCLike.ofReal_im, RCLike.mul_re, RCLike.mul_im,
    RCLike.I_re, mul_zero, zero_mul, sub_zero, add_zero, zero_add, true_and]
  by_cases h : (RCLike.I : K) = 0
  · have hp' := (mem_product.mp hp).2
    rw [ite_eq_left h, mem_singleton] at hp'
    simp [hp']
  · rw [im_I h, mul_one]

structure Valid (n : ℕ) (r : ℝ) (O : Finset (K × K)) : Prop where
  inside : Inside r O
  lattice : ∀ z ∈ O, z.1 ∈ scalarLattice K n ∧ z.2 ∈ scalarLattice K n
  size : ((n : ℝ) * r) ^ (2 * dim K) ≤ (O.card : ℝ)

theorem Valid.nonempty (hn : 0 < n) (hr : 0 < r) (hO : Valid n r O) :
    0 < O.card := by
  have h : (0 : ℝ) < O.card := lt_of_lt_of_le (by positivity) hO.size
  exact_mod_cast h

theorem first_offsets (K : Type) [RCLike K] (hn : 0 < n) (hr : 0 < r) :
    ∃ O : Finset (K × K), Valid n r O := by
  let m := ⌈(n : ℝ) * r⌉₊
  let V := (slots K m).image (node (K := K) n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hV : ∀ z ∈ V, box r z ∧ z ∈ scalarLattice K n := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨h₁, h₂⟩ := node_coordinates (n := n) hp
    have hl : p.1 < m := mem_range.mp (mem_product.mp hp).1
    have hu : p.2 < m := by
      have hp' := (mem_product.mp hp).2
      split at hp'
      · rw [mem_singleton] at hp'
        rwa [hp']
      · exact mem_range.mp hp'
    have ht (j : ℕ) (hj : j < m) : interval r ((j : ℝ) / n) := by
      have hlt := Nat.lt_ceil.mp hj
      exact ⟨(neg_nonpos.mpr hr.le).trans (by positivity),
        (div_lt_iff₀ hn').mpr (by rwa [mul_comm])⟩
    refine ⟨⟨h₁.symm ▸ ht _ hl, h₂.symm ▸ ht _ hu⟩,
      (p.1 : ℤ), (p.2 : ℤ), ?_, ?_⟩
    · rw [h₁, Int.cast_natCast]; field_simp
    · rw [h₂, Int.cast_natCast]; field_simp
  have hinj : Set.InjOn (node (K := K) n) (↑(slots K m) : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    obtain ⟨ha, hb⟩ := node_coordinates (n := n) hp
    obtain ⟨hc, hd⟩ := node_coordinates (n := n) hq
    rw [he, hc] at ha
    rw [he, hd] at hb
    exact Prod.ext (by exact_mod_cast (div_left_inj₀ hn'.ne').mp ha.symm)
      (by exact_mod_cast (div_left_inj₀ hn'.ne').mp hb.symm)
  have hv : V.card = m ^ dim K := by
    rw [show V = _ from rfl, card_image_of_injOn hinj, slots, card_product, card_range, dim]
    split
    · simp
    · simp [sq]
  refine ⟨V ×ˢ V, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨(hV _ (mem_product.mp hz).1).1, (hV _ (mem_product.mp hz).2).1⟩
  · intro z hz
    exact ⟨(hV _ (mem_product.mp hz).1).2, (hV _ (mem_product.mp hz).2).2⟩
  · rw [card_product, hv, ← pow_add, ← two_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _

theorem Valid.double (hr : 0 < r) (hO : Valid n r O)
    (hoff : ∀ p ∈ signs K, offset r p ∈ scalarLattice K n) :
    Valid n (2 * r) (expand r O) := by
  refine ⟨hO.inside.expand hr, ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨o,p⟩, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨ho, h⟩ := mem_product.mp hp
    obtain ⟨h₁, h₂⟩ := hO.lattice _ ho
    exact ⟨(scalarLattice K n).add_mem h₁ (hoff _ (mem_product.mp h).1),
      (scalarLattice K n).add_mem h₂ (hoff _ (mem_product.mp h).2)⟩
  · rw [expand, card_image_of_injOn (expand_inj hr hO.inside), card_product, jitter,
      card_product, signs_card, ← pow_add, ← two_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, show (n : ℝ) * (2 * r) = (n * r) * 2 by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right hO.size (by positivity)

theorem offset_rat {r : ℝ} (hr : ScalarRat (r : K)) {p : Sign} (hp : p ∈ signs K) :
    ScalarRat (offset r p : K) := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp hp
  have h (x : ℝ) (hx : x ∈ bits) : ScalarRat (x : K) := by
    rcases mem_insert.mp hx with rfl | h'
    · simpa using (ScalarRat.real (K := K) (-1))
    · rw [mem_singleton] at h'
      simpa [h'] using (ScalarRat.real (K := K) 1)
  have hi : ScalarRat (p.2 : K) := by
    split at h₂
    · rw [mem_singleton] at h₂
      simpa [h₂] using (ScalarRat.zero (K := K))
    · exact h _ h₂
  unfold offset
  rw [RCLike.ofReal_mul, RCLike.ofReal_mul]
  exact (hr.mul (h _ h₁)).add ((hr.mul hi).mul ScalarRat.imaginary)

theorem shift_rat {a : K} (ha : ScalarRat a) (hr : ScalarRat (r : K))
    (p : ↥(triples K)) : ScalarRat (shift r a p) := by
  obtain ⟨hu,hg⟩ := mem_product.mp p.property
  obtain ⟨he,hf⟩ := mem_product.mp hu
  have h' : ScalarRat (((300 * r : ℝ) : K)) := by
    rw [RCLike.ofReal_mul]
    exact ScalarRat.mul (by simpa using (ScalarRat.real (K := K) 300)) hr
  exact (((offset_rat hr he).mul ha).add (offset_rat hr hf)).add (offset_rat h' hg)

variable {m : ℕ} {v : ℕ → ℝ}

theorem offset_sequence (hn : 0 < n) (hv : ∀ k, 0 < v k)
    (hs : ∀ k, v k = 2 * v (k+1))
    (ho : ∀ k ≤ m, ∀ p ∈ signs K, offset (v k) p ∈ scalarLattice K n) :
    ∃ O : ℕ → Finset (K × K), (∀ k ≤ m, Valid n (v k) (O k)) ∧
      ∀ k < m, O k = expand (v (k+1)) (O (k+1)) := by
  obtain ⟨A, hA⟩ := first_offsets K hn (hv m)
  let F : ℕ → Finset (K × K) := Nat.rec A (fun j V => expand (v (m-j)) V)
  have hF (j : ℕ) (hj : j ≤ m) : Valid n (v (m-j)) (F j) := by
    induction j with
    | zero => exact hA
    | succ j ih =>
      have h := (ih (by omega)).double (hv _) (ho _ (by omega))
      rw [show 2 * v (m-j) = v (m-(j+1)) by
        conv_rhs => rw [hs, show m - (j + 1) + 1 = m - j by omega]] at h
      exact h
  refine ⟨fun k => F (m-k), ?_, ?_⟩
  · intro k hk
    have h := hF (m-k) (by omega)
    rwa [show m-(m-k) = k by omega] at h
  · intro k hk
    dsimp only
    rw [show m-k = (m-(k+1)) + 1 by omega]
    change expand (v (m - (m - (k+1)))) _ = _
    rw [show m - (m - (k+1)) = k+1 by omega]

variable [Fintype X]

/-- All point and line coordinates needed by the kernel, at every scale. -/
theorem request_set (hx : ∀ i, ScalarRat (x i).a ∧ ScalarRat (x i).b ∧
    ScalarRat (x i).c ∧ ScalarRat (d i))
    (hv : ∀ k, ScalarRat ((v k) : K)) (m : ℕ) :
    ∃ U : Finset K, (∀ z ∈ U, ScalarRat z) ∧
      (∀ i, (x i).a ∈ U ∧ (x i).c ∈ U ∧ d i ∈ U) ∧
      (∀ k ≤ m, ∀ p ∈ signs K, (offset (v k) p : K) ∈ U) ∧
      (∀ k ≤ m, ∀ i, ∀ p : ↥(triples K), shift (v k) (x i).a p ∈ U) := by
  let I := range (m+1)
  let A := univ.biUnion fun i => {(x i).a, (x i).c, d i}
  let B := I.biUnion fun k => (signs K).image (offset (K := K) (v k))
  let C := I.biUnion fun k => univ.biUnion fun i => univ.image (shift (v k) (x i).a)
  refine ⟨A ∪ (B ∪ C), ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact (hx i).1
      · exact (hx i).2.2.1
      · exact (hx i).2.2.2
    rcases mem_union.mp h with h | h
    · obtain ⟨k, _, hk⟩ := mem_biUnion.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      exact offset_rat (hv k) hp
    · obtain ⟨k, _, hk⟩ := mem_biUnion.mp h
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hk
      obtain ⟨p,_,rfl⟩ := mem_image.mp hi
      exact shift_rat (hx i).1 (hv k) p
  · intro i
    have ha (z : K) (hz : z ∈ ({(x i).a, (x i).c, d i} : Finset K)) : z ∈ A ∪ (B ∪ C) :=
      mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, hz⟩)
    exact ⟨ha _ (by simp), ha _ (by simp), ha _ (by simp)⟩
  · intro k hk p hp
    exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr
      ⟨k, mem_range.mpr (by omega), mem_image_of_mem _ hp⟩))
  · intro k hk i p
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
      ⟨k, mem_range.mpr (by omega), mem_biUnion.mpr ⟨i, mem_univ _,
        mem_image_of_mem _ (mem_univ p)⟩⟩))

def coeff (h : ℕ) := comparisonCoeff h 13 100 1000

def budget (h : ℕ) := max 4000 (coeff h * 2 ^ (3*h))

theorem budget_large (h : ℕ) : 4000 ≤ budget h := le_max_left _ _

theorem point_mono {a b : X → K} {C R : ℝ} (h : PointBalls a b R C) (hr : r ≤ R) :
    PointBalls a b r C := by
  intro u v
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h u v)
  intro j hj
  obtain ⟨hm, h₁, h₂⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hm, h₁.trans hr, h₂.trans hr⟩

omit [Fintype X] in
theorem line_inside {S : Finset (K × K)} (hS : Truncation (scalarLattice K n) 5000000 S)
    (hO : Valid n r O) (hr : r ≤ 1)
    (hc : ∀ i, (x i).c ∈ scalarLattice K n ∧ d i ∈ scalarLattice K n)
    (hb : ∀ i, ‖(x i).a‖ ≤ 6 ∧ ‖(x i).b‖ ≤ 6 ∧ ‖(x i).c‖ ≤ 6 ∧ ‖d i‖ ≤ 30)
    (i : X) (z : K × K) (hz : z ∈ O) : line x d i + z ∈ S := by
  obtain ⟨ha,hd⟩ := hO.lattice z hz
  obtain ⟨hu,hv⟩ := hO.inside z hz
  refine (hS.mem _).mpr ⟨⟨(scalarLattice K n).add_mem (hc i).1 ha, ?_⟩,
    (scalarLattice K n).add_mem (hc i).2 hd, ?_⟩
  · exact (norm_add_le (x i).c z.1).trans (by linarith only [hr, (hb i).2.2.1, box_norm hu])
  · exact (norm_add_le (d i) z.2).trans (by linarith only [hr, (hb i).2.2.2, box_norm hv])

theorem Valid.density (hO : Valid n r O) (hn : 0 < n) (hr : 0 < r) :
    1 / (O.card : ℝ) ≤ (13 / (13 * (n : ℝ) * r)) ^ (2 * dim K) := by
  rw [show (13 / (13 * (n : ℝ) * r)) = 1 / (n * r : ℝ) by ring, div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) hO.size

theorem rescale_bound {P Q t : ℝ} {h s : ℕ} (hr : 0 < r) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    coeff h * t ^ 2 * s * P * Q / r ^ (3*h) ≤
      budget h * t ^ 2 * s * P * Q / (2*r) ^ (3*h) := by
  rw [mul_pow, ← div_div, div_le_div_iff_of_pos_right (by positivity),
    le_div_iff₀ (by positivity)]
  have hb : coeff h * 2 ^ (3*h) ≤ budget h := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ t ^ 2 * s * P * Q by positivity)]

theorem step_change {S : Finset (K × K)} {U : Finset K} (hn : 0 < n)
    (hS : Truncation (scalarLattice K n) 5000000 S)
    (G : LineGrid S (dim K) (13 * n) r) (hO : Valid n r O)
    (hu : ∀ z ∈ U, z ∈ scalarLattice K n) (hm : ContainsMoves (scalarLattice K n) U)
    (ha : ∀ i, (x i).a ∈ U ∧ (x i).c ∈ U ∧ d i ∈ U)
    (he : ∀ i, ∀ p : ↥(triples K), shift r (x i).a p ∈ U)
    (hb : ∀ i, ‖(x i).a‖ ≤ 6 ∧ ‖(x i).b‖ ≤ 6 ∧ ‖(x i).c‖ ≤ 6 ∧ ‖d i‖ ≤ 30)
    {s : ℕ} {P Q : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hs : budget (dim K) < 2 ^ s * (2 * r))
    (hP : PointBalls (fun i => (x i).a) (fun i => (x i).b) (budget (dim K) * (2 * r)) P)
    (hQ : PointBalls (fun i => (x i).c) d (budget (dim K) * (2 * r)) Q) :
    |(∑ i, ∑ j, entry x d (expand r O) (2 * r) i j) -
      (∑ i, ∑ j, entry x d O r i j)| ≤
      Real.sqrt (budget (dim K) * (Fintype.card X : ℝ) ^ 2 * s * P * Q /
        (2 * r) ^ (3 * dim K)) := by
  have hr := G.radius
  have hl := budget_large (dim K)
  have hm' := mul_le_mul_of_nonneg_right hl hr.le
  have hc (i : X) := And.intro (hu _ (ha i).2.1) (hu _ (ha i).2.2)
  have ht (i : X) : ‖(x i).a‖ ≤ 1000 ∧ ‖(x i).b‖ ≤ 1000 :=
    ⟨(hb i).1.trans (by norm_num), (hb i).2.1.trans (by norm_num)⟩
  have hh (i : X) (p : ↥(triples K)) := shift_bound hr (hb i).1 p
  have hc' (i j : X) : PairCovers S (cutoff r) 100 r (x i).a (x i).b
      (x j).a (x j).b (shift r (x i).a) (shift r (x j).a) :=
    hS.pairCovers hm (cutoff_bounds hr) hr G.small (by norm_num) (ht i).1 (ht i).2
      (ha i).1 (ha j).1 (fun p => ⟨he i p, hh i p⟩) (fun p => ⟨he j p, hh j p⟩)
  have hD : (6 + 2 * r) ^ 2 + 1 ≤ 100 := by
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 6 + 2 * r)
      (by linarith only [G.small] : 6 + 2 * r ≤ 8) 2]
  refine le_trans ?_ (Real.sqrt_le_sqrt (rescale_bound hr hp hq))
  exact G.translated_comparison (cutoff_bounds hr) (fun p => by unfold weight; positivity)
    (weight_sum K) hh (by linarith only [hl, hs]) hp (point_mono hP (by linarith only [hm',hr]))
    ht hc' O (fun z hz => ⟨box_norm (hO.inside z hz).1, box_norm (hO.inside z hz).2⟩)
    (hO.density hn hr) hq (point_mono hQ (by linarith only [hm',hr]))
    (fun i => (hb i).2.2.1) hD (line_inside x d hS hO G.small hc hb) _ _
    (difference x d hr hO.inside)

end Projective.HighLow.Dyadic

namespace Projective.HighLow
open Finset Cells _root_.Projective.HighLow.Dyadic

/-- The finite high-low inequality for all the prescribed dyadic steps.
One common, arbitrarily fine rational grid works for every comparison. -/
theorem one_step (K : Type) [RCLike K] : OneStep K := by
  have hl := budget_large (dim K)
  refine ⟨budget (dim K), by linarith only [hl], ?_⟩
  intro X _ x d hx hb w hw hw' m
  let v (k : ℕ) := (w : ℝ) / 2 ^ k
  have hv (k : ℕ) : 0 < v k := by unfold v; positivity
  have hs (k : ℕ) : v k = 2 * v (k+1) := by unfold v; rw [pow_succ]; ring
  have hv' (k : ℕ) : v k ≤ 1 := by
    exact (div_le_one (by positivity : 0 < (2 : ℝ) ^ k)).mpr
      (hw'.trans (one_le_pow₀ (by norm_num)))
  have hlo (k : ℕ) (hk : k ≤ m) : v m ≤ v k :=
    div_le_div_of_nonneg_left hw.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  have hvq (k : ℕ) : ScalarRat ((v k : ℝ) : K) := by
    simpa only [v, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
      ScalarRat.real (K := K) (w / 2 ^ k)
  obtain ⟨U, hU, ha, ho, he⟩ := request_set x d hx hvq m
  obtain ⟨n, S, hn, _, hu, hm, hS, grid⟩ :=
    exists_comparison_grid U hU (hv m) 5000000
  obtain ⟨O, hO, hseq⟩ := offset_sequence (K := K) (m := m) hn hv hs
    (fun k hk p hp => hu _ (ho k hk p hp))
  have hv₀ : v 0 = (w : ℝ) := by simp [v]
  refine ⟨fun k => entry x d (O k) (v k), entry_nonneg x d _ _ (hv 0), ?_, ?_, ?_⟩
  · intro i j hij
    rw [← hv₀] at hij ⊢
    have h := hO 0 (Nat.zero_le m)
    exact entry_lower x d (hv 0) h.inside (h.nonempty hn (hv 0)) i j (hb i).1 hij
  · intro i j hij
    apply entry_zero x d (hO m le_rfl).inside i j (hb i).1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hl]) (hv m).le) hij
  · intro k hk s P Q hp hq hstep hP hQ
    have hk' : k+1 ≤ m := hk
    have G := grid (v (k+1)) (hlo _ hk') (hv' _)
    change budget (dim K) < 2 ^ s * v k at hstep
    change PointBalls _ _ (budget (dim K) * v k) P at hP
    change PointBalls _ _ (budget (dim K) * v k) Q at hQ
    change |(∑ i, ∑ j, entry x d (O k) (v k) i j) -
      (∑ i, ∑ j, entry x d (O (k+1)) (v (k+1)) i j)| ≤
      Real.sqrt (budget (dim K) * (Fintype.card X : ℝ) ^ 2 * s * P * Q /
        (v k) ^ (3 * dim K))
    rw [hseq k hk]
    rw [hs k] at hstep hP hQ ⊢
    exact step_change x d hn hS G (hO _ hk') hu hm ha (he _ hk') hb hp hq hstep hP hQ

end Projective.HighLow
