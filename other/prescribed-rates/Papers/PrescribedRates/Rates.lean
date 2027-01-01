/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Three distances at prescribed rates (v1, December 2026).
   Ryan Duff, research direction. OpenAI Codex developed the arguments, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/prescribed-rates-v1
   Source text under CC BY 4.0 where applicable, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: Lean 4 formalization, including adaptation of the companion proof
   in flyryan/three-body-lean at 8f22ebf4. See README.md. No endorsement implied.
-/

public import Papers.PrescribedRates.History

/-! # Geometry of the starting configuration -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.PrescribedRates.Space.Sides

variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {X Y : E} {n : ℕ}

/-- Squared area of the parallelogram on the two edges. -/
def area (X Y : E) := ⟪X, X⟫ * ⟪Y, Y⟫ - ⟪X, Y⟫ ^ 2

/-- The second directed edge is a scalar multiple of the first. -/
def Collinear (P : Triple3) : Prop := ∃ r : ℝ, b P = r • a P

lemma positive_a (hp : Sundman.ordinary P) : 0 < ⟪a P, a P⟫ :=
  real_inner_self_pos.mpr ((ordinary_edges P).mp hp).1

lemma area_zero (hx : 0 < ⟪X, X⟫) :
    area X Y = 0 ↔ ∃ r : ℝ, Y = r • X := by
  constructor
  · intro h
    have e : ⟪X, X⟫ • Y - ⟪X, Y⟫ • X = 0 := by
      rw [← @inner_self_eq_zero ℝ]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm X Y]
      unfold area at h
      linear_combination ⟪X, X⟫ * h
    refine ⟨⟪X, X⟫⁻¹ * ⟪X, Y⟫,?_⟩
    rw [mul_smul, ←sub_eq_zero.mp e, inv_smul_smul₀ hx.ne']
  rintro ⟨r, rfl⟩
  simp only [area, real_inner_smul_left, real_inner_smul_right]
  ring

lemma not_flat (hp : Sundman.ordinary P) (he : Equilateral P) : ¬Collinear P := by
  have ha := positive_a hp
  have hb : ⟪a P, a P⟫ = ⟪b P, b P⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact he.1
  have hc : ⟪b P, b P⟫ = ⟪c P, c P⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact he.2
  rw [Congruence.last] at hc
  simp only [inner_neg_left, inner_neg_right, inner_add_left, inner_add_right,
    real_inner_comm (a P) (b P), ←hb] at hc
  have hd : ⟪a P, b P⟫ = -⟪a P, a P⟫ / 2 := by linarith
  intro h
  have h0 := (area_zero (Y := b P) ha).mpr h
  rw [area, ←hb, hd] at h0
  nlinarith [sq_pos_of_pos ha]

/-- Collinearity removes the missing mixed product. The second triangle
is not assumed to have the same placement as the first. -/
lemma flat_skew (hc : Collinear P)
    (h : rows P V = rows Q W) : skew P V = skew Q W := by
  obtain ⟨r, hr⟩ := hc
  have same (i j : Fin 4) := Congruence.difference h i j
  have aa := same 0 0
  have ab := same 0 1
  have bb := same 1 1
  have av := same 2 0
  have bv := same 2 1
  simp only [Congruence.vectors, hr, Fin.isValue, Matrix.cons_val_zero,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq, Congruence.entry,
    Fin.reduceEq, and_false, and_true, or_self, ↓reduceIte, zero_ne_one, and_self,
    Matrix.cons_val_one, real_inner_smul_right, one_ne_zero, Matrix.cons_val,
    or_true] at aa ab bb av bv
  have hq : b Q = r • a Q := by
    apply sub_eq_zero.mp
    rw [← @inner_self_eq_zero ℝ]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (a Q) (b Q)]
    simp only [real_inner_self_eq_norm_sq]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at bb
    linear_combination -bb - r ^ 2 * aa + 2 * r * ab
  rw [hq, real_inner_smul_right] at bv
  unfold Congruence.half at bv
  linarith [congrArg (fun u => r * u) av]

end Papers.PrescribedRates.Space.Sides

end
end

/-! # A rotation with an optional translation along its axis -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace Papers.PrescribedRates.Space.Sides.Turn

variable {P : Triple3} {X Y : E}

/-- Cross product in the standard orientation of Euclidean three-space. -/
def cross (X Y : E) : E :=
  !₂[X 1 * Y 2 - X 2 * Y 1, X 2 * Y 0 - X 0 * Y 2, X 0 * Y 1 - X 1 * Y 0]

lemma cycle (X Y Z : E) : ⟪X, cross Y Z⟫ = ⟪Y, cross Z X⟫ := by
  simp [dot3, cross]
  ring

lemma ortho (X Y : E) : ⟪X, cross X Y⟫ = 0 := by
  simp [dot3, cross]
  ring

lemma swap (X Y : E) : cross X Y = -cross Y X := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

lemma add (Z X Y : E) : cross Z (X + Y) = cross Z X + cross Z Y := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

lemma square (X Y : E) : ⟪cross X Y, cross X Y⟫ = area X Y := by
  simp [dot3, area, cross, norm3]
  ring

/-- Put the origin of the velocity coordinates at the first body. -/
def pack (U V : E) : Triple3 := (0, U, U + V)

lemma first (U V : E) : a (pack U V) = U := sub_zero _
lemma second (U V : E) : b (pack U V) = V := add_sub_cancel_left _ _
lemma third (U V : E) : c (pack U V) = -(U + V) := zero_sub _

/-- Half the derivatives of the squared distances. Since the sides are
positive, these and the sides determine the ordinary distance rates. -/
def rates (P V : Triple3) := (⟪a P, a V⟫, ⟪b P, b V⟫, ⟪c P, c V⟫)

/-- Three real readings in cyclic order AB, BC, CA. -/
abbrev Rates := ℝ × ℝ × ℝ

/-- The only restriction on the three readings comes from differentiating
a signed length equality at a collinear triangle. -/
def Feasible (P : Triple3) (r : Rates) : Prop :=
  ∀ t : ℝ, b P = t • a P → t * r.2.2 = (1 + t) * (t * r.1 + r.2.1)

lemma necessary (P V : Triple3) : Feasible P (rates P V) := by
  intro t ht
  simp only [rates, Congruence.last, ht, inner_neg_left, inner_neg_right, inner_add_left,
    inner_add_right, real_inner_smul_left]
  ring

lemma off_axis (hp : Sundman.ordinary P) :
    ∃ z : E, ⟪a P, z⟫ = 0 ∧ 0 < ⟪z, z⟫ := by
  have pick : ∃ z, area (a P) z ≠ 0 := by
    by_contra! h
    have e := h !₂[1, 0, 0]
    have f := h !₂[0, 1, 0]
    have g := h !₂[0, 0, 1]
    have a := positive_a hp
    simp [area, dot3, norm3] at e f g a
    linarith
  obtain ⟨z, hz⟩ := pick
  refine ⟨cross (a P) z, ortho _ _, (real_inner_self_nonneg).lt_of_ne ?_⟩
  rwa [square, ne_comm]

variable {r : Rates}

/-- Two different velocity triples along the same line, except for a single
transverse component. This component is invisible in the first derivatives. -/
lemma along_line (hp : Sundman.ordinary P) (hc : Collinear P) (hr : Feasible P r) :
    ∃ V W, rates P V = r ∧ rates P W = r ∧ rows P V ≠ rows P W := by
  obtain ⟨t, ht⟩ := hc
  have hn : t ≠ 0 := by
    intro e
    apply ((ordinary_edges P).mp hp).2.1
    change b P = 0
    rw [ht, e, zero_smul]
  have ha := (positive_a hp).ne'
  let U := (r.1 / ⟪a P, a P⟫) • a P
  let V := (r.2.1 / (t * ⟪a P, a P⟫)) • a P
  have hu : ⟪a P, U⟫ = r.1 := by unfold U; rw [real_inner_smul_right, div_mul_cancel₀ _ ha]
  have hv : ⟪a P, V⟫ = r.2.1 / t := by
    unfold V
    rw [real_inner_smul_right, ← div_div, div_mul_cancel₀ _ ha]
  have same {B : E} (h : ⟪a P, B⟫ = r.1) : rates P (pack B V) = r := by
    rw [rates, first, second, third, Congruence.last, ht]
    simp only [inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,real_inner_smul_left,
      h, hv]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact mul_div_cancel₀ _ hn
    change -(-(r.1 + t * r.1) + -(r.2.1 / t + t * (r.2.1 / t))) = _
    field_simp
    linear_combination -(hr t ht)
  obtain ⟨z, hz, hz'⟩ := off_axis hp
  refine ⟨pack U V, pack (U + z) V, same hu, same (by rw [inner_add_right, hu, hz, add_zero]),?_⟩
  intro e
  have d := congrArg (fun v => v.1.2.2) e
  have o : ⟪U, z⟫ = 0 := by unfold U; rw [real_inner_smul_left, hz, mul_zero]
  simp only [rows, data, first, inner_add_left, inner_add_right, real_inner_comm U z, o] at d
  linarith

/-- On a noncollinear triangle choose the axis with projections 1,1,-2
on the successive edges and nonzero normal component. -/
lemma direction (hp : Sundman.ordinary P) (hc : ¬Collinear P) :
    ∃ z : E, ⟪a P, z⟫ = 1 ∧ ⟪b P, z⟫ = 1 ∧ ⟪c P, z⟫ = -2 ∧ ⟪z, cross (a P) (b P)⟫ ≠ 0 := by
  let X := a P
  let Y := b P
  have hd : area X Y ≠ 0 := mt (area_zero (positive_a hp)).mp hc
  let U := (⟪Y, Y⟫ - ⟪X, Y⟫) • X + (⟪X, X⟫ - ⟪X, Y⟫) • Y
  let z := (area X Y)⁻¹ • U + cross X Y
  have o : ⟪Y, cross X Y⟫ = 0 := by rw [swap, inner_neg_right, ortho, neg_zero]
  have x : ⟪X, z⟫ = 1 := by
    suffices ⟪X, U⟫ = area X Y by
      unfold z
      rw [inner_add_right, ortho, real_inner_smul_right, this,
        inv_mul_cancel₀ hd, add_zero]
    simp only [U, area, inner_add_right, real_inner_smul_right]
    ring
  have y : ⟪Y, z⟫ = 1 := by
    suffices ⟪Y, U⟫ = area X Y by
      unfold z
      rw [inner_add_right, o, real_inner_smul_right, this,
        inv_mul_cancel₀ hd, add_zero]
    simp only [U, area, inner_add_right, real_inner_smul_right, real_inner_comm X Y]
    ring
  refine ⟨z, x, y,?_,?_⟩
  · rw [Congruence.last, inner_neg_left, inner_add_left, x, y]
    norm_num
  change ⟪z, cross X Y⟫ ≠ 0
  simp only [z, U, inner_add_left, real_inner_smul_left, ortho, o, square, mul_zero, zero_add]
  exact hd

/-- A dilation, an axial component and a rigid rotation. -/
def change (z X : E) (q l s : ℝ) := q • X + l • z + s • cross z X

/-- Vertex velocities realizing the first two edge changes of (4). -/
def trial (P : Triple3) (z : E) (q l m s : ℝ) :=
  pack (change z (a P) q l s) (change z (b P) q m s)

lemma closing (P : Triple3) (z : E) (q l m s : ℝ) :
    c (trial P z q l m s) = change z (c P) q (-(l + m)) s := by
  have neg : cross z (-(a P + b P)) = -cross z (a P + b P) := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [trial, third, Congruence.last P]
  unfold change
  rw [neg, add]
  module

/-- The two readings which involve velocity are even in s. -/
lemma datum (X z : E) (q l s : ℝ) :
    data X (change z X q l s) =
      (⟪X, X⟫, q * ⟪X, X⟫ + l * ⟪X, z⟫,
       q ^ 2 * ⟪X, X⟫ + 2 * q * l * ⟪X, z⟫ + l ^ 2 * ⟪z, z⟫ + s ^ 2 * area z X) := by
  have hz : ⟪X, cross z X⟫ = 0 := by rw [swap, inner_neg_right, ortho, neg_zero]
  simp only [data,change,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm z (cross z X), real_inner_comm X (cross z X), real_inner_comm X z,
    hz, ortho, square, Prod.mk.injEq]
  exact ⟨trivial, by ring, by ring⟩

lemma equal_rows (P : Triple3) (z : E) (q l m : ℝ) :
    rows P (trial P z q l m 1) = rows P (trial P z q l m (-1)) := by
  rw [rows, rows, closing, closing]
  simp only [trial, first, second, datum, neg_sq]

lemma different (P : Triple3) (z : E) (q l m : ℝ) (h : ⟪z, cross (a P) (b P)⟫ ≠ 0) :
    skew P (trial P z q l m 1) ≠ skew P (trial P z q l m (-1)) := by
  simp only [skew, trial, first, second, change, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (b P) (cross z (a P)),
    cycle (a P) z (b P), cycle (b P) z (a P), swap (b P) (a P), inner_neg_right]
  intro e
  exact h (by linarith)

lemma away (P : Triple3) (z : E) (q l m : ℝ)
    (ha : ⟪a P, z⟫ = 1) (hb : ⟪b P, z⟫ = 1) (hc : ⟪c P, z⟫ = -2) :
    ¬Uniform P (trial P z q l m 1) := by
  intro h
  rw [Uniform, rows, closing] at h
  simp only [trial, first, second, datum, Prod.mk.injEq, ha, hb, hc] at h
  obtain ⟨⟨ab, u, _⟩, bc, v, t⟩ := h
  rw [ab] at u
  rw [bc] at v
  have x : l=0 := by linarith
  have y : m=0 := by linarith
  rw [area, area, real_inner_comm (b P) z, real_inner_comm (c P) z, hb, hc, bc, x, y] at t
  linarith

lemma projection (P : Triple3) (z : E) (q l m s : ℝ)
    (ha : ⟪a P, z⟫ = 1) (hb : ⟪b P, z⟫ = 1) (hc : ⟪c P, z⟫ = -2) :
    rates P (trial P z q l m s) =
    (q * ⟪a P, a P⟫ + l, q * ⟪b P, b P⟫ + m, q * ⟪c P, c P⟫ + 2 * (l + m)) := by
  have e (X : E) (u : ℝ) :
      ⟪X, change z X q u s⟫ = q * ⟪X, X⟫ + u * ⟪X, z⟫ :=
    congrArg (fun v => v.2.1) (datum X z q u s)
  rw [rates, closing, trial, first, second, e, e, e, ha, hb, hc]
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))

/-- Every noncollinear release admits two velocity triples with the given
rates. The rows agree, yet the skew differs and the rows are not uniform. -/
theorem alternatives (hp : Sundman.ordinary P) (hn : ¬Collinear P) (r : Rates) :
    ∃ V W, rates P V = r ∧ rates P W = r ∧ rows P V = rows P W ∧
      skew P V ≠ skew P W ∧ ¬Uniform P V := by
  obtain ⟨z, x, y, w, d⟩ := direction hp hn
  let A := ⟪a P, a P⟫
  let B := ⟪b P, b P⟫
  let C := ⟪c P, c P⟫
  have h : 0 < 2 * A + 2 * B - C := by
    have e : 2 * A + 2 * B - C = ⟪a P - b P, a P - b P⟫ := by
      simp only [A, B, C, Congruence.last, inner_neg_left, inner_neg_right, inner_add_left,
        inner_add_right, inner_sub_left, inner_sub_right]
      ring
    rw [e]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr fun eq => hn ⟨1, by rw [one_smul, eq]⟩)
  let q := (2 * r.1 + 2 * r.2.1 - r.2.2) / (2 * A + 2 * B - C)
  let l := r.1 - q * A
  let m := r.2.1 - q * B
  have same (s : ℝ) : rates P (trial P z q l m s) = r := by
    rw [projection _ _ _ _ _ _ x y w]
    change (q * A + l, q * B + m, q * C + 2 * (l + m)) = _
    have k : q * (2 * A + 2 * B - C) = 2 * r.1 + 2 * r.2.1 - r.2.2 := div_mul_cancel₀ _ h.ne'
    simp only [l, m, Prod.ext_iff]
    exact ⟨by ring, by ring, by linarith⟩
  exact ⟨_, _, same 1, same (-1), equal_rows P z q l m, different P z q l m d,
    away P z q l m x y w⟩

end Papers.PrescribedRates.Space.Sides.Turn

end
end

/-! # Exact order for each initial triangle -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Papers.PrescribedRates.Space.Sides

open Papers.PrescribedRates.Space.Sides.Turn (Rates Feasible)

variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {r : Rates} {n : ℕ}

lemma two (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) :
    Observations 2 f g ↔ rows P V = rows Q W := by
  have hf := dynamics H hp
  have hg := dynamics K hq
  rw [←show Three 2 (observed f) (observed g) ↔ Observations 2 f g from
    ⟨observe hf, convert_obs hf hg⟩, second hf hg, rows_iff, triple_inputs H, triple_inputs K]

theorem line (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) (hc : Collinear P) :
    Observations 2 f g ↔ History D F f g := by
  refine ⟨?_, fun h => h.tests H 2⟩
  intro h
  have hr := (two H K hp hq).mp h
  exact (inputs H K hp hq).mp ⟨hr, .inl (flat_skew hc hr)⟩

lemma initial {T i j : ℝ} {u v : Trace} {x y z X Y Z : Row}
    (H : Law T i u x y z) (K : Law T j v X Y Z)
    (e : x.s 0 = X.s 0) (r : x.h 0 = X.h 0) : Same 1 x.s X.s :=
  ((Same.zero r).scale 2).rise e H.size K.size

/-- Equal entries of the triple of radial products. -/
def Level (r : Rates) : Prop := r.1 = r.2.1 ∧ r.2.1 = r.2.2

open Classical in
/-- The least order as a function of the positions and radial products. -/
def order (P : Triple3) (r : Rates) : ℕ :=
  if Collinear P then 2 else if Equilateral P then if Level r then 5 else 4 else 3

open Classical in
lemma order_equilateral (hp : Sundman.ordinary P) (he : Equilateral P) :
    order P r = if Level r then 5 else 4 := by
  rw [order, ite_eq_right (not_flat hp he), ite_eq_left he]

theorem readings (H : MaximalFlight M P V D f) :
    Turn.rates P V = ((observed f).a.h 0, (observed f).b.h 0, (observed f).c.h 0) := by
  simp only [Turn.rates, observed, record, Edge.row, edge, H.position, H.velocity.deriv]

/-- The radial products used in the order test are directly observable.
Each is the initial length multiplied by its ordinary derivative. -/
theorem measured (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P) :
    Turn.rates P V =
      (‖a P‖ * deriv (fun t => ‖a (f t)‖) 0,
       ‖b P‖ * deriv (fun t => ‖b (f t)‖) 0,
       ‖c P‖ * deriv (fun t => ‖c (f t)‖) 0) := by
  have side {X : Edge} {T i : ℝ} {u : Trace} {Y Z : Row}
      (l : Law T i u X.row Y Z) (r : Same 1 X.row.s X.row.s) :
      X.row.h 0 = ‖X.q 0‖ * deriv (fun t => ‖X.q t‖) 0 := by
    have d := (sqrt_row l.pos r).left.diff.self_of_nhds.hasDerivAt
    have e := l.size.self_of_nhds.unique (d.pow 2)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at e
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (by rw [e, mul_assoc])
  have k := dynamics H hp
  have z := (k.regular 1).1.sizes
  rw [readings H, ←H.position]
  exact congrArg₂ Prod.mk (side k.first z.a)
    (congrArg₂ Prod.mk (side k.second z.b) (side k.third z.c))

lemma level_iff (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P) :
    Level (Turn.rates P V) ↔ EqualRates f := by
  have hf := dynamics H hp
  change _ ↔ deriv (observed f).a.s 0 = deriv (observed f).b.s 0 ∧
    deriv (observed f).b.s 0 = deriv (observed f).c.s 0
  rw [readings H, hf.first.size.eq.eq_of_nhds, hf.second.size.eq.eq_of_nhds,
    hf.third.size.eq.eq_of_nhds]
  simp [Level]

lemma same_first (H : MaximalFlight M P V D f) (K : MaximalFlight M P W F g)
    (hp : Sundman.ordinary P)
    (hr : Turn.rates P V = Turn.rates P W) : Observations 1 f g := by
  rw [readings H, readings K, Prod.mk.injEq, Prod.mk.injEq] at hr
  have p := dynamics H hp
  have q := dynamics K hp
  have e : (observed f).a.s 0 = (observed g).a.s 0 ∧
      (observed f).b.s 0 = (observed g).b.s 0 ∧ (observed f).c.s 0 = (observed g).c.s 0 := by
    simp only [observed, record, Edge.row, edge, H.position, K.position, and_self]
  exact observe p ⟨initial p.first q.first e.1 hr.1, initial p.second q.second e.2.1 hr.2.1,
    initial p.third q.third e.2.2 hr.2.2⟩

lemma equal_initial (H : MaximalFlight M P V D f) (he : Equilateral P) :
    EqualLengths 0 (observed f) := by
  rw [← H.position] at he
  exact ⟨.zero he.1, .zero he.2⟩

lemma equal_through_one (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P)
    (he : Equilateral P) (hl : Level (Turn.rates P V)) :
    EqualLengths 1 (observed f) := by
  rw [readings H] at hl
  have e := equal_initial H he
  have p := dynamics H hp
  exact ⟨initial p.first p.second e.ab.value hl.1, initial p.second p.third e.bc.value hl.2⟩

/-- A full answer for every pair of solutions. The position and the
velocity of the second solution need not be known. -/
theorem enough (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) :
    Observations (order P (Turn.rates P V)) f g ↔ History D F f g := by
  unfold order
  split_ifs with h e r
  · exact line H K hp hq h
  · exact five H K hp hq
  · exact four H K hp hq (mt (level_iff H hp).mpr r)
  · exact three H K hp hq e

/-- The only competitor positions used in the sharpness proof are P itself. -/
lemma until_last (hn : ¬Collinear P) (H : MaximalFlight M P V D f) (K : MaximalFlight M P W F g)
    (hp : Sundman.ordinary P)
    (hr : rows P V = rows P W) :
    Observations (order P (Turn.rates P V) - 1) f g := by
  have more (j : ℕ) (e : EqualLengths j (observed f)) : Observations (j + 3) f g := by
    have hf := dynamics H hp
    apply observe hf
    exact (compare_orders hf (dynamics K hp)).mpr
      ⟨rows_iff.mpr (by rw [triple_inputs H, triple_inputs K, hr]), .inr e⟩
  rw [order, ite_eq_right hn]
  split_ifs with he hl
  · exact more 1 (equal_through_one H hp he hl)
  · exact more 0 (equal_initial H he)
  · exact (two H K hp hp).mpr hr

end Papers.PrescribedRates.Space.Sides
end
end

/-! # Sharpness for prescribed positions and rates -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Papers.PrescribedRates.Space.Sides
open Papers.PrescribedRates.Space.Sides.Turn (Rates Feasible)

/-- Only the first solution must start at the prescribed data.
The competing triangle can be arbitrary. -/
def Determines (M : Masses) (P : Triple3) (r : Rates) (n : ℕ) :=
  ∀ ⦃V Q W D F f g⦄, MaximalFlight M P V D f → MaximalFlight M Q W F g → Sundman.ordinary Q →
    Turn.rates P V = r → Observations n f g → History D F f g

end Papers.PrescribedRates.Space.Sides
end
end
