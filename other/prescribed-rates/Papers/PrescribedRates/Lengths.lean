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

public import Papers.PrescribedRates.Equations

/-! # The scalar equations for physical edge vectors -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.PrescribedRates.Space.Sides

open Papers.PrescribedRates.Release

/-- The three distances in cyclic order AB, BC, CA. -/
def distances (P : Triple3) := (‖P.2.1 - P.1‖, ‖P.2.2 - P.2.1‖, ‖P.1 - P.2.2‖)

/-- A directed edge and its relative velocity as functions of time. -/
structure Edge where
  /-- The vector from the first endpoint to the second. -/
  q : ℝ → E
  /-- The velocity of the second endpoint relative to the first. -/
  u : ℝ → E

/-- The three scalar entries attached to a moving edge. -/
def Edge.row (x : Edge) : Row :=
  ⟨fun t => ‖x.q t‖ ^ 2, fun t => ⟪x.q t, x.u t⟫, fun t => ‖x.u t‖ ^ 2⟩

/-- The alternating product of two moving edges. -/
def Edge.skew (x y : Edge) (t : ℝ) :=
  ⟪x.q t, y.u t⟫ - ⟪x.u t, y.q t⟫

/-- Closure of the directed triangle in both positions and velocities. -/
structure Cycle (x y z : Edge) : Prop where
  sides : ∀ t, z.q t = -(x.q t + y.q t)
  speeds : ∀ t, z.u t = -(x.u t + y.u t)

variable {X Y Z : Edge}

lemma Cycle.rotate (h : Cycle X Y Z) : Cycle Y Z X := by
  constructor
  · intro t
    rw [h.sides]
    abel
  intro t
  rw [h.speeds]
  abel

lemma Cycle.skew (h : Cycle X Y Z) : X.skew Y = Y.skew Z := by
  funext t
  simp only [Edge.skew, h.sides, h.speeds, inner_neg_right, inner_add_right]
  rw [real_inner_comm (Y.q t) (X.u t), real_inner_comm (Y.u t) (X.q t),
    real_inner_comm (Y.q t) (Y.u t)]
  ring

lemma Cycle.inner (h : Cycle X Y Z) (t : ℝ) :
    mid X.row Y.row Z.row t = ⟪X.q t, Y.q t⟫ := by
  simp only [mid, Edge.row, h.sides, norm_neg, norm_add_sq_real]
  ring

lemma Cycle.speed (h : Cycle X Y Z) (t : ℝ) :
    changeMid X.row Y.row Z.row t - X.skew Y t = 2 * ⟪X.u t, Y.q t⟫ := by
  simp only [changeMid, Edge.row, Edge.skew, h.sides, h.speeds, inner_neg_right,
    inner_neg_left, inner_add_right, inner_add_left]
  rw [real_inner_comm (Y.q t) (X.u t)]
  ring

variable {t T i j k : ℝ}

/-- Relative acceleration along the first two edges in cyclic order. -/
def vec (T i : ℝ) (X Y Z : Edge) (t : ℝ) :=
  along T i X.row Z.row t • X.q t + across i Y.row Z.row t • Y.q t

lemma Cycle.force_proj (h : Cycle X Y Z) (T i t : ℝ) :
    ⟪X.q t, vec T i X Y Z t⟫ = force T i X.row Y.row Z.row t := by
  rw [vec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, force, h.inner]
  rfl

lemma Cycle.work_proj (h : Cycle X Y Z) (T i t : ℝ) :
    2 * ⟪X.u t, vec T i X Y Z t⟫ =
      work T i X.row Y.row Z.row t - across i Y.row Z.row t * X.skew Y t := by
  rw [vec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (X.q t) (X.u t), work]
  rw [sub_eq_iff_eq_add.mp (h.speed t)]
  change 2 * (_ + _) = 2 * _ *⟪X.q t, X.u t⟫ + _ - _
  ring

lemma Cycle.twist_proj (h : Cycle X Y Z) (T i j t : ℝ) :
    ⟪X.q t, vec T j Y Z X t⟫ - ⟪vec T i X Y Z t, Y.q t⟫ =
      twist T i j X.row Y.row Z.row t := by
  simp only [vec, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, twist, h.inner, h.rotate.rotate.inner]
  rw [real_inner_comm (X.q t) (Z.q t)]
  change _ - (_ + _ * ‖Y.q t‖ ^ 2) = _ + _ - _ * ‖Y.q t‖ ^ 2
  ring

/-- The vector equations for one edge near a collision-free observation. -/
structure Moves (T i : ℝ) (X Y Z : Edge) : Prop where
  mass : 0 < i
  nonzero : X.q 0 ≠ 0
  speed : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt X.q (X.u t) t
  accel : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt X.u (vec T i X Y Z t) t

lemma Moves.project (h : Moves T i X Y Z) (g : Cycle X Y Z) :
    Law T i (X.skew Y) X.row Y.row Z.row := by
  refine ⟨h.mass, pow_pos (norm_pos_iff.mpr h.nonzero) _,?_,?_,?_⟩
  · exact h.speed.mono (fun _ ht => ht.norm_sq)
  · filter_upwards [h.speed, h.accel] with t hu hv
    have hd := hu.inner ℝ hv
    rw [g.force_proj, real_inner_self_eq_norm_sq, add_comm] at hd
    exact hd
  filter_upwards [h.accel] with t ht
  have hd := ht.norm_sq
  rw [g.work_proj] at hd
  exact hd

lemma spin_rate (g : Cycle X Y Z) (hx : Moves T i X Y Z) (hy : Moves T j Y Z X) :
    Rate (X.skew Y) (twist T i j X.row Y.row Z.row) := by
  filter_upwards [hx.speed, hx.accel, hy.speed, hy.accel] with t ha hb hc hd
  have hw := (ha.inner ℝ hd).sub (hb.inner ℝ hc)
  rw [add_comm _ ⟪X.u t, Y.u t⟫, add_sub_add_left_eq_sub] at hw
  rw [g.twist_proj] at hw
  exact hw

/-- The three scalar rows and the additional alternating coordinate. -/
def record (X Y Z : Edge) : Shape := ⟨X.row, Y.row, Z.row, X.skew Y⟩

theorem projection (g : Cycle X Y Z) (hx : Moves T i X Y Z)
    (hy : Moves T j Y Z X) (hz : Moves T k Z X Y) : Dynamics T i j k (record X Y Z) := by
  have hy' := hy.project g.rotate
  have hz' := hz.project g.rotate.rotate
  rw [←g.skew] at hy'
  rw [←g.rotate.skew, ←g.skew] at hz'
  exact ⟨hx.project g, hy', hz', spin_rate g hx hy⟩

end Papers.PrescribedRates.Space.Sides

namespace Papers.PrescribedRates.Space.Sides

open Papers.PrescribedRates.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}

lemma Cycle.vec_formula (h : Cycle X Y Z) (T i t : ℝ) :
    vec T i X Y Z t = (-(T - i)) • pull (X.q t) +
      i • (pull (Y.q t) + pull (Z.q t)) := by
  simp only [vec, along, across, factor, Edge.row, Real.sqrt_sq (norm_nonneg _), pull,
    inv_pow, h.sides]
  module

/-- The directed edge from A to B. -/
def a (q : Triple3) := q.2.1 - q.1

/-- The directed edge from B to C. -/
def b (q : Triple3) := q.2.2 - q.2.1

/-- The directed edge from C to A. -/
def c (q : Triple3) := q.1 - q.2.2

lemma reverse (x y : E) : pull (x - y) = -pull (y - x) := by
  unfold pull
  rw [norm_sub_rev x y, ←smul_neg, neg_sub]

/-- The gravitational constant times the total mass. -/
def total (M : Masses) := M.G * M.total

/-- Gravity times the mass opposite AB. -/
def oppositeA (M : Masses) := M.G * M.m₃

/-- Gravity times the mass opposite BC. -/
def oppositeB (M : Masses) := M.G * M.m₁

/-- Gravity times the mass opposite CA. -/
def oppositeC (M : Masses) := M.G * M.m₂

lemma accelA (M : Masses) (P : Triple3) :
    a (M.accel P) = (-(total M - oppositeA M)) • pull (a P) +
      oppositeA M • (pull (b P) + pull (c P)) := by
  unfold a b c Masses.accel total oppositeA Masses.total
  dsimp only
  rw [reverse P.1 P.2.2]
  module

lemma accelB (M : Masses) (P : Triple3) :
    b (M.accel P) = (-(total M - oppositeB M)) • pull (b P) +
      oppositeB M • (pull (c P) + pull (a P)) := by
  unfold a b c Masses.accel total oppositeB Masses.total
  dsimp only
  rw [reverse P.1 P.2.2]
  module

lemma accelC (M : Masses) (P : Triple3) :
    c (M.accel P) = (-(total M - oppositeC M)) • pull (c P) +
      oppositeC M • (pull (a P) + pull (b P)) := by
  unfold a b c Masses.accel total oppositeC Masses.total
  dsimp only
  rw [reverse P.1 P.2.2]
  module

/-- Extract an edge from the positions and the same difference from the velocities. -/
def edge (u : Triple3 → E) (f : ℝ → Triple3) : Edge :=
  ⟨fun t => u (f t), fun t => u (deriv f t)⟩

/-- The scalar data associated to a physical motion. -/
def observed (f : ℝ → Triple3) :=
  record (edge a f) (edge b f) (edge c f)

lemma triangle (f : ℝ → Triple3) : Cycle (edge a f) (edge b f) (edge c f) := by
  constructor <;> intro t <;> simp only [edge, a, b, c] <;> abel

/-- Taking this edge commutes with taking a time derivative. -/
def LinearEdge (u : Triple3 → E) :=
  ∀ ⦃g : ℝ → Triple3⦄ ⦃V : Triple3⦄ ⦃t : ℝ⦄, HasDerivAt g V t →
    HasDerivAt (fun y => u (g y)) (u V) t

lemma linearA : LinearEdge a := by
  intro g w t ht
  obtain ⟨ha, hb, _⟩ := Signal.by_body ht
  exact hb.sub ha

lemma linearB : LinearEdge b := by
  intro g w t ht
  obtain ⟨_, hb, hc⟩ := Signal.by_body ht
  exact hc.sub hb

lemma linearC : LinearEdge c := by
  intro g w t ht
  obtain ⟨ha, _, hc⟩ := Signal.by_body ht
  exact ha.sub hc

lemma vector_motion (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P)
    {u v w : Triple3 → E} (h : Cycle (edge u f) (edge v f) (edge w f))
    (hl : LinearEdge u) (hu : u P ≠ 0) (hi : 0 < i)
    (he : ∀ Q, u (M.accel Q) = (-(total M - i)) • pull (u Q) + i • (pull (v Q) + pull (w Q))) :
    Moves (total M) i (edge u f) (edge v f) (edge w f) := by
  have hh := H.flight
  have hs := Signal.regular_near (hh.laws _ hh.origin) (by rw [H.position];exact ho)
  refine ⟨hi, by simpa only [edge, H.position] using hu,?_,?_⟩
  · filter_upwards [hs, hh.isOpen.mem_nhds hh.origin] with t ht hm
    exact hl ((hh.laws _ hm).regular ht).2.1.hasDerivAt
  filter_upwards [hs, hh.isOpen.mem_nhds hh.origin] with t ht hm
  have hw := hl ((hh.laws _ hm).regular ht).2.2
  rw [he] at hw
  rw [h.vec_formula]
  exact hw

theorem dynamics (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    Dynamics (total M) (oppositeA M) (oppositeB M) (oppositeC M) (observed f) := by
  obtain ⟨ha, hb, hc⟩ := (ordinary_edges _).mp ho
  have ht := triangle f
  exact projection ht
    (vector_motion H ho ht linearA ha (mul_pos M.grav M.h₃) (accelA M))
    (vector_motion H ho ht.rotate linearB hb (mul_pos M.grav M.h₁) (accelB M))
    (vector_motion H ho ht.rotate.rotate linearC hc (mul_pos M.grav M.h₂) (accelC M))

end Papers.PrescribedRates.Space.Sides

end
end

/-! # The nine scalar data and the remaining mixed product -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.PrescribedRates.Space.Sides

open Papers.PrescribedRates.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}
variable {p q : Shape} {x y : Row}

/-- The pairwise distances in the order AB, BC, CA, at every physical time. -/
def History (D F : Set ℝ) (f g : ℝ → Triple3) :=
  D = F ∧ ∀ t ∈ D, distances (f t) = distances (g t)

/-- The value and derivatives up to n of each distance. No squared distances,
energy, angular momentum, velocities or direction measurements occur here. -/
def Observations (n : ℕ) (f g : ℝ → Triple3) :=
  ∀ i ≤ n,
    iteratedDeriv i (fun t => ‖(f t).2.1 - (f t).1‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).2.1 - (g t).1‖) 0 ∧
    iteratedDeriv i (fun t => ‖(f t).2.2 - (f t).2.1‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).2.2 - (g t).2.1‖) 0 ∧
    iteratedDeriv i (fun t => ‖(f t).1 - (f t).2.2‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).1 - (g t).2.2‖) 0

lemma sqrt_row {X Y : Edge} (hx : 0 < X.row.s 0)
    (hs : Same n X.row.s Y.row.s) :
    Same n (fun t => ‖X.q t‖) (fun t => ‖Y.q t‖) := by
  simpa only [Edge.row, Real.sqrt_sq (norm_nonneg _)] using hs.root hx

lemma observe (P : Dynamics T i j k (observed f))
    (h : Three n (observed f) (observed g)) : Observations n f g := by
  have ha := sqrt_row P.first.pos h.a
  have hb := sqrt_row P.second.pos h.b
  have hc := sqrt_row P.third.pos h.c
  exact fun m hm => ⟨ha.jets _ hm, hb.jets _ hm, hc.jets _ hm⟩

lemma convert_obs (H : Dynamics T i j k (observed f))
    (K : Dynamics T i j k (observed g))
    (h : Observations n f g) : Three n (observed f) (observed g) := by
  have r := (H.regular n).1.sizes
  have s := (K.regular n).1.sizes
  have hh {x y : Trace} (a : Same n x x) (b : Same n y y)
      (he : ∀ m ≤ n, iteratedDeriv m x 0 = iteratedDeriv m y 0) :
      Same n (fun t => x t ^ 2) (fun t => y t ^ 2) :=
    Same.sq ⟨a.left, b.left, he⟩
  exact ⟨hh (sqrt_row H.first.pos r.a) (sqrt_row K.first.pos s.a) (fun m hm => (h m hm).1),
    hh (sqrt_row H.second.pos r.b) (sqrt_row K.second.pos s.b) (fun m hm => (h m hm).2.1),
    hh (sqrt_row H.third.pos r.c) (sqrt_row K.third.pos s.c) (fun m hm => (h m hm).2.2)⟩

lemma size_from_lengths (M : Masses) (e : distances P = distances Q) :
    M.spread P = M.spread Q := by
  simp only [distances, Prod.mk.injEq] at e
  simp only [Masses.spread, Masses.relative, real_inner_self_eq_norm_sq,
    norm_sub_rev P.2.2 P.1, norm_sub_rev Q.2.2 Q.1, e.1, e.2.1, e.2.2]

theorem History.tests (h : History D F f g) (H : MaximalFlight M P V D f)
    (n : ℕ) : Observations n f g := by
  have hm := H.flight.isOpen.mem_nhds H.flight.origin
  have hh (u : ℝ × ℝ × ℝ → ℝ) :
      (fun t => u (distances (f t))) =ᶠ[𝓝 (0 : ℝ)] fun t => u (distances (g t)) :=
    eventually_of_mem hm fun t ht => congrArg u (h.2 t ht)
  exact fun i _ => ⟨(hh Prod.fst).iteratedDeriv_eq i,
    (hh fun x => x.2.1).iteratedDeriv_eq i, (hh fun x => x.2.2).iteratedDeriv_eq i⟩

/-- The three scalar entries for a single edge at time zero. -/
def snapshot (x : Row) := (x.s 0, x.h 0, x.v 0)

/-- The independent entries of the Gram matrix of an edge and its velocity. -/
def data (u v : E) := (⟪u, u⟫, ⟪u, v⟫, ⟪v, v⟫)

/-- The three Gram triples at a given state. -/
def rows (P V : Triple3) :=
  (data (a P) (a V), data (b P) (b V), data (c P) (c V))

/-- The alternating product of the first two edges and their velocities. -/
def skew (P V : Triple3) : ℝ := ⟪a P, b V⟫ - ⟪a V, b P⟫

/-- The three edges have identical Gram triples. -/
def Uniform (P V : Triple3) :=
  (rows P V).1 = (rows P V).2.1 ∧ (rows P V).2.1 = (rows P V).2.2

/-- Nine quadratic comparisons and, unless all three rows coincide, one more.
The test does not use the masses, gravity or any evaluation of a solution. -/
def Match (P V Q W : Triple3) :=
  rows P V = rows Q W ∧ (skew P V = skew Q W ∨ Uniform P V)

lemma close_iff : Close 0 x y ↔ snapshot x = snapshot y := by
  simp only [snapshot, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.s.value, h.h.value, h.v.value⟩,
    fun h => ⟨.zero h.1, .zero h.2.1, .zero h.2.2⟩⟩

/-- The three edge rows of a scalar trajectory evaluated at zero. -/
def triple (p : Shape) := (snapshot p.a, snapshot p.b, snapshot p.c)

lemma rows_iff : Rows 0 p q ↔ triple p = triple q := by
  simp only [triple, Prod.mk.injEq, ←close_iff]
  exact ⟨fun h => ⟨h.a, h.b, h.c⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma triple_inputs (H : MaximalFlight M P V D f) : triple (observed f) = rows P V := by
  simp only [triple, observed, snapshot, record, Edge.row, edge, H.position, H.velocity.deriv,
    rows, data, real_inner_self_eq_norm_sq]

lemma skew_inputs (H : MaximalFlight M P V D f) : (observed f).d 0 = skew P V := by
  simp only [observed, record, Edge.skew, edge, H.position, H.velocity.deriv, skew]

lemma uniform_inputs (H : MaximalFlight M P V D f) : EqualRows (observed f) ↔ Uniform P V := by
  rw [Uniform, ←triple_inputs H, EqualRows, close_iff, close_iff]
  rfl

/-- All three squared distances coincide. -/
def Equilateral (P : Triple3) : Prop :=
  ‖P.2.1 - P.1‖ ^ 2 = ‖P.2.2 - P.2.1‖ ^ 2 ∧
    ‖P.2.2 - P.2.1‖ ^ 2 = ‖P.1 - P.2.2‖ ^ 2

/-- The rates of change of the three squared distances coincide at launch. -/
def EqualRates (f : ℝ → Triple3) : Prop :=
  deriv (fun t => ‖(f t).2.1 - (f t).1‖ ^ 2) 0 =
    deriv (fun t => ‖(f t).2.2 - (f t).2.1‖ ^ 2) 0 ∧
  deriv (fun t => ‖(f t).2.2 - (f t).2.1‖ ^ 2) 0 =
    deriv (fun t => ‖(f t).1 - (f t).2.2‖ ^ 2) 0

end Papers.PrescribedRates.Space.Sides

end
end
