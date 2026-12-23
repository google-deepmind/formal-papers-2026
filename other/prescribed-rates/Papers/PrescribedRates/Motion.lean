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

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection

/-! # Newtonian motions and their maximal intervals -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.PrescribedRates

/-- Three positive labelled masses and a positive gravitational constant. -/
structure Masses where
  /-- Mass at A. -/
  m₁ : ℝ
  /-- Mass at B. -/
  m₂ : ℝ
  /-- Mass at C. -/
  m₃ : ℝ
  /-- Gravitational constant. -/
  G : ℝ
  h₁ : 0 < m₁
  h₂ : 0 < m₂
  h₃ : 0 < m₃
  grav : 0 < G

/-- An ordered triple of positions or velocities. -/
abbrev Bodies.{u_2} (E : Type u_2) := E × E × E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Displacement from the first to the second body. -/
def leftGap (Q : Bodies E) := Q.2.1 - Q.1

/-- Displacement from the second to the third body. -/
def rightGap (Q : Bodies E) := Q.2.2 - Q.2.1

omit [InnerProductSpace ℝ E] in
lemma gap_sum (Q : Bodies E) : leftGap Q + rightGap Q = Q.2.2 - Q.1 := by
  unfold leftGap rightGap
  abel

namespace Gaps

/-- All three pairwise distances are strictly positive. -/
def regular (u w : E) : Prop := 0 < ‖u‖ ∧ 0 < ‖w‖ ∧ 0 < ‖u + w‖

end Gaps

/-- Inverse-square attraction along a nonzero displacement, before mass and gravity factors. -/
def pull (u : E) := (‖u‖ ^ 3)⁻¹ • u

namespace Masses

variable (M : Masses)

/-- Sum of the three masses. -/
def total := M.m₁ + M.m₂ + M.m₃

lemma total_pos : 0 < M.total := add_pos (add_pos M.h₁ M.h₂) M.h₃

/-- Mass-weighted mean of the three positions. -/
def center (Q : Bodies E) :=
  M.total⁻¹ • (M.m₁ • Q.1 + M.m₂ • Q.2.1 + M.m₃ • Q.2.2)

/-- Newtonian acceleration of each labeled body. The formula applies at
ordinary times, when all three distances are positive. -/
def accel (Q : Bodies E) : Bodies E :=
  (M.G • (M.m₂ • pull (Q.2.1 - Q.1) + M.m₃ • pull (Q.2.2 - Q.1)),
   M.G • (M.m₃ • pull (Q.2.2 - Q.2.1) - M.m₁ • pull (Q.2.1 - Q.1)),
   M.G • (-(M.m₁ • pull (Q.2.2 - Q.1)) - M.m₂ • pull (Q.2.2 - Q.2.1)))

/-- Centered mass inner product expressed in pair differences. -/
def relative (Q V : Bodies E) :=
  M.m₁ * M.m₂ / M.total * ⟪Q.2.1 - Q.1, V.2.1 - V.1⟫ +
  M.m₂ * M.m₃ / M.total * ⟪Q.2.2 - Q.2.1, V.2.2 - V.2.1⟫ +
  M.m₁ * M.m₃ / M.total * ⟪Q.2.2 - Q.1, V.2.2 - V.1⟫

/-- Moment of inertia relative to the centre of mass. -/
def spread (Q : Bodies E) := M.relative Q Q

/-- The positive magnitude of the gravitational potential at an ordinary placement. -/
def binding (Q : Bodies E) :=
  M.G * M.m₁ * M.m₂ / ‖Q.2.1 - Q.1‖ + M.G * M.m₂ * M.m₃ / ‖Q.2.2 - Q.2.1‖ +
    M.G * M.m₁ * M.m₃ / ‖Q.2.2 - Q.1‖

/-- Kinetic energy in the centre-of-mass frame minus the binding term. -/
def energyOf (Q V : Bodies E) := M.spread V / 2 - M.binding Q

end Masses

/-- The three scalar products with a test vector. -/
def components (Q : Bodies E) (u : E) : Bodies ℝ :=
  (⟪Q.1, u⟫, ⟪Q.2.1, u⟫, ⟪Q.2.2, u⟫)

/-- Internal angular momentum as an alternating form on two test vectors. -/
def Masses.angular (M : Masses) (Q V : Bodies E) (u z : E) :=
  M.relative (components Q u) (components V z) -
  M.relative (components V u) (components Q z)

namespace Sundman

variable {t : ℝ} {q : ℝ → Bodies E}

/-- No pair of bodies is in contact. -/
def ordinary (Q : Bodies E) := Gaps.regular (leftGap Q) (rightGap Q)

omit [InnerProductSpace ℝ E] in
lemma ordinary_near (hq : ContinuousAt q t) (ht : ordinary (q t)) :
    ∀ᶠ s in 𝓝 t, ordinary (q s) := by
  have a := hq.snd.fst.sub hq.fst
  have b := hq.snd.snd.sub hq.snd.fst
  filter_upwards [a.norm.eventually (lt_mem_nhds ht.1), b.norm.eventually (lt_mem_nhds ht.2.1),
    (a.add b).norm.eventually (lt_mem_nhds ht.2.2)] with s ha hb hc
  exact ⟨ha, hb, hc⟩

end Sundman

namespace Release

variable {Q : Bodies E}

lemma pull_smooth {g : Bodies E → E} (hg : ContDiffAt ℝ 1 g Q) (hn : 0 < ‖g Q‖) :
    ContDiffAt ℝ 1 (fun q => pull (g q)) Q := by
  have h := ((hg.norm ℝ (norm_pos_iff.mp hn)).pow 3).inv (pow_ne_zero 3 hn.ne')
  exact h.smul hg

theorem accel_regular (M : Masses) (h : Sundman.ordinary Q) :
    ContDiffAt ℝ 1 M.accel Q := by
  unfold Sundman.ordinary Gaps.regular at h
  rw [gap_sum] at h
  have a := pull_smooth (g := fun q : Bodies E => q.2.1 - q.1) (Q := Q) (by fun_prop) h.1
  have b := pull_smooth (g := fun q : Bodies E => q.2.2 - q.2.1) (Q := Q) (by fun_prop) h.2.1
  have c := pull_smooth (g := fun q : Bodies E => q.2.2 - q.1) (Q := Q) (by fun_prop) h.2.2
  unfold Masses.accel
  fun_prop

end Release

end Papers.PrescribedRates

namespace Papers.PrescribedRates.Space

/-- Three-dimensional Euclidean space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

lemma dot3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

lemma norm3 (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dot3]
  ring

/-- The three labelled points or their velocities in space. -/
abbrev Triple3 := Bodies E

/-- A triple with identical entries. -/
def diag (x : E) : Triple3 := (x, x, x)

/-- A translation of all three points by the same vector. -/
def shiftBy (x : E) (q : Triple3) := q + diag x

lemma mass_center (M : Masses) (q : Bodies E) :
    M.total • M.center q = M.m₁ • q.1 + M.m₂ • q.2.1 + M.m₃ • q.2.2 := by
  rw [Masses.center, smul_inv_smul₀ M.total_pos.ne']

lemma center_sub_diag (M : Masses) (q : Bodies E) (x : E) :
    M.center (q - (x, x, x)) = M.center q - x := by
  apply (smul_right_injective E M.total_pos.ne')
  dsimp only
  rw [mass_center, smul_sub, mass_center]
  simp only [Prod.fst_sub, Prod.snd_sub, Masses.total]
  module

lemma shift_center (M : Masses) (x : E) (q : Triple3) :
    M.center (shiftBy x q) = M.center q + x := by
  have h := center_sub_diag M (shiftBy x q) x
  rw [show shiftBy x q - (x, x, x) = q by exact add_sub_cancel_right q (diag x)] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

lemma shift_ordinary (x : E) (q : Triple3) :
    Sundman.ordinary (shiftBy x q) ↔ Sundman.ordinary q := by
  simp only [Sundman.ordinary, leftGap, rightGap, shiftBy, diag, Prod.fst_add, Prod.snd_add,
    add_sub_add_right_eq_sub]

lemma shift_accel (M : Masses) (x : E) (q : Triple3) :
    M.accel (shiftBy x q) = M.accel q := by
  simp only [Masses.accel, shiftBy, diag, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

lemma shift_spread (M : Masses) (x : E) (q : Triple3) :
    M.spread (shiftBy x q) = M.spread q := by
  simp only [Masses.spread, Masses.relative, shiftBy, diag, Prod.fst_add, Prod.snd_add,
    add_sub_add_right_eq_sub]

lemma shift_energy (M : Masses) (x y : E) (q v : Triple3) :
    M.energyOf (shiftBy x q) (shiftBy y v) = M.energyOf q v := by
  simp only [Masses.energyOf, Masses.binding, shiftBy, diag, Prod.fst_add, Prod.snd_add,
    add_sub_add_right_eq_sub, Masses.spread, Masses.relative]

lemma line_deriv (a b : E) (t : ℝ) :
    HasDerivAt (fun u => diag (a + u • b)) (diag b) t := by
  have h := ((hasDerivAt_id' t).smul_const b).const_add a
  rw [one_smul] at h
  exact h.prodMk (h.prodMk h)

/-! ## Physical time, including binary collisions -/

/-- Directed unit vector of a nonzero edge. -/
def unitEdge (x : E) := ‖x‖⁻¹ • x

/-- No impulse on the remaining body. The directed separation has one unit
limit from both sides. Normalizing the zero vector returns the zero vector. -/
def Crossing (edge third : ℝ → E) (t : ℝ) : Prop :=
  DifferentiableAt ℝ third t ∧
    ∃ d, ‖d‖ = 1 ∧ Tendsto (fun s => unitEdge (edge s)) (𝓝[≠] t) (𝓝 d)

/-- Local laws for a position curve, with internal energy e. At a binary
collision require differentiability of the center and the outside body,
and a common limiting direction. No lift, time change, speed at contact,
or assumption of an isolated collision occurs here. -/
structure Physical (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) : Prop where
  apart : 0 < M.spread (f t)
  cont : ContinuousAt f t
  center : DifferentiableAt ℝ (fun s => M.center (f s)) t
  regular : Sundman.ordinary (f t) →
    M.energyOf (f t) (deriv f t) = e ∧
    DifferentiableAt ℝ f t ∧ HasDerivAt (deriv f) (M.accel (f t)) t
  first : (f t).1 = (f t).2.1 →
    Crossing (fun s => (f s).2.1 - (f s).1) (fun s => (f s).2.2) t
  second : (f t).2.1 = (f t).2.2 →
    Crossing (fun s => (f s).2.2 - (f s).2.1) (fun s => (f s).1) t
  last : (f t).2.2 = (f t).1 →
    Crossing (fun s => (f s).1 - (f s).2.2) (fun s => (f s).2.1) t

/-- Local laws on an open interval containing the observation time. -/
structure Flight (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  isOpen : IsOpen D
  interval : IsPreconnected D
  origin : 0 ∈ D
  laws : ∀ t ∈ D, Physical M e f t

lemma ordinary_edges (q : Triple3) : Sundman.ordinary q ↔
    q.2.1 - q.1 ≠ 0 ∧ q.2.2 - q.2.1 ≠ 0 ∧ q.1 - q.2.2 ≠ 0 := by
  have he : leftGap q + rightGap q = -(q.1 - q.2.2) := by unfold leftGap rightGap; abel
  rw [Sundman.ordinary, Gaps.regular, he, norm_neg]
  simp only [norm_pos_iff, leftGap, rightGap]

/-- At either finite end all bodies converge to the extrapolated centre of mass. -/
def Arrival (f : ℝ → Triple3) (D : Set ℝ) (x y : E) : Prop :=
  (BddAbove D → Tendsto f (𝓝[<] (sSup D)) (𝓝 (diag (x + sSup D • y)))) ∧
  (BddBelow D → Tendsto f (𝓝[>] (sInf D)) (𝓝 (diag (x + sInf D • y))))

/-- Each compact subinterval contains only finitely many contacts. -/
def LocallyFinite (f : ℝ → Triple3) (D : Set ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, {t ∈ Icc a b | ¬ Sundman.ordinary (f t)}.Finite

/-- A solution in physical time for all three bodies, including the
positions at binary collisions. The values of f outside D do not matter. -/
structure MaximalFlight (M : Masses) (Q V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  flight : Flight M (M.energyOf Q V) D f
  position : f 0 = Q
  velocity : HasDerivAt f V 0
  finite : LocallyFinite f D
  ends : Arrival f D (M.center Q) (M.center V)
  all : ∀ x y : E, M.angular Q V x y ≠ 0 → D = univ
  longest : ∀ e D' g, Flight M e D' g → g 0 = Q → HasDerivAt g V 0 →
    D' ⊆ D ∧ EqOn f g D'

namespace Flight

variable {M : Masses} {t e : ℝ} {D : Set ℝ} {f : ℝ → Triple3} (A : Flight M e D f)
include A

lemma near (ht : t ∈ D) : ∀ᶠ s in 𝓝 t, Physical M e f s :=
  eventually_of_mem (A.isOpen.mem_nhds ht) A.laws

end Flight

end Papers.PrescribedRates.Space

end
end

/-! # Determining the lifetime by continuity at a total collision -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.PrescribedRates.Space.Newton

open Papers.PrescribedRates.Release
variable {M : Masses} {t : ℝ} {Q V : Triple3} {F : ℝ → Triple3} {D : Set ℝ}

lemma end_limit (H : MaximalFlight M Q V D F) (ht : t ∈ _root_.closure D) (ho : t ∉ D) :
    Tendsto F (𝓝[D] t) (𝓝 (diag (M.center Q + t • M.center V))) := by
  have hi := H.flight.interval.ordConnected
  have hz := H.flight.origin
  have hn : D.Nonempty := ⟨0, hz⟩
  rcases le_total (0 : ℝ) t with hp|hp
  · have hl : D ⊆ Iio t := fun a ha =>
      show a < t from lt_of_not_ge fun h => ho (hi.out hz ha ⟨hp, h⟩)
    have hb : BddAbove D := ⟨t, fun a ha => (hl ha).le⟩
    have he : sSup D = t := le_antisymm (csSup_le hn (fun a ha => (hl ha).le))
      ((closure_minimal (show D ⊆ Iic (sSup D) from fun _ => le_csSup hb) isClosed_Iic) ht)
    have h := H.ends.1 hb
    rw [he] at h
    exact h.mono_left (nhdsWithin_mono t hl)
  have hl : D ⊆ Ioi t := fun a ha =>
    show t < a from lt_of_not_ge fun h => ho (hi.out ha hz ⟨h, hp⟩)
  have hb : BddBelow D := ⟨t, fun a ha => (hl ha).le⟩
  have he : sInf D = t := le_antisymm
    ((closure_minimal (show D ⊆ Ici (sInf D) from fun _ => csInf_le hb) isClosed_Ici) ht)
    (le_csInf hn (fun a ha => (hl ha).le))
  have h := H.ends.2 hb
  rw [he] at h
  exact h.mono_left (nhdsWithin_mono t hl)

end Papers.PrescribedRates.Space.Newton

namespace Papers.PrescribedRates.Space.Tidal.LongRange

open Papers.PrescribedRates.Release

/-- Moment of inertia along the motion, used to compare finite endpoints. -/
def inertiaAt (M : Masses) (f : ℝ → Triple3) (t : ℝ) := M.spread (f t)

end Papers.PrescribedRates.Space.Tidal.LongRange

namespace Papers.PrescribedRates.Space.Signal

open Papers.PrescribedRates.Release
open Tidal.LongRange (inertiaAt)
variable {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {x t : ℝ}

lemma spread_cont (M : Masses) : Continuous (M.spread (E := E)) := by
  unfold Masses.spread Masses.relative
  fun_prop

lemma inside_limit (H : MaximalFlight M X V D f) (ht : t ∈ D) :
    ContinuousAt (inertiaAt M f) t :=
  (spread_cont M).continuousAt.comp (H.flight.laws t ht).cont

lemma boundary_limit (H : MaximalFlight M X V D f)
    (ht : t ∈ _root_.closure D) (ho : t ∉ D) :
    Tendsto (inertiaAt M f) (𝓝[D] t) (𝓝 0) := by
  let u := M.center X + t • M.center V
  have he : M.spread (diag u) = 0 := by simp [Masses.spread, Masses.relative, diag]
  rw [←he]
  exact (spread_cont M).continuousAt.tendsto.comp (Newton.end_limit H ht ho)

theorem inclusion (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (he : EqOn (inertiaAt M f) (inertiaAt N g) (D ∩ F)) : D ⊆ F := by
  refine H.flight.interval.subset_of_closure_inter_subset K.flight.isOpen
    ⟨0, H.flight.origin, K.flight.origin⟩ ?_
  rintro t ⟨ht, hd⟩
  by_contra h
  have : NeBot (𝓝[F] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hh : inertiaAt N g =ᶠ[𝓝[F] t] inertiaAt M f := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (H.flight.isOpen.mem_nhds hd)] with u hf hu
    exact (he ⟨hu, hf⟩).symm
  have heq := tendsto_nhds_unique
    ((boundary_limit K ht h).congr' hh) (inside_limit H hd).continuousWithinAt
  exact (H.flight.laws t hd).apart.ne heq

theorem same_interval (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (he : EqOn (inertiaAt M f) (inertiaAt N g) (D ∩ F)) : D = F :=
  Subset.antisymm (inclusion H K he)
    (inclusion K H (by rw [inter_comm];exact he.symm))

end Papers.PrescribedRates.Space.Signal

end
end

/-! # Projecting the velocity on the three bodies -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.PrescribedRates.Space.Signal

open Papers.PrescribedRates.Release
variable {M : Masses} {f : ℝ → Triple3} {t e : ℝ}

lemma by_body {w : Triple3} (h : HasDerivAt f w t) :
    HasDerivAt (fun u => (f u).1) w.1 t ∧
    HasDerivAt (fun u => (f u).2.1) w.2.1 t ∧
    HasDerivAt (fun u => (f u).2.2) w.2.2 t := by
  have hh := (ContinuousLinearMap.snd ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hh,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hh⟩

lemma regular_near (h : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    ∀ᶠ u in 𝓝 t, Sundman.ordinary (f u) :=
  Sundman.ordinary_near h.cont ho

end Papers.PrescribedRates.Space.Signal

end
end
