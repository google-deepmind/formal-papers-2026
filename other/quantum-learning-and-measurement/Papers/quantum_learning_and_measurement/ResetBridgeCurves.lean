/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.ResetBridgeMean

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A differentiable path for each branch of the averaged experiment
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Plane


/-- Fields of `Curve` for A differentiable path for each branch of the averaged experiment: `x`,
`v`, `first`, `second`. -/
structure Curve where
  /-- `Curve.x` has type `ℝ → Plane`. -/
  x : ℝ → Plane
  /-- `Curve.v` has type `ℝ → Plane`. -/
  v : ℝ → Plane
  /-- `Curve.first` has type `∀ t, HasDerivAt (fun s => (x s).1) (v t).1 t`. -/
  first : ∀ t, HasDerivAt (fun s => (x s).1) (v t).1 t
  /-- `Curve.second` has type `∀ t, HasDerivAt (fun s => (x s).2) (v t).2 t`. -/
  second : ∀ t, HasDerivAt (fun s => (x s).2) (v t).2 t

namespace Curve

/-- `Reaches` is given by `f.x 0 = mirror G.base ∧ f.x 1 = G.base`. -/
def Reaches (f : Curve) (G : Gram) : Prop :=
  f.x 0 = mirror G.base ∧ f.x 1 = G.base

/-- `unit` in A differentiable path for each branch of the averaged experiment. -/
def unit : Curve where
  x := fun _ => (1,0)
  v := fun _ => (0,0)
  first := fun t => hasDerivAt_const t _
  second := fun t => hasDerivAt_const t _

theorem unit_reaches : unit.Reaches Gram.fresh := by
  simp [Reaches,unit,Gram.base_fresh,mirror]

/-- `turn` in A differentiable path for each branch of the averaged experiment. -/
def turn (f : Curve) (w : ℝ) : Curve where
  x := fun t => rotate ((t-1/2)*w) (f.x t)
  v := fun t => rotate ((t-1/2)*w)
    ((f.v t).1-w*(f.x t).2,(f.v t).2+w*(f.x t).1)
  first := by
    intro t
    have h : HasDerivAt (fun u : ℝ => (u-1/2)*w) w t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).sub_const (1/2)).mul_const w)
    convert ((f.first t).mul h.cos).sub ((f.second t).mul h.sin) using 1
    · rfl
    simp only [rotate];ring
  second := by
    intro t
    have h : HasDerivAt (fun u : ℝ => (u-1/2)*w) w t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).sub_const (1/2)).mul_const w)
    convert ((f.first t).mul h.sin).add ((f.second t).mul h.cos) using 1
    · rfl
    simp only [rotate];ring

lemma Reaches.turn {G : Gram} {f : Curve} (h : f.Reaches G) (γ : Angle) :
    (f.turn ((G.step γ).beta-G.beta)).Reaches (G.step γ) := by
  constructor
  · simp only [Curve.turn]
    rw [show ∀ w : ℝ, (0-1/2)*w = -(w/2) from fun w => by ring,
      h.1,rotate_mirror,G.base_rotate]
  · simp only [Curve.turn]
    rw [show ∀ w : ℝ, (1-1/2)*w = w/2 from fun w => by ring,h.2,G.base_rotate]

lemma turn_weight (f : Curve) (w t : ℝ) : sq ((f.turn w).x t) = sq (f.x t) :=
  sq_rotate _ _

lemma turn_speed (f : Curve) {w γ E S : ℝ} (t : ℝ) (hw : 0 ≤ w) (hb : w ≤ γ)
    (he : 0 ≤ E) (hs : 0 ≤ S) (hu : E + sq (f.v t) ≤ S ^ 2) :
    E + sq ((f.turn w).v t) ≤ (S + γ * Real.sqrt (sq (f.x t)))^2 := by
  let x := f.x t
  let v := f.v t
  have ht : v.2*x.1-v.1*x.2 ≤ S*Real.sqrt (sq x) := by
    have hl : (v.2*x.1-v.1*x.2)^2 ≤ sq v * sq x := by
      unfold sq
      nlinarith [sq_nonneg (v.1*x.1+v.2*x.2)]
    have hv : sq v ≤ S^2 := (le_add_of_nonneg_left he).trans hu
    have hr := hl.trans (mul_le_mul_of_nonneg_right hv (sq_nonnegative _))
    have hs' : 0 ≤ S*Real.sqrt (sq x) := mul_nonneg hs (Real.sqrt_nonneg _)
    have hh : (S*Real.sqrt (sq x))^2 = S^2*sq x := by
      rw [mul_pow,Real.sq_sqrt (sq_nonnegative _)]
    nlinarith only [hr,hs',hh]
  refine le_trans ?_ (pow_le_pow_left₀
    (add_nonneg hs (mul_nonneg hw (Real.sqrt_nonneg (sq (f.x t)))))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))) 2)
  change E + sq (rotate _ (v.1-w*x.2,v.2+w*x.1)) ≤ (S + w * Real.sqrt (sq x))^2
  rw [sq_rotate]
  have h' : E + sq v ≤ S^2 := hu
  have hr := Real.sq_sqrt (sq_nonnegative x)
  have hk := mul_le_mul_of_nonneg_left ht hw
  simp only [sq] at *
  linear_combination h' + 2 * hk - w^2 * hr

/-- `damp` in A differentiable path for each branch of the averaged experiment. -/
def damp (f : Curve) (r : Plane) : Curve where
  x := fun t => (r.1*(f.x t).1,r.2*(f.x t).2)
  v := fun t => (r.1*(f.v t).1,r.2*(f.v t).2)
  first := fun t => (f.first t).const_mul r.1
  second := fun t => (f.second t).const_mul r.2

lemma Reaches.damp {G P : Gram} {f : Curve} (h : f.Reaches G) {r : Plane}
    (hx : r.1 * G.base.1 = P.base.1) (hy : r.2 * G.base.2 = P.base.2) :
    (f.damp r).Reaches P := by
  simp [Reaches,Curve.damp,h.1,h.2,mirror,hx,hy]

end Curve

end Plane
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
