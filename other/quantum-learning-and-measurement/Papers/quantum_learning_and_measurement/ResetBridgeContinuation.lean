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

public import Papers.quantum_learning_and_measurement.ResetBridgeArc

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Appending the continuation angles in orthogonal directions
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Plane


/-- `component` is given by `if i then x.2 else x.1`. -/
def component (x : Plane) (i : Bool) : ℝ := if i then x.2 else x.1

lemma component_sq (x : Plane) : ∑ i : Bool, (component x i)^2 = sq x := by
  simp [component,sq,add_comm]

lemma component_dot (x y : Plane) :
    ∑ i : Bool, component x i * component y i = dot x y := by
  simp [component,dot,add_comm]

namespace Curve

lemma derivative (f : Curve) (i : Bool) (t : ℝ) :
    HasDerivAt (fun s => component (f.x s) i) (component (f.v t) i) t := by
  cases i
  · exact f.first t
  · exact f.second t

/-- `lift` has type `Curve` in appending the continuation angles in orthogonal directions. -/
def lift (f : Curve) (w : ℝ) (i : Bool) : Curve where
  x := fun t => rotate (t*w) (component (f.x t) i,0)
  v := fun t => rotate (t*w) (component (f.v t) i,w*component (f.x t) i)
  first := by
    intro t
    have h : HasDerivAt (fun s => s*w) w t := by simpa using (hasDerivAt_id' t).mul_const w
    convert (f.derivative i t).fun_mul h.cos using 1
    · simp [rotate]
    simp [rotate];ring
  second := by
    intro t
    have h : HasDerivAt (fun s => s*w) w t := by simpa using (hasDerivAt_id' t).mul_const w
    convert (f.derivative i t).fun_mul h.sin using 1
    · simp [rotate]
    simp [rotate];ring

lemma lift_weight (f : Curve) (w t : ℝ) :
    ∑ i : Bool, sq ((f.lift w i).x t) = sq (f.x t) := by
  simp only [lift,sq_rotate]
  exact (Finset.sum_congr rfl fun i _ => by
    simp [sq]).trans (component_sq _)

lemma lift_speed (f : Curve) (w t : ℝ) :
    ∑ i : Bool, sq ((f.lift w i).v t) = sq (f.v t) + sq (f.x t) * w^2 := by
  simp only [lift,sq_rotate]
  simp [sq,component,mul_pow]
  ring

lemma lift_dot (f : Curve) (w : ℝ) :
    ∑ i : Bool, dot ((f.lift w i).x 0) ((f.lift w i).x 1) =
      dot (f.x 0) (f.x 1) * Real.cos w := by
  simp [lift,dot,rotate,component]
  ring

end Curve

variable {ι : Type} [Fintype ι] {B : ℝ}

theorem plane_arc (x : ι → Curve)
    (hu : ∀ t, ∑ i, sq ((x i).x t) = 1) (hb : 0 ≤ B)
    (hv : ∀ t, ∑ i, sq ((x i).v t) ≤ B ^ 2) :
    Real.arccos (∑ i, dot ((x i).x 0) ((x i).x 1)) ≤ B := by
  let y := fun i : ι × Bool => fun t => component ((x i.1).x t) i.2
  let v := fun i : ι × Bool => fun t => component ((x i.1).v t) i.2
  have hy (i : ι × Bool) (t : ℝ) : HasDerivAt (y i) (v i t) t :=
    (x i.1).derivative i.2 t
  have hy' (t) : ∑ i, (y i t)^2 = 1 := by
    simp only [y,Fintype.sum_prod_type,component_sq,hu]
  have hv' (t) : ∑ i, (v i t)^2 ≤ B^2 := by
    simp only [v,Fintype.sum_prod_type,component_sq]
    exact hv t
  simpa only [y,Fintype.sum_prod_type,component_dot] using unit_arc hy hy' hb hv'

theorem lifted_arc (x : ι → Curve) (w : ι → ℝ)
    (hu : ∀ t, ∑ i, sq ((x i).x t) = 1) (hb : 0 ≤ B)
    (hv : ∀ t, (∑ i, sq ((x i).v t)) + (∑ i, sq ((x i).x t) * (w i) ^ 2) ≤ B ^ 2) :
    Real.arccos (∑ i, dot ((x i).x 0) ((x i).x 1) * Real.cos (w i)) ≤ B := by
  let y := fun i : ι × Bool => (x i.1).lift (w i.1) i.2
  have hy (t) : ∑ i, sq ((y i).x t) = 1 := by
    simp only [y,Fintype.sum_prod_type,Curve.lift_weight,hu]
  have hv' (t) : ∑ i, sq ((y i).v t) ≤ B^2 := by
    simp only [y,Fintype.sum_prod_type,Curve.lift_speed,Finset.sum_add_distrib]
    exact hv t
  simpa only [y,Fintype.sum_prod_type,Curve.lift_dot] using plane_arc y hy hb hv'

end Plane
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
