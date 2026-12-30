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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockAdjoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Limiting unitary on the full joint Hilbert space
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}

namespace Tower
variable (T : Tower H a)

/-- `reversed` in limiting unitary on the full joint Hilbert space. -/
def reversed (r : ℝ) : Tower H a where
  clip := T.clip
  idem := T.idem
  contract := T.contract
  dense := T.dense
  drive k := reverse (T.drive k) r
  rate := T.rate
  bounded k := reverse_generator (T.bounded k) _
  skew k := reverse_skew (T.skew k) _
  step q k t := by rw [reverse,neg_mul,mul_neg,T.step]
  size q k t := by rw [reverse,neg_mul,norm_neg]; exact T.size _ _ _
  stable q k t h := by rw [reverse,reverse,neg_mul,neg_mul,T.stable _ _ _ h]

theorem strong_backward (ht : 0 ≤ t) (v : H) :
    Tendsto (fun k => star (T.approx k t) v) atTop (𝓝 ((T.reversed t).limit t v)) := by
  refine ((T.reversed t).strong ht v).congr' (Eventually.of_forall fun k => ?_)
  exact congrArg (fun A : Op H => A v) (backwards_adjoint (T.bounded k) (T.skew k) ht).symm

/-- `isometry` in limiting unitary on the full joint Hilbert space. -/
def isometry (ht : 0 ≤ t) : H →ₗᵢ[ℂ] H where
  toFun := T.limit t
  map_add' x y := by
    refine tendsto_nhds_unique (T.strong ht (x+y)) ?_
    simpa only [map_add] using (T.strong ht x).add (T.strong ht y)
  map_smul' c x := by
    refine tendsto_nhds_unique (T.strong ht (c • x)) ?_
    simpa only [map_smul,RingHom.id_apply] using (T.strong ht x).const_smul c
  norm_map' v := by
    refine tendsto_nhds_unique (T.strong ht v).norm ?_
    simp only [T.approx_iso _ ht,tendsto_const_nhds]

/-- `propagator` is given by `if h : 0 ≤ t then (T.isometry h).toContinuousLinearMap else 1`. -/
def propagator (t : ℝ) : Op H :=
  if h : 0 ≤ t then (T.isometry h).toContinuousLinearMap else 1

theorem converges (ht : 0 ≤ t) (v : H) :
    Tendsto (fun k => T.approx k t v) atTop (𝓝 (T.propagator t v)) := by
  rw [propagator,dite_eq_left ht]
  exact T.strong ht v

theorem adjoint (ht : 0 ≤ t) :
    star (T.propagator t) = (T.reversed t).propagator t := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have hh : Tendsto (fun k => star (T.approx k t) u) atTop
      (𝓝 ((T.reversed t).propagator t u)) := by
    rw [propagator,dite_eq_left ht]
    exact T.strong_backward ht u
  refine tendsto_nhds_unique ((T.converges ht v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))) ?_
  simp_rw [← ContinuousLinearMap.adjoint_inner_right]
  exact (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hh

theorem left (ht : 0 ≤ t) : star (T.propagator t) * T.propagator t = 1 := by
  rw [propagator,dite_eq_left ht]
  exact (T.isometry ht).adjoint_comp_self

theorem right (ht : 0 ≤ t) : T.propagator t * star (T.propagator t) = 1 := by
  have hh := (T.reversed t).left ht
  rwa [← T.adjoint ht,star_star] at hh


end Tower
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
