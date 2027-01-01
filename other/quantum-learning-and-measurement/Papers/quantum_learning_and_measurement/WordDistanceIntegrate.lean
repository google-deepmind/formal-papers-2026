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

public import Papers.quantum_learning_and_measurement.WordDistanceSmooth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Passing to the endpoints without any positive probability floor
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision
variable {A : Type} [Fintype A] {p : A → ℝ → ℝ} {e t r : ℝ}

/-- Fields of `PathBound` for passing to the endpoints without any positive probability floor:
`pos`, `regular`, `total`, `zero`, `upper`. -/
structure PathBound (p : A → ℝ → ℝ) (r : ℝ) : Prop where
  /-- `PathBound.pos` has type `0 ≤ r`. -/
  pos : 0 ≤ r
  /-- `PathBound.regular` has type `∀ i, Differentiable ℝ (p i)`. -/
  regular : ∀ i, Differentiable ℝ (p i)
  /-- `PathBound.total` has type `∀ t ∈ Icc (0:ℝ) 1, Law (fun i => p i t)`. -/
  total : ∀ t ∈ Icc (0:ℝ) 1, Law (fun i => p i t)
  /-- `PathBound.zero` has type `∀ t ∈ Ioo (0:ℝ) 1, ∀ i, p i t = 0 → deriv (p i) t = 0`. -/
  zero : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, p i t = 0 → deriv (p i) t = 0
  /-- `PathBound.upper` has type `∀ t ∈ Ioo (0:ℝ) 1, scale t * info p t ≤ 600*r`. -/
  upper : ∀ t ∈ Ioo (0:ℝ) 1, scale t * info p t ≤ 600*r

theorem PathBound.length (h : PathBound p r) (w : A → ℝ) (he : 0 < e) :
    projection p w e 1 - projection p w e 0 ≤
      8/7 * Real.sqrt ((∑ i, w i ^ 2)*(150*r)) := by
  have hr := h.pos
  have hc : ∀ i, Continuous (p i) := fun i => (h.regular i).continuous
  apply Speed.total (d := velocity p w e) _ (Real.sqrt_nonneg _)
  constructor
  · exact (show Continuous (projection p w e) by unfold projection; fun_prop).continuousOn
  intro t ht
  have hp := (h.total t ⟨ht.1.le,ht.2.le⟩).1
  refine ⟨projection_deriv hp h.regular he w, ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (velocity_le hp (h.zero t ht) he w) (scale_pos ht).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.upper t ht]) (by positivity)

theorem PathBound.chord (h : PathBound p r) (w : A → ℝ) :
    ∑ i, w i * (Real.sqrt (p i 1) - Real.sqrt (p i 0)) ≤
      8/7 * Real.sqrt ((∑ i, w i ^ 2)*(150*r)) := by
  let f := fun e => projection p w e 1 - projection p w e 0
  have hc : Continuous f := by unfold f projection; fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hh := le_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin
    (fun e he => h.length w (show 0 < e from he)))
  simpa only [f,projection,add_zero,mul_sub,Finset.sum_sub_distrib] using hh

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
