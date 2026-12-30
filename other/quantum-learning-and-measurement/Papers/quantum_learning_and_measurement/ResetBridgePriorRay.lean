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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorSigned

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}

open QuantumLearning.Block.Learn Real

theorem perturb_single (s : Split D d) (q : Coordinates d κ) (i : κ) :
    perturb s q (Pi.single i 1) = s.dir (q.H i) := by
  change (s.signed.restrictScalars ℝ) ((1 / √2) • assemble q (Pi.single i 1)) = _
  rw [assemble_single, map_smul]
  rfl

/-- `coeff` is given by `mass (ray v) (s.dir (q.H i))`. -/
def coeff (s : Split D d) (q : Coordinates d κ) (v : Vec D) (i : κ) :=
  mass (ray v) (s.dir (q.H i))

theorem ray_linear (s : Split D d) (q : Coordinates d κ) (v : Vec D) (x : κ → ℝ) :
    mass (ray v) (perturb s q x) = ∑ i, coeff s q v i * x i := by
  have he : x = ∑ i, x i • Pi.single i 1 := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he]
  rw [map_sum]
  simp only [map_smul,perturb_single,coeff,mass,Finset.mul_sum,mul_smul_comm,
    trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ray_bessel (hs : s.DoublesTrace) (q : Coordinates d κ)
    {v : Vec D} (hv : ‖v‖ = 1) : ∑ i, coeff s q v i ^ 2 ≤ 1 := by
  have ht := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
    (ray_norm (perturb s q (coeff s q v)) hv)
  rw [ray_linear, sq_abs] at ht
  simp only [← sq] at ht
  have hm := ht.trans (perturb_bound hs q (coeff s q v))
  nlinarith only [hm]

/-- `radius` is given by `2 * threshold n h`. -/
def radius (n : ℕ) (h : ℝ) := 2 * threshold n h
/-- `outside` is given by `{x : κ → ℝ | radius (Fintype.card D) h < ‖perturb s q x‖}`. -/
def outside (s : Split D d) (q : Coordinates d κ) (h : ℝ) :=
  {x : κ → ℝ | radius (Fintype.card D) h < ‖perturb s q x‖}

theorem outside_measurable (s : Split D d) (q : Coordinates d κ) (h : ℝ) :
    MeasurableSet (outside s q h) :=
  (isOpen_lt continuous_const (perturb s q).continuous.norm).measurableSet

theorem concentration [Nonempty D] (hh : 0 < h) (hs : s.DoublesTrace)
    (q : Coordinates d κ) :
    (∫ x in box κ h, (outside s q h).indicator (fun y => root h y ^ 2) x) ≤ 1/100 := by
  obtain ⟨S,hS,hu,hN⟩ := unit_net D
  apply net_tail hh (Fintype.card_pos (α := D)) S hS (coeff s q)
    (fun v hv => ray_bessel hs q (hu v hv)) (outside_measurable _ _ _)
  intro x hx
  by_contra! hn
  change radius (Fintype.card D) h < ‖perturb s q x‖ at hx
  apply not_le.mpr hx
  apply norm_from_net hu hN (perturb_self s q x) (by unfold threshold; positivity)
  intro v hv
  rw [ray_linear]
  exact (hn v hv).le

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
