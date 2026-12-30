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

public import Papers.quantum_learning_and_measurement.StopBridgeArcGeometry

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace Arc
variable {u v s α k : ℝ}

theorem tangent (ha : 0 < α) (hu : 0 ≤ u) :
    u * log α - u * log u ≤ α - u := by
  rcases hu.eq_or_lt with h | h
  · subst u
    simpa using ha.le
  have hh := log_le_sub_one_of_pos (div_pos ha h)
  rw [log_div ha.ne' h.ne'] at hh
  have hm := mul_le_mul_of_nonneg_right hh h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at hm
  linarith only [hm]

theorem log_shift (a b u : ℝ) :
    IntegrableOn (fun t => log (t-u)) (Set.Ioc a b) := by
  have hi := (intervalIntegral.intervalIntegrable_log' (a:=a-u) (b:=b-u)).comp_sub_right u
  rw [sub_add_cancel,sub_add_cancel] at hi
  exact hi.1

theorem integral_shift (hab : a < b) (hu : u ∈ Set.Icc a b) :
    (b-a) * (log (b-a) - 2) ≤ ∫ t in Set.Ioc a b, log (t-u) := by
  rw [← intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_comp_sub_right,
    integral_log,show a-u = -(u-a) by ring,log_neg_eq_log]
  have h1 := tangent (sub_pos.mpr hab) (sub_nonneg.mpr hu.1)
  have h2 := tangent (sub_pos.mpr hab) (sub_nonneg.mpr hu.2)
  linarith only [h1,h2]

theorem integrable (hf : inside f) (ha : 0 ≤ a) (hb : b ≤ 2 * π) :
    IntegrableOn (fun t => log ‖f (circle t)‖) (Set.Ioc a b) := by
  have hi : Integrable (fun t => log ‖f (circle t)‖) angles := hf.log_integrable.1
  exact hi.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc ha hb) le_rfl)

theorem nonzero (hf : inside f) (ha : 0 ≤ a) (hb : b ≤ 2 * π) (hn : f 1 ≠ 0) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc a b), f (circle t) ≠ 0 :=
  ae_mono (show volume.restrict (Set.Ioc a b) ≤ angles from
    Measure.restrict_mono (Set.Ioc_subset_Ioc ha hb) le_rfl)
    (Local.boundary_nonzero hf (by simp) hn)

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
