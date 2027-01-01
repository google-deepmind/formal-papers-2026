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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorLog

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
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

/-- `logMoment` is given by `∑ y, jointDensity s q h (likelihood q p y) x * ∑ i, (t y i - x i) *
part (fun u => Real.log (jointDensity s q h (likelihood q p y) u)) x i`. -/
def logMoment (s : Split D d) (q : Coordinates d κ) (h : ℝ)
    (p : Mat d → Ω → ℝ) (t : Ω → κ → ℝ) (x : κ → ℝ) :=
  ∑ y, jointDensity s q h (likelihood q p y) x *
    ∑ i, (t y i - x i) * part (fun u => Real.log (jointDensity s q h (likelihood q p y) u)) x i

variable [Nonempty D]
theorem logMoment_ae (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1 / 2) (hp : Regular q p L)
    (t : Ω → κ → ℝ) :
    logMoment s q h p t =ᵐ[volume.restrict (box κ h)]
      (fun x => scoreMoment s q h p t x / Z s q h) := by
  filter_upwards [ae_restrict_of_ae (ae_cut s q h)] with x hx
  unfold logMoment scoreMoment
  simp only [Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm,score_identity hs hh hr hp hx i y,moment,mul_div_assoc]

theorem logMoment_exact (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1 / 2) (hp : Regular q p L)
    (t : Ω → κ → ℝ) :
    IntegrableOn (logMoment s q h p t) (box κ h) ∧
    (∫ x in box κ h, logMoment s q h p t x) = Fintype.card κ := by
  have hm := logMoment_ae hs hh hr hp t
  refine ⟨((score_integrable hs hh hp t).div_const _).congr hm.symm,?_⟩
  rw [integral_congr_ae hm,integral_div,joint_identity hs hh hr hp,
    mul_div_cancel_right₀ _ (Z_pos hs q hh).ne']

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
