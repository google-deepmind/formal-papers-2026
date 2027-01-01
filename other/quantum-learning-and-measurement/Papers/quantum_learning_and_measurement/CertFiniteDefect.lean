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

public import Papers.quantum_learning_and_measurement.CertFiniteAmplitude

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Norm of the compressed amplitude defect for an arbitrary channel
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)
variable {V : Matrix D J ℂ} {K : κ → Mat D} {r : Ket D}

variable {ρ : Mat (Lab J)} {o : Aux D → Lab J}

variable {C : Mat (D × D)} {ε : ℝ} {t : ℕ}

/-- `blockMatrix` is given by `Vᴴ * deviceMatrix C r * V`. -/
def blockMatrix (C : Mat (D × D)) (r : Ket D) (V : Matrix D J ℂ) :=
  Vᴴ * deviceMatrix C r * V

theorem device_bound (hc : Channel C) (hr : ‖r‖ = 1) :
    ‖deviceMatrix C r‖ ≤ 1 ∧
    echoHalfDiamond C (choiOp 1) ≤ 2 * ‖1-deviceMatrix C r‖ := by
  obtain ⟨K,hk,rfl⟩ := unitAmp_choi_decomposition hc
  rw [amplitude_matrix]
  exact ⟨cert_contraction K hk (ideal_unitary D) hr,cert_unitary K hk (ideal_unitary D) hr⟩

theorem block_contract (hc : Channel C) (hr : ‖r‖ = 1) (hv : Vᴴ * V = 1) :
    ‖blockMatrix C r V‖ ≤ 1 := by
  have hl := channel_iso_norm hv
  have ht := (device_bound hc hr).1
  rw [blockMatrix]
  apply (Matrix.l2_opNorm_mul _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) hl).trans
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans hl

theorem block_defect (hc : Channel C) (hr : ‖r‖ = 1) (hv : Vᴴ * V = 1)
    (hp : ε ≤ echoHalfDiamond C (choiOp 1))
    (he : dim J / (9 * dim D) * ‖1 - deviceMatrix C r‖ ≤ ‖Vᴴ * (1 - deviceMatrix C r) * V‖) :
    dim J * ε / (18*dim D) ≤ ‖1-blockMatrix C r V‖ := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hv] at he
  refine le_trans ?_ he
  have hh := hp.trans (device_bound hc hr).2
  convert mul_le_mul_of_nonneg_left hh (show 0 ≤ dim J / (18*dim D) by unfold dim; positivity)
    using 1 <;> ring

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
