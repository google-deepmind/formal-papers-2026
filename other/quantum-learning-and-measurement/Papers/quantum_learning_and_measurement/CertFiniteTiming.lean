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

public import Papers.quantum_learning_and_measurement.CertFiniteDefect

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The rejection probability averaged over the readout time and signal basis state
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

/-- `timeMean` is given by `((∑ j ∈ Finset.range t, (1-M^(j+1)).trace.re) / (t:ℝ)) / (2 * dim J)`.
-/
def timeMean (M : Mat J) (t : ℕ) :=
  ((∑ j ∈ Finset.range t, (1-M^(j+1)).trace.re) / (t:ℝ)) / (2 * dim J)

theorem time_law (hk : ∑ i, (K i)ᴴ * K i = 1) (hr : ‖r‖ = 1)
    (hv : Vᴴ * V = 1) (t : ℕ) :
    (∑ j ∈ Finset.range t, ∑ i, rejectAt K r V i (j+1)) / ((t:ℝ) * dim J) =
       timeMean (blockMatrix (∑ i,choiOp (K i)) r V) t := by
  simp only [reject_formula hk hr hv,← Finset.sum_div,← Complex.re_sum,timeMean,
    blockMatrix,amplitude_matrix,register,Matrix.trace,Matrix.diag_apply]
  ring

theorem time_lower {M : Mat D} (hc : ‖M‖ ≤ 1) (ht : 0 < t) :
    min 1 (((t:ℝ)*‖1-M‖)^2) / (64 * dim D) ≤ timeMean M t := by
  have hh := power_average hc ht
  refine le_trans ?_ (div_le_div_of_nonneg_right hh
    (by unfold dim; positivity : 0 ≤ 2 * dim D))
  exact le_of_eq (by ring)

theorem time_nonneg (hc : Channel C) (hr : ‖r‖ = 1) (hv : Vᴴ * V = 1) (ht : 0 < t) :
    0 ≤ timeMean (blockMatrix C r V) t := by
  exact le_trans (by unfold dim; positivity) (time_lower (block_contract hc hr hv) ht)

theorem time_success (hr : ‖r‖ = 1) (hv : Vᴴ * V = 1) (t : ℕ) :
    timeMean (blockMatrix (choiOp 1) r V) t = 0 := by
  simp [timeMean,blockMatrix,amplitude_target hr,hv]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
