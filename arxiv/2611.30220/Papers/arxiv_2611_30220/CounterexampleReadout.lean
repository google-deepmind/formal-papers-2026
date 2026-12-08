/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.BinaryReadout
public import Papers.arxiv_2611_30220.QuantumSSACounterexample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Optimal discrimination and dephasing after Proposition 23

The example in Section 5 of arXiv:2611.30220v1 uses the same joint state as Proposition 23.
The original qubit signal, its isometric encoding, and the dephased output have the same
optimal guessing probability. Adapted from the author's Lean companion.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.QuantumCounterexample

open Matrix DeterminantComparison Representations
open scoped BigOperators

local notation "conjTwo" => (map_ofNat (starRingEnd ℂ) 2)

/-- Outer product of the signal amplitudes, including the prior `1/2` and normalization `1/5`. -/
@[expose] def weightedOuter {D : Type*} (v : D → ℂ) : Matrix D D ℂ :=
  fun i j ↦ (1 / 10 : ℂ) * v i * star (v j)

/-- The qubit signals with priors included. The amplitudes before normalization are
`(2,1)` and `(1,2)`. -/
@[expose] def inputWeight (a : Bit) : Matrix Bit Bit ℂ :=
  weightedOuter (fun b ↦ signals (b, b) a)

/-- The corresponding signal on the two qubits after copying the basis index. -/
@[expose] def encodedWeight (a : Bit) : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  weightedOuter (fun u ↦ signals u a)

/-- The output signal with prior included, obtained by discarding the second qubit. -/
@[expose] def outputWeight (a : Bit) : Matrix Bit Bit ℂ := partialTraceRight (encodedWeight a)

/-- The two-qubit matrix is the isometric embedding that sends `|b⟩` to `|bb⟩`. -/
theorem encoded_weight_entries (a b c j k : Bit) :
    encodedWeight a (b, c) (j, k) = if c = b ∧ k = j then inputWeight a b j else 0 := by
  by_cases h : c = b <;> by_cases g : k = j <;>
    simp_all [encodedWeight, inputWeight, weightedOuter, signals, eq_comm]

/-- These are the actual label blocks of the joint state used for Proposition 23. -/
theorem state_weight_blocks (a d : Bit) (u v : Bit × Bit) :
    state ((a, u.1), u.2) ((d, v.1), v.2) = if a = d then encodedWeight a u v else 0 :=
  state_entries a d u v

/-- The partial trace is computational-basis dephasing of the input.
The output states assign mass `4/5` to the correct label and `1/5` to the other one. -/
theorem output_weight_dephasing (a : Bit) :
    outputWeight a = diagonal (fun b ↦ inputWeight a b b) ∧
    outputWeight a = (1 / 2 : ℂ) • diagonal (fun b ↦ if b = a then (4 / 5 : ℂ) else 1 / 5) := by
  have he : outputWeight a = diagonal (fun b ↦ inputWeight a b b) := by
    ext b j
    change (∑ c : Bit, encodedWeight a (b, c) (j, c)) = _
    simp only [encoded_weight_entries]
    by_cases h : b = j
    · subst j; simp
    · have hz (c : Bit) : ¬(c = b ∧ c = j) := fun hc ↦ h (hc.1.symm.trans hc.2)
      simp [hz, h]
  refine ⟨he, ?_⟩
  rw [he]
  ext b j
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    norm_num [diagonal_apply, inputWeight, weightedOuter, signals, conjTwo]

/-- The prior-weighted difference of the input states is `diag(3/10, -3/10)`. -/
theorem input_weight_difference :
    inputWeight 0 - inputWeight 1 =
      diagonal (fun b ↦ if b = 0 then (3 / 10 : ℂ) else -(3 / 10)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inputWeight, weightedOuter, signals, diagonal_apply, conjTwo]

/-- Section 5, following Proposition 23. Reading the computational basis attains the
optimum before encoding, on the two encoded qubits (read the first bit), and after discarding
the second qubit. Nevertheless, conditional subentropy strictly decreases. -/
theorem dephasing_measurement_example :
    (readoutSuccess inputWeight (basisReadout id) id = 4 / 5 ∧ optimalGuess inputWeight = 4 / 5) ∧
    (readoutSuccess encodedWeight (basisReadout Prod.fst) id = 4 / 5 ∧
      optimalGuess encodedWeight = 4 / 5) ∧
    (readoutSuccess outputWeight (basisReadout id) id = 4 / 5 ∧ optimalGuess outputWeight = 4 / 5) ∧
    matrixSubentropy stateAB - matrixSubentropy stateB <
      matrixSubentropy state - matrixSubentropy stateBC := by
  refine ⟨optimal_basis_readout inputWeight 0 1 ?_ ?_ id rfl rfl,
    optimal_basis_readout encodedWeight (0, 0) (1, 1) ?_ ?_ Prod.fst rfl rfl,
    optimal_basis_readout outputWeight 0 1 ?_ ?_ id rfl rfl, ?_⟩
  · norm_num [Matrix.trace, Fin.sum_univ_two, inputWeight, weightedOuter, signals, conjTwo]
  · rw [input_weight_difference]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [basisProjector, diagonal_apply]
  · norm_num [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, encodedWeight, weightedOuter,
      signals, conjTwo]
  · ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [encodedWeight, weightedOuter, signals, basisProjector, diagonal_apply, conjTwo]
  · rw [(output_weight_dephasing 1).2]
    norm_num [Matrix.trace, Fin.sum_univ_two]
  · rw [(output_weight_dephasing 0).2, (output_weight_dephasing 1).2]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [basisProjector, diagonal_apply]
  · have h := quantum_ssa_counterexample.2.1
    unfold deficit at h
    linarith

end Papers.arxiv_2611_30220.QuantumCounterexample
