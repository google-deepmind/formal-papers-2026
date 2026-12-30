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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitR

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {A B W : Mat n} {u v : ℂ}

open QuantumLearning.CombFactor

/-- Abbreviation for `Bool × Bool`. -/
abbrev Bit := Bool × Bool

/-- `axis` is given by `(if i.2 then 1 else -1) * (if i.1 then 1 else -Complex.I)`. -/
def axis (i : Bit) : ℂ :=
  (if i.2 then 1 else -1) * (if i.1 then 1 else -Complex.I)

/-- `read` is given by `2 * conj (axis i)`. -/
def read (i : Bit) := 2 * conj (axis i)

/-- `prob` is given by `(1 + (axis i * v).re) / 4`. -/
def prob (v : ℂ) (i : Bit) := (1 + (axis i * v).re) / 4

lemma axis_unit (i : Bit) : axis i * conj (axis i) = 1 := by
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> simp [axis]

lemma axis_norm (i : Bit) : ‖axis i‖ = 1 := by
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> simp [axis]

lemma read_norm (i : Bit) : ‖read i‖ = 2 := by
  simp [read,axis_norm]

lemma prob_nonneg (hv : ‖v‖ ≤ 1) (i : Bit) : 0 ≤ prob v i := by
  have h := Complex.abs_re_le_norm (axis i * v)
  rw [norm_mul,axis_norm,one_mul] at h
  unfold prob
  linarith [(abs_le.mp h).1]

lemma prob_sum (v : ℂ) : ∑ i, prob v i = 1 := by
  simp [Bit,Fintype.sum_prod_type,prob,axis]
  ring

lemma read_mean (v : ℂ) : ∑ i, prob v i • read i = v := by
  rw [Fintype.sum_prod_type]
  apply Complex.ext <;> simp [read,prob,axis]
    <;> ring

/-- `quadrant` is given by `(1 / 2 : ℝ) • phaseEffect (axis i)`. -/
def quadrant (i : Bit) := (1 / 2 : ℝ) • phaseEffect (axis i)

theorem quadrant_povm :
    (∀ i, (quadrant i).PosSemidef) ∧ (∑ i, quadrant i) = 1 := by
  refine ⟨fun i => (phaseEffect_psd (axis_unit i)).smul (by norm_num : (0:ℝ) ≤ 1/2), ?_⟩
  have he (j : Bool) : ∑ i, quadrant (j,i) = (1/2:ℝ) • (1 : Qub) := by
    rw [Fintype.sum_bool,quadrant,quadrant,← smul_add]
    rw [show axis (j,false) = -axis (j,true) by cases j <;> simp [axis],
      (phaseEffect_measure (axis_unit _)).2.2]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,he,he,← add_smul]
  norm_num

theorem read_physical {P : List Port} {Z : Sq P ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hz : cross (portSpace P) Z) :
    ∃ a b : Arm P, ∀ (c : Circuit P) (s : ℂ), c.ValidAt s → ∀ m i,
      (trace (quadrant i * repeatControl (branchPair a b c s) m)).re =
        prob (z Z (c.scaled s) ^ m) i := by
  obtain ⟨a,b,he⟩ := arms_realized ha ho hz
  refine ⟨a,b,fun c s hc m i => ?_⟩
  rw [quadrant,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]
  change 1/2 * circuitAccept a b (axis i) m c s = _
  rw [circuitAccept_eq he hc,prob,z]
  ring

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
