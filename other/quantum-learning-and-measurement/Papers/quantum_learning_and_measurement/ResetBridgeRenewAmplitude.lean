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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewMeasure

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}
variable {G Q : Gram} {ι : Type} [Fintype ι] {P : ι → Gram}
  {H : ι → Mat Bool} {u : ι → Mat A → ℝ} {r : Mat A → ℝ} {v : ℝ}

/-- `priorMass` is given by `if s then G.b else G.a`. -/
def priorMass (G : Gram) (s : Bool) := if s then G.b else G.a

lemma mass_nn (G : Gram) (s : Bool) : 0 ≤ priorMass G s := by
  cases s
  · exact G.ha
  · exact G.hb

/-- `amplitude` is given by `((√(priorMass G s) : ℝ) : ℂ) • Q.state s`. -/
def amplitude (G Q : Gram) (s : Bool) :=
  ((√(priorMass G s) : ℝ) : ℂ) • Q.state s

theorem weighted_pair (G Q : Gram) :
    ((G.keep false).schur Q).Realizes (amplitude G Q) := by
  intro i j
  rw [amplitude,amplitude,inner_smul_left,inner_smul_right,Q.code]
  cases i <;> cases j <;>
    simp only [priorMass,Gram.entry,Gram.keep,Gram.erase,Gram.schur,Bool.false_eq_true,
      ite_true,ite_false,Complex.conj_ofReal,Complex.ofReal_mul,Real.sqrt_mul G.ha]
  · have he := congrArg Complex.ofReal (Real.sq_sqrt G.ha)
    rw [Complex.ofReal_pow] at he
    rw [← _root_.mul_assoc,← sq,he]
  · ring
  · ring
  · have he := congrArg Complex.ofReal (Real.sq_sqrt G.hb)
    rw [Complex.ofReal_pow] at he
    rw [← _root_.mul_assoc,← sq,he]

theorem weighted_projection (G Q : Gram) (s : Bool) :
    projector (amplitude G Q s) = priorMass G s • projector (Q.state s) := by
  rw [amplitude,projector_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (mass_nn _ _)]
  rfl

lemma projection_trace (G : Gram) (s : Bool) :
    (projector (G.state s)).trace = (priorMass G s : ℂ) := by
  rw [projector_trace,G.code]
  cases s <;> rfl

lemma act_mul (T U : Mat Bool) (x : Ket Bool) :
    act (T*U) x = act T (act U x) := by
  unfold act
  rw [WithLp.ofLp_toLp,Matrix.mulVec_mulVec]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
