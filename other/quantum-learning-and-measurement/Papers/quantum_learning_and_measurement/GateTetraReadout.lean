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

public import Papers.quantum_learning_and_measurement.GateTetraThrough

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit Kraus readout returns a scalar weight for the next specimen
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

/-- `readers` is given by `Matrix.of fun _ j => CFC.sqrt (measure g.1) g.2 j`. -/
def readers (g : Label × Port) : Matrix Unit Port ℂ :=
  Matrix.of fun _ j => CFC.sqrt (measure g.1) g.2 j

lemma readers_effect (g : Label) :
    (∑ a : Port, (readers (g,a))ᴴ * readers (g,a)) = measure g := by
  let T := CFC.sqrt (measure g)
  trans Tᴴ * T
  · ext x y
    simp [readers,Matrix.sum_apply,Matrix.mul_apply,T]
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (measure g))).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (valid_measure g).nonneg

lemma all_readers : ∑ a : Label × Port, (readers a)ᴴ * readers a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [readers_effect,sum_measure]

/-- `resetAt` is given by `active (readers g) (received i true (active step (received i false
(active bellColumn ρ))))`. -/
def resetAt (i : Fin n) (ρ : RegisterLaw n Unit) (g : Label × Port) : RegisterLaw n Unit :=
  active (readers g)
    (received i true (active step (received i false (active bellColumn ρ))))

/-- `boxEffect` is given by `(strategy wire measure g * productCalls b i).trace`. -/
def boxEffect (b : Slots n) (i : Fin n) (g : Label) :=
  (strategy wire measure g * productCalls b i).trace

lemma row_value (ρ : Mat Port) (g : Label) :
    (∑ x : Port, (readers (g,x) * ρ * (readers (g,x))ᴴ) () ()) =
    (measure g * ρ).trace := by
  have ht (v : Matrix Unit Port ℂ) : (v * ρ * vᴴ) () () = ((vᴴ * v) * ρ).trace := by
    rw [Matrix.mul_assoc vᴴ,Matrix.trace_mul_comm vᴴ]
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_unique]
  simp only [ht,← Matrix.trace_sum,← Matrix.sum_mul,readers_effect]

private lemma trace_move (Q : Mat Port) (W : Matrix Port Space ℂ) (X : Mat Space) :
    (Q * (W * X * Wᴴ)).trace = ((Wᴴ * Q * W) * X).trace := by
  rw [← Matrix.mul_assoc Q, Matrix.trace_mul_comm (Q * (W * X))]
  simp only [Matrix.mul_assoc]

lemma next_weight (b : Slots n) (i : Fin n) (g : Label) (ρ : RegisterLaw n Unit) :
    (∑ x : Port, resetAt i ρ (g,x) b () ()) = ρ b () () * boxEffect b i g := by
  let H := onRegister (b i true) (firstRun (b i false) (ρ b))
  have t (z : Port) : resetAt i ρ (g,z) b () () =
      (readers (g,z) * H * (readers (g,z))ᴴ) () () := rfl
  rw [Finset.sum_congr rfl (fun z _ => t z),row_value]
  unfold H boxEffect strategy productCalls
  rw [output_run,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  exact congrArg (fun z : ℂ => ρ b () () * z) (trace_move (measure g) (chain wire)
    (b i false ⊗ₖ b i true))

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
