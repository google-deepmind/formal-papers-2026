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

public import Papers.quantum_learning_and_measurement.ResetBridgeReceiver
public import Papers.quantum_learning_and_measurement.PhaseBranches

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equivalence of the scaled deterministic trace equations and the physical device
-/

open Matrix Phase Phase.Metrology QuantumLearning.CombFactor
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker ComplexConjugate

noncomputable section
namespace QuantumLearning.Reset.Ports

variable {P : List Port} {p : Port} {X : Sq P ℂ}


/-- Causal in equivalence of the scaled deterministic trace equations and the physical device. -/
inductive Causal : (P : List Port) → Sq P ℂ → Prop where
  | start : Causal [] 1
  | add {P : List Port} {p : Port} {X : Sq P ℂ} {Y : Sq (p :: P) ℂ}
      (old : Causal P X) (positive : Y.PosSemidef)
      (next : traceOut Y = (Fintype.card p.output : ℂ) • carry p.input X) :
      Causal (p :: P) Y

theorem Causal.affine (h : Causal P X) : proc (portSpace P) X := by
  induction h with
  | start => exact proc_one _
  | @add P p X Y _ hy ht ih =>
    refine ⟨hy,(Fintype.card p.output : ℝ) • (X-1),(portSpace P).smul_mem _ ih.2,?_⟩
    rw [foldSub,ht,traceOut_one,← Complex.coe_smul,Complex.ofReal_natCast,carry_smul,← smul_sub]
    congr 1
    rw [← carry_one p.input (history P)]
    ext ⟨a,i⟩ ⟨b,j⟩
    exact (mul_sub ((1 : Mat p.input) a b) (X i j) ((1 : Mat (history P)) i j)).symm

theorem Causal.iff_affine (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    Causal P X ↔ proc (portSpace P) X := by
  refine ⟨affine,?_⟩
  intro hx
  induction P with
  | nil =>
    have he := hx.2
    rw [portSpace,Submodule.mem_bot,sub_eq_zero] at he
    rw [he]
    exact start
  | cons p P ih =>
    change Fintype.card p.input * inputDim P ≠ 0 at ha
    change Fintype.card p.output * outputDim P ≠ 0 at ho
    obtain ⟨hi,hA⟩ := mul_ne_zero_iff.mp ha
    obtain ⟨hb,hB⟩ := mul_ne_zero_iff.mp ho
    obtain ⟨Y,hy,he⟩ := portPrefix hi hb hx
    exact add (ih hA hB hy) hx.1 he

theorem Causal.realized (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    Causal P X ↔ ∃ c : Circuit P, ∀ z, c.ValidAt z ∧ c.scaled z = X := by
  rw [iff_affine ha ho]
  refine ⟨portProcess_realized ha ho,?_⟩
  rintro ⟨c,hc⟩
  rw [← (hc 1).2]
  exact c.physical _ (hc 1).1

theorem size (P : List Port) :
    Fintype.card (history P) = inputDim P * outputDim P := by
  induction P with
  | nil => simp [history,trivialReg,inputDim,outputDim]
  | cons p P ih =>
    change Fintype.card (p.output × p.input × history P) =
      Fintype.card p.input * inputDim P * (Fintype.card p.output * outputDim P)
    rw [Fintype.card_prod,Fintype.card_prod,ih]
    ring

theorem Causal.total (h : Causal P X) :
    X.trace = Fintype.card (history P) := by
  have he := portSpace_trace P _ h.affine.2
  rwa [trace_sub,trace_one,sub_eq_zero] at he

end QuantumLearning.Reset.Ports

end

end Papers.quantum_learning_and_measurement
