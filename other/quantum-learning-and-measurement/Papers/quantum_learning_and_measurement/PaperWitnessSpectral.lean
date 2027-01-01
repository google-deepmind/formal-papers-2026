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

public import Papers.quantum_learning_and_measurement.WordSpectralOneInput
public import Papers.quantum_learning_and_measurement.WordSpectralFamilyOutput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Identity and the bit flip on the second of two qubits. The physical readout
returns both normalized Choi matrices, whose all-zero entries differ. -/

open Matrix Phase Phase.UnitaryMemory
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Real

noncomputable section
namespace QuantumLearning.PaperWitness.Spectral

open WordSpectral CombFactor


/-- Abbreviation for `Fin 2`. -/
abbrev n (_ : Bool) := Fin 2
/-- `U` is given by `fun _ => 1`. -/
def U : Gates n := fun _ => 1
/-- `V` is given by `fun i => if i then !![0,1;1,0] else 1`. -/
def V : Gates n := fun i => if i then !![0,1;1,0] else 1
/-- `slots` is given by `(Finset.univ : Finset Bool)`. -/
def slots (_ : Unit) := (Finset.univ : Finset Bool)

theorem first : Valid U := by intro i; simp [U]
theorem second : Valid V := by
  intro i
  cases i
  · simp [V]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [V,n,Matrix.mul_apply,Fin.sum_univ_two]

/-- `pair` is given by `Classical.choice (choosePair (first i) (second i))`. -/
def pair (i : Bool) : Pair (U i) (V i) := Classical.choice (choosePair (first i) (second i))

theorem pure :
    ∃ (D : Type) (_ : Fintype D) (B : Matrix (Fin 2) D ℂ),
      ‖pureVec B‖ = 1 ∧ ‖⟪pureKet B (U true),pureKet B (V true)⟫_ℂ‖ =
        Real.cos (pair true).b :=
  (pair true).one_input

/-- Abbreviation for `Row n (slots w)`. -/
abbrev out (w : Unit) := Row n (slots w)

/-- `L` is given by `fun _ _ => (1/2:ℂ) • 1`. -/
def L : Family n slots out (fun _ => Unit) := fun _ _ => (1/2:ℂ) • 1

theorem read (w : Unit) (C : Mat (out w)) : operators (L w) C = (1/4:ℂ) • C := by
  simp only [operators,L,Fintype.sum_unique,conjTranspose_smul,conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul]
  norm_num

theorem trace_two {C : Mat (Fin 2 × Fin 2)} (hc : Channel C) : C.trace = 2 := by
  have h := congrArg Matrix.trace hc.2
  simp only [traceOut,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,Fin.sum_univ_two] at h
  norm_num [Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two] at h ⊢
  linear_combination h

theorem physical : Physical L := by
  intro C hc
  have ht (w : Unit) : (inputMatrix (slots w) C).trace = 4 := by
    rw [inputMatrix,Stream.tensor_trace]
    simp only [fun i : slots w => trace_two (hc i)]
    norm_num [slots]
  rw [Fintype.sum_unique,read,Matrix.trace_smul,ht,smul_eq_mul]
  norm_num

/-- `result` is given by `operators (L ()) (inputMatrix (slots ()) (fun i => choiOp (T i)))`. -/
def result (T : Gates n) :=
  operators (L ()) (inputMatrix (slots ()) (fun i => choiOp (T i)))

/-- `zero` is given by `fun _ => (0,0)`. -/
def zero : out () := fun _ => (0,0)

theorem different : result U ≠ result V := by
  intro h
  have g := congrArg (fun M => M zero zero) h
  simp only [result,read,choiFamily,Matrix.smul_apply,vecMulVec_apply,
    Pi.star_apply,input,choiKet,zero] at g
  have hU : (∏ i : slots (), U i 0 0) = 1 := by simp [U]
  have hV : (∏ i : slots (), V i 0 0) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨true,by simp [slots]⟩ : slots ()))
    simp [V]
  rw [hU,hV] at g
  norm_num at g

theorem universal_input :
    ∃ (w : Unit) (B : Probe (fun i : slots w => n i)),
      Covered slots (fun i => (pair i).b) (∑ i ∈ slots w, (pair i).b) ∧
      Same (B.state (select (slots w) U)) (B.state (select (slots w) V)) U V L := by
  obtain ⟨w,B,h,_,all⟩ := two_assignments pair first second slots
  exact ⟨w,B,h,all L physical⟩


end QuantumLearning.PaperWitness.Spectral
end

end Papers.quantum_learning_and_measurement
