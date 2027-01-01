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

public import Papers.quantum_learning_and_measurement.StopBridgeCovariance
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

open NormedSpace

variable {d : Type} [Fintype d] [DecidableEq d] {p : ℕ}

/-- `exponential` is given by `exp (∑ i, θ i • X i)`. -/
def exponential (X : Fin p → Mat d) (θ : Fin p → ℝ) : Mat d :=
  exp (∑ i, θ i • X i)

theorem exponential_sensor (X : Fin p → Mat d) (hx : ∀ i, (X i)ᴴ = -X i) :
    Sensor (exponential X) (fun i => Option.elim i 1 X) := by
  constructor
  · simp [exponential,exp_zero]
  · intro θ
    have hs : (∑ i, θ i • X i) ∈ skewAdjoint (Mat d) := by
      rw [skewAdjoint.mem_iff,Matrix.star_eq_conjTranspose,conjTranspose_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conjTranspose_smul,star_trivial,hx,smul_neg]
    let +nondep : NormedAlgebra ℚ (Mat d) := .restrictScalars ℚ ℂ (Mat d)
    exact (exp_mem_unitary_of_mem_skewAdjoint hs).1
  · intro i
    have he (t : ℝ) : exponential X (Pi.single i t) = exp (t • X i) := by
      simp [exponential,Pi.single_apply,ite_smul]
    simp_rw [he]
    simpa only [zero_smul,exp_zero,Matrix.one_mul,Option.elim_some] using
      hasDerivAt_exp_smul_const (X i) (0:ℝ)

namespace Quadratures
variable {n : ℕ}

/-- Abbreviation for `Option (Fin n)`. -/
abbrev Modes (n : ℕ) := Option (Fin n)
/-- Abbreviation for `Fin (n+n)`. -/
abbrev Axes (n : ℕ) := Fin (n+n)

/-- `first` is given by `finSumFinEquiv (Sum.inl i)`. -/
def first (i : Fin n) : Axes n := finSumFinEquiv (Sum.inl i)
/-- `second` is given by `finSumFinEquiv (Sum.inr i)`. -/
def second (i : Fin n) : Axes n := finSumFinEquiv (Sum.inr i)

/-- `rise` is given by `Matrix.single (some i) none 1`. -/
def rise (i : Fin n) : Mat (Modes n) := Matrix.single (some i) none 1
/-- `fall` is given by `Matrix.single none (some i) 1`. -/
def fall (i : Fin n) : Mat (Modes n) := Matrix.single none (some i) 1

/-- `generate` is given by `Sum.elim (fun i => rise i - fall i) (fun i => Complex.I • (rise i +
fall i)) (finSumFinEquiv.symm a)`. -/
def generate (a : Axes n) : Mat (Modes n) :=
  Sum.elim (fun i => rise i - fall i) (fun i => Complex.I • (rise i + fall i))
    (finSumFinEquiv.symm a)

/-- `A` is given by `Option.elim a 1 generate`. -/
def A (n : ℕ) (a : Option (Axes n)) := Option.elim a 1 generate
/-- `U` is given by `exponential (generate (n:=n))`. -/
def U (n : ℕ) := exponential (generate (n:=n))

theorem axes (a : Axes n) : ∃ i, a = first i ∨ a = second i := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective a
  cases i with
  | inl i => exact ⟨i,Or.inl rfl⟩
  | inr i => exact ⟨i,Or.inr rfl⟩

@[simp] theorem gen_first (i : Fin n) : generate (first i) = rise i - fall i := by
  simp [generate,first]

@[simp] theorem gen_second (i : Fin n) :
    generate (second i) = Complex.I • (rise i + fall i) := by
  simp only [generate,second,Equiv.symm_apply_apply,Sum.elim_inr]

theorem sensor (n : ℕ) : Sensor (U n) (A n) := by
  apply exponential_sensor
  intro a
  obtain ⟨i,rfl|rfl⟩ := axes a
  · simp [rise,fall]
  · rw [gen_second,conjTranspose_smul,Complex.star_def,Complex.conj_I,neg_smul]
    simp only [rise,fall,Matrix.conjTranspose_add,Matrix.conjTranspose_single,star_one,
      add_comm]

end Quadratures
end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
