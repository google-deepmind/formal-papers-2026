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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Iterated pair insertion equals a labelled cube integral with a fixed matching
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual
variable {k N : ℕ}

/-- `sizes` is given by `∏ i, (R.strength (u i).2:ℂ)`. -/
def sizes (u : Row (Slot ι) N) : ℂ := ∏ i, (R.strength (u i).2:ℂ)

theorem sizes_prepend (a : Index ι) (u : Row (Slot ι) N) :
    R.sizes (prepend a u) = R.sizes u * (R.charge a:ℂ) := by
  rw [sizes,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [prepend,Fin.cons_succ,Fin.cons_zero,charge,sizes,Complex.ofReal_mul]
  ring

theorem sizes_perm (u : Row (Slot ι) N) (σ : Equiv.Perm (Fin N)) :
    R.sizes (u ∘ σ) = R.sizes u :=
  Equiv.prod_comp σ (fun i => (R.strength (u i).2:ℂ))

/-- `joint` is given by `∑ u : Labels ι k, R.sizes u * average P f l u`. -/
def joint (P : Spectrum ι M) (k : ℕ) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι)) :=
  ∑ u : Labels ι k, R.sizes u * average P f l u

theorem joint_zero (P : Spectrum ι M) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι)) :
    R.joint P 0 f l = f l := by
  simp [joint,sizes,average_zero]

theorem joint_succ (P : Spectrum ι M) (h : Tested f B) (k : ℕ) (l : List (Stamp ι)) :
    R.joint P (k+1) f l = 2 * R.joint P k (R.advance P f) l := by
  refine (sum_prepend (k := 2*k) (fun u : Labels ι (k+1) =>
    R.sizes u * average P f l u)).trans ?_
  rw [joint,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [sizes_prepend,mul_assoc,← mul_sum,R.average_full P h]
  ring

theorem joint_eq (P : Spectrum ι M) (h : Tested f B) (k : ℕ) (l : List (Stamp ι)) :
    R.joint P k f l = 2^k * ((R.advance P)^[k] f) l := by
  induction k generalizing f B with
  | zero => rw [joint_zero,pow_zero,one_mul]; rfl
  | succ k ih =>
    rw [R.joint_succ P h,ih (R.advance_test P h),pow_succ',Function.iterate_succ_apply,mul_assoc]


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
