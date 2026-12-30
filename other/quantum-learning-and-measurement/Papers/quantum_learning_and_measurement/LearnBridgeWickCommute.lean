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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickAdvance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Commuting Wick insertions and the iterated coefficient bounds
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

theorem insert_advance (P Q : Spectrum ι M) (a b : Slot ι) (h : Tested f B)
    (l : List (Stamp ι)) :
    insertPair P a b (R.advance Q f) l =
      ∑ v, (R.charge v : ℂ) * insertPair P a b (insertPair Q v.1 v.2 f) l := by
  have he (z : Domain) : integrand P a b (R.advance Q f) l z =
      ∑ v, (R.charge v : ℂ) * integrand P a b (insertPair Q v.1 v.2 f) l z := by
    unfold integrand advance
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold insertPair
  simp_rw [he]
  rw [integral_finsetSum _ (fun v _ =>
    ((h.insert Q v.1 v.2).integrable P a b l).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

theorem advance_commute (P Q : Spectrum ι M) (h : Tested f B) :
    R.advance P (R.advance Q f) = R.advance Q (R.advance P f) := by
  funext l
  unfold advance
  change (∑ v, (R.charge v : ℂ) * insertPair P v.1 v.2 (R.advance Q f) l) =
    ∑ v, (R.charge v : ℂ) * insertPair Q v.1 v.2 (R.advance P f) l
  simp_rw [R.insert_advance _ _ _ _ h,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h.exchange P Q,mul_left_comm]

/-- `raw` is given by `(R.advance P)^[n] R.word`. -/
def raw (P : Spectrum ι M) (n : ℕ) := (R.advance P)^[n] R.word

theorem raw_zero (P : Spectrum ι M) : R.raw P 0 = R.word := rfl

theorem raw_succ (P : Spectrum ι M) (n : ℕ) :
    R.raw P (n+1) = R.advance P (R.raw P n) := Function.iterate_succ_apply' _ _ _

theorem raw_test (P : Spectrum ι M) (n : ℕ) : Tested (R.raw P n) (growth M G ^ n) := by
  induction n with
  | zero => rw [raw_zero,pow_zero]; exact R.word_tested
  | succ n ih => rw [raw_succ,pow_succ']; exact R.advance_test P ih

theorem raw_commute (P Q : Spectrum ι M) (n : ℕ) :
    R.advance P (R.raw Q n) = (R.advance Q)^[n] (R.advance P R.word) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [raw_succ,R.advance_commute P Q (R.raw_test Q n),ih,Function.iterate_succ_apply']


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
