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

public import Papers.quantum_learning_and_measurement.PhaseProtocols

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local effects and parity probabilities for nonidentical devices
-/

noncomputable section
namespace QuantumLearning.CombFactor.Network
open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate

variable {M : ℕ} {E : Fin M → Type} [∀ t, Fintype (E t)] {A : ∀ t, Bool → E t → ℂ}

/-- `wordEffect` is given by `(Phase.tensor fun t => localBit (A t) (u t) (x t)).submatrix (word
M) (word M)`. -/
def wordEffect (A : ∀ t, Bool → E t → ℂ) (u : Fin M → ℂ) (x : Bits M) : Qub :=
  (Phase.tensor fun t => localBit (A t) (u t) (x t)).submatrix (word M) (word M)

theorem wordEffect_entry (A : ∀ t, Bool → E t → ℂ) (u : Fin M → ℂ) (x : Bits M) (i j : Bool) :
    wordEffect A u x i j = ∏ t, localBit (A t) (u t) (x t) i j := rfl

theorem wordEffect_psd (A : ∀ t, Bool → E t → ℂ) (u : Fin M → ℂ)
    (hu : ∀ i, u i * conj (u i) = 1) (x : Bits M) : (wordEffect A u x).PosSemidef :=
  (Phase.tensor_psd _ fun i => localBit_psd (A i) (hu i) (x i)).submatrix _

theorem wordEffect_total (ha : ∀ t, UnitArms (A t)) (hm : 1 ≤ M) (u : Fin M → ℂ) :
    ∑ x, wordEffect A u x = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [wordEffect_entry]
  rw [← Fintype.prod_sum (fun t x => localBit (A t) (u t) x i j)]
  simp_rw [← Matrix.sum_apply,fun i => localBit_total (ha i)]
  simp [Matrix.one_apply,Nat.ne_of_gt hm]

theorem wordEffect_signed (A : ∀ t, Bool → E t → ℂ) (u : Fin M → ℂ) (i j : Bool) :
    ∑ x, signWord x * wordEffect A u x i j = ∏ t, signedBit (A t) (u t) i j := by
  simp only [signWord,wordEffect_entry,← Finset.prod_mul_distrib,signedBit,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact (Fintype.prod_sum (fun t x => bitSign x * localBit (A t) (u t) x i j)).symm

/-- `wordProb` is given by `plusWeight (wordEffect A u x)`. -/
def wordProb (A : ∀ t, Bool → E t → ℂ) (u : Fin M → ℂ) (x : Bits M) : ℂ :=
  plusWeight (wordEffect A u x)

theorem wordProb_nonneg (A : ∀ t, Bool → E t → ℂ) (u : Fin M → ℂ)
    (hu : ∀ i, u i * conj (u i) = 1) (x : Bits M) : 0 ≤ wordProb A u x :=
  Phase.trace_psd_mul (wordEffect_psd A u hu x) fringe_start.1

theorem wordProb_total (ha : ∀ t, UnitArms (A t)) (hm : 1 ≤ M) (u : Fin M → ℂ) :
    ∑ x, wordProb A u x = 1 := by
  simp only [wordProb,plusWeight]
  rw [← Matrix.trace_sum,← Matrix.sum_mul,wordEffect_total ha hm, Matrix.one_mul,fringe_start.2]


/-- The GHZ state is the balanced input after embedding. -/
theorem wordProb_born (A : ∀ t, Bool → E t → ℂ) (u : Fin M → ℂ) (x : Bits M) :
    wordProb A u x = trace (Phase.tensor (fun t => localBit (A t) (u t) (x t)) *
      (ghzEmbed M * fringe 1 * (ghzEmbed M)ᴴ)) := by
  rw [wordProb,plusWeight,wordEffect,← ghz_restrict]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (ghzEmbed M)ᴴ, Matrix.mul_assoc, Matrix.mul_assoc]

theorem wordProb_signed (A : ∀ t, Bool → E t → ℂ) (hm : 1 ≤ M) (u : Fin M → ℂ) :
    ∑ x, signWord x * wordProb A u x =
      (((∏ t, u t) * (∏ t, overlapEntry (A t) false true)).re : ℂ) := by
  simp only [wordProb,plusWeight_entries,← mul_div_assoc,mul_add,← Finset.sum_div,
    Finset.sum_add_distrib,wordEffect_signed,signedBit_entry]
  rw [Complex.re_eq_add_conj]
  simp [Nat.ne_of_gt hm,Finset.prod_mul_distrib]

/-- `evenProb` is given by `∑ x, if signWord x = 1 then wordProb A u x else 0`. -/
def evenProb (A : ∀ t, Bool → E t → ℂ) (u : Fin M → ℂ) : ℂ :=
  ∑ x, if signWord x = 1 then wordProb A u x else 0

theorem evenProb_eq (ha : ∀ t, UnitArms (A t)) (hm : 1 ≤ M) (u : Fin M → ℂ) :
    evenProb A u = (1 + (((∏ t, u t) * (∏ t, overlapEntry (A t) false true)).re : ℂ)) / 2 := by
  rw [← wordProb_signed A hm u,← wordProb_total ha hm u, ← Finset.sum_add_distrib,
    Finset.sum_div,evenProb]
  apply Finset.sum_congr rfl
  intro x _
  rcases signWord_cases x with h | h
  · rw [ite_eq_left h,h]
    ring
  · rw [ite_eq_right (by rw [h];norm_num),h]
    ring


end QuantumLearning.CombFactor.Network


end

end Papers.quantum_learning_and_measurement
