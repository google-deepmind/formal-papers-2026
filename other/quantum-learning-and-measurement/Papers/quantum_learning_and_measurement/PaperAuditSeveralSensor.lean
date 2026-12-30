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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralCoin
public import Papers.quantum_learning_and_measurement.PaperAuditSeveralBit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact reduction of a one-slot quantum instrument to a binary experiment
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

/-- Abbreviation for `{i}`. -/
abbrev sensors (i : Fin p) : Finset (Fin p) := {i}
/-- Abbreviation for `Bool`. -/
abbrev bits (_ : Fin p) := Bool
/-- Abbreviation for `Row bits (sensors i)`. -/
abbrev entries (i : Fin p) := Row bits (sensors i)
/-- Abbreviation for `⟨i,Finset.mem_singleton_self i⟩`. -/
abbrev datum (i : Fin p) : sensors i := ⟨i,Finset.mem_singleton_self i⟩

/-- `readBit` has type `entries i ≃ Bool` in exact reduction of a one-slot quantum instrument to a
binary experiment. -/
def readBit (i : Fin p) : entries i ≃ Bool where
  toFun x := x (datum i)
  invFun b := fun _ => b
  left_inv x := by
    funext j
    have hj : j = datum i := Subtype.ext (Finset.mem_singleton.mp j.property)
    rw [hj]
  right_inv _ := rfl

/-- `liftBit` is given by `X.submatrix (readBit i) (readBit i)`. -/
def liftBit (i : Fin p) (X : Mat Bool) : Mat (entries i) :=
  X.submatrix (readBit i) (readBit i)

lemma one_tensor (Y : Fin p → Mat Bool) (i : Fin p) :
    Stream.tensor (onWord (sensors i) Y) = liftBit i (Y i) := by
  ext x y
  rw [Stream.tensor_apply,Finset.prod_eq_single (datum i)]
  · rfl
  · intro j _ hj
    exact (hj (Subtype.ext (Finset.mem_singleton.mp j.property))).elim
  · exact fun h => False.elim (h (Finset.mem_univ _))

lemma effect_law (i : Fin p) (A : Mat (entries i)) (t : ℝ) :
    rp A (liftBit i (bit t)) = rp A (liftBit i 1) + t * rp A (liftBit i tilt) := by
  rw [← rp_smul,← rp_add]
  rfl

lemma effect_sign (i : Fin p) (A : Mat (entries i)) (ha : A.PosSemidef) :
    0 ≤ rp A (liftBit i 1) + rp A (liftBit i tilt) ∧
    0 ≤ rp A (liftBit i 1) - rp A (liftBit i tilt) := by
  have h (t : ℝ) (ht : |t| ≤ 1) : 0 ≤ rp A (liftBit i 1) + t * rp A (liftBit i tilt) := by
    rw [← effect_law]
    exact rp_nonneg ha ((bit_proc ht).1.submatrix _)
  exact ⟨by simpa using h 1 (by norm_num),by simpa [sub_eq_add_neg] using h (-1) (by norm_num)⟩

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
