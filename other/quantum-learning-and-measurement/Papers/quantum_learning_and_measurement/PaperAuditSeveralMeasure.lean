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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralCeiling

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A valid tester may choose a bit at random and read it without error
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

/-- `inspect` is given by `diagonal (fun x => if x = (readBit i).symm b then ((w i / 2 : ℝ) : ℂ)
else 0)`. -/
def inspect (w : Params p) (i : Fin p) (b : Bool) : Mat (entries i) :=
  diagonal (fun x => if x = (readBit i).symm b then ((w i / 2 : ℝ) : ℂ) else 0)

lemma bit_read (w : Params p) (i : Fin p) (b : Bool) (Y : Mat Bool) :
    (inspect w i b * liftBit i Y).trace = ((w i/2:ℝ):ℂ) * Y b b := by
  simp only [inspect,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [liftBit]

lemma inspection {w : Params p} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    Test sensors bitSpace (inspect w) := by
  constructor
  · intro i b
    rw [inspect,posSemidef_diagonal_iff]
    intro x
    split
    · apply Complex.nonneg_iff.mpr
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.div_ofNat_re, Complex.ofReal_re,
          Complex.div_ofNat_im, Complex.ofReal_im, zero_div, and_true]
      exact div_nonneg (hw i) (by norm_num)
    · exact le_rfl
  intro Y hy
  have hh (i : Fin p) : ∑ b, (inspect w i b * Stream.tensor (onWord (sensors i) Y)).trace =
      (w i:ℂ) := by
    simp only [one_tensor,bit_read,← Finset.mul_sum]
    change ((w i / 2 : ℝ) : ℂ) * (Y i).trace = _
    rw [bit_trace (hy i)]
    push_cast
    ring
  simp only [hh,← Complex.ofReal_sum,ht,Complex.ofReal_one]

lemma inspect_law (w : Params p) (i : Fin p) (b : Bool) :
    bitsLaw (inspect w) ⟨i,b⟩ = toss i (w i / 2) ((w i / 2) * signBit b) := by
  rw [sensor_law]
  simp [rp,bit_read,tilt]

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
