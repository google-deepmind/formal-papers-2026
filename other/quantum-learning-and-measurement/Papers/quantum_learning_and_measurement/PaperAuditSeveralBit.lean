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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralUniversal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A commuting family of one-output probes with unit local information
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

/-- `signBit` is given by `if b then 1 else -1`. -/
def signBit (b : Bool) : ℝ := if b then 1 else -1
/-- `tilt` is given by `diagonal (fun i => (signBit i : ℂ))`. -/
def tilt : Mat Bool := diagonal (fun i => (signBit i : ℂ))
/-- `bit` is given by `1 + t • tilt`. -/
def bit (t : ℝ) : Mat Bool := 1 + t • tilt
/-- `classicalBit` is given by `Submodule.span ℝ {tilt}`. -/
def classicalBit : Submodule ℝ (Mat Bool) := Submodule.span ℝ {tilt}

lemma bit_diag (t : ℝ) :
    bit t = diagonal (fun i => ((1 + t * signBit i : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [bit,tilt,Complex.real_smul]
  · simp [bit,tilt,h]

lemma bit_proc {t : ℝ} (ht : |t| ≤ 1) : proc classicalBit (bit t) := by
  constructor
  · rw [bit_diag,posSemidef_diagonal_iff]
    intro i
    obtain ⟨h,h'⟩ := abs_le.mp ht
    apply Complex.nonneg_iff.mpr
    cases i <;> simp [signBit] <;> linarith
  rw [bit,add_sub_cancel_left, classicalBit,Submodule.mem_span_singleton]
  exact ⟨t,rfl⟩

lemma bit_trace {X : Mat Bool} (h : proc classicalBit X) : X.trace = 2 := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h.2
  have he : X = bit r := by rw [bit,hr,add_sub_cancel]
  rw [he,bit_diag,trace_diagonal,Fintype.sum_bool]
  simp [signBit]
  ring

lemma classicalBit_traceless : traceless classicalBit := by
  intro X hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
  simp [tilt,trace_smul,signBit]

/-- `source` is given by `bit (Real.sin (x i))`. -/
def source (x : Params p) (i : Fin p) : Mat Bool := bit (Real.sin (x i))

lemma source_proc (x : Params p) (i : Fin p) : proc classicalBit (source x i) :=
  bit_proc (Real.abs_sin_le_one _)

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
