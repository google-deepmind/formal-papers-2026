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

public import Papers.quantum_learning_and_measurement.ResetBridgePortTaps

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

/-- Fields of `CanonRotor` for the companion construction: `phase`. -/
structure CanonRotor (V : Submodule ℝ (Mat n)) (F : ℝ → Mat n) : Prop extends Harmonic V F where
  /-- `CanonRotor.phase` in the companion construction. -/
  phase : ∃ E G Z, Canon V E ∧ Canon V G ∧ (fromBlocks E Z Zᴴ G).PosSemidef ∧
    ∀ t, (F t * Z).trace = turn t

omit [Nonempty n] in
theorem CanonRotor.rotor (h : CanonRotor V F) : Rotor V F := by
  obtain ⟨E,G,Z,he,hg,hz,hr⟩ := h.phase
  exact ⟨h.toHarmonic,⟨Z,⟨E,G,he.test,hg.test,hz⟩,hr⟩⟩

omit [Nonempty n] in
theorem send_read (h : Tracks A B U) (d : i ≠ j) (hr : (r • B).trace = 1) (t : ℝ) :
    (send i j B U t * ((r/Fintype.card O) • chord i j U)).trace = turn t := by
  have hO : (Fintype.card O:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [send,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_div_cancel₀ _ hO,
    trace_smul,h.pulse_read d,Complex.real_smul,mul_left_comm]
  rw [trace_smul,Complex.real_smul] at hr
  rw [hr,mul_one]

omit [Nonempty n] in
theorem Taps.signal (h : Taps V I) (ho : 1 < Fintype.card O) :
    ∃ F, CanonRotor (stepSpace V O I) F := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp ho
  obtain ⟨A,B,U,r,h,hr,ha,hb⟩ := h
  have hO : Fintype.card O ≠ 0 := by omega
  have he := canon_step (h.left.smul hr) ha hO
  have hg := canon_step (h.right.smul hr) hb hO
  rw [dilute_scale] at he hg
  refine ⟨send i j B U,⟨⟨send_valid h hij,send_coeff i j B U⟩,⟨_,_,_,he,hg,
    h.scaled_block i j (by positivity : 0 ≤ r/Fintype.card O),?_⟩⟩⟩
  exact send_read h hij (by rw [← foldTrace,hb.total])

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
