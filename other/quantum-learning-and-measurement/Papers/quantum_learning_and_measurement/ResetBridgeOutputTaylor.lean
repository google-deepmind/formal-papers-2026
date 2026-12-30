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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputRemainder

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
variable {W : Matrix b (Slots m n × a) ℂ}
  {L : Matrix (n × r) a ℂ} {J : Matrix (b × Fin m) (n × r) ℂ}

omit [DecidableEq n] [Fintype n] in
theorem along_chord {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Mat n → E} {P : E}
    (h : HasDerivAt (fun z : ℂ => F (U + z • (V-U))) P 0) :
    HasDerivAt (fun t => F (Radius.line U V t)) P 0 := by
  have hx : HasDerivAt (fun z : ℂ => F (U + z • (V-U))) P ((0:ℝ):ℂ) := by
    simpa only [Complex.ofReal_zero] using h
  have hd := hx.scomp (0:ℝ) (hasDerivAt_id (0 : ℝ)).ofReal_comp
  simpa only [Function.comp_def,id_eq,Complex.ofReal_one,one_smul,Complex.coe_smul,
      Radius.line] using! hd

theorem chord_slopes (hd : Dilation W U L J) (hm : 0 < m) (ht : ChannelTest W)
    (hu : Uᴴ * U = 1) (V : Mat n) :
    let P := (m:ℂ) • matrixMean (insertion W U (V-U))
    HasDerivAt (fun t => selected U L J (Radius.line U V t)) P 0 ∧
      HasDerivAt (fun t => channelOutput W (Radius.line U V t)) P 0 := by
  let f := fun z : ℂ => U + z • (V-U)
  have hf : HasDerivAt f (V-U) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id (0 : ℂ)).smul_const (V-U)).const_add U
  have hs := selected_derivative hd hm ht hu (by simp [f] : f 0 = U) hf
  exact ⟨along_chord hs.1,along_chord hs.2⟩

theorem selected_taylor (hd : Dilation W U L J) (hm : 0 < m) (ht : ChannelTest W)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖selected U L J V - channelOutput W V‖ ≤ (m:ℝ) * (m-1) * ‖V-U‖^2 := by
  obtain ⟨hs,ho⟩ := selected_chord hd hm ht hu hv
  obtain ⟨ds,do'⟩ := chord_slopes hd hm ht hu V
  have h := (norm_sub_le _ _).trans
    (add_le_add (chord_remainder hs ds) (chord_remainder ho do'))
  have hl : Radius.line U V 1 = V := by simp [Radius.line]
  have hz : Radius.line U V 0 = U := by simp [Radius.line]
  simp only [hl,hz,selected_nominal hd hm hu,sub_sub_sub_cancel_right] at h
  exact h.trans_eq (by ring)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
