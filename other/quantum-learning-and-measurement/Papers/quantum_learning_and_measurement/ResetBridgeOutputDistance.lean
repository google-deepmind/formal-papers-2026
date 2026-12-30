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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputStableLevels
public import Papers.quantum_learning_and_measurement.ResetBridgeDiamondMax
public import Papers.quantum_learning_and_measurement.StopBridgeSlotRadius
public import Papers.quantum_learning_and_measurement.StopBridgeRadiusLimit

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
open Testing Testing.Diamond

/-- `scaled` is given by `(Fintype.card b : ℂ) • C`. -/
def scaled (C : Mat (b × a)) := (Fintype.card b : ℂ) • C

omit [DecidableEq b] [DecidableEq a] [Fintype d] [DecidableEq d] in
theorem scaled_amplify [Nonempty b] (C : Mat (b × a)) (X : Mat (a × d)) :
    Block.Last.channel (scaled C) X = applyWith C X := by
  ext i j
  simp only [Block.Last.channel,scaled,applyWith,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,mul_assoc,← Finset.mul_sum]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

omit [Fintype a] in
theorem scaled_proc [Finite a] (hc : Valid C) :
    proc (space b a) (scaled C) := by
  let _ := Fintype.ofFinite a
  obtain ⟨hp,he⟩ := (Slot.valid_iff C).mp hc
  refine device.mpr ⟨(hp.smul (show 0 ≤ (Fintype.card b : ℂ) by positivity)).nonneg,?_⟩
  have hx : traceOut C = 1 := by
    ext x y
    simpa only [traceOut,Matrix.of_apply,Slot.marginal_apply,Matrix.one_apply,
        eq_comm] using Matrix.ext_iff.mpr he y x
  change traceOut ((Fintype.card b : ℂ) • C) = _
  rw [traceOut_smul,hx]

variable [Nonempty b] [Nonempty a]

theorem distance_maximum (hc : Valid C) (ht : Valid T) :
    IsGreatest {z : ℝ | ∃ X : Mat (a × a), traceNorm X ≤ 1 ∧
      traceNorm (applyWith C X - applyWith T X) / 2 = z}
      (tAll (space b a) 1 (scaled T) (scaled C)) := by
  have hx := scaled_proc hc
  have hy := scaled_proc ht
  have h := stabilized (hx.1.isHermitian.sub hy.1.isHermitian)
  rw [(single_identity (proper b a) hy hx).1]
  constructor
  · obtain ⟨Z,hz,he⟩ := h.1
    rw [channel_sub,scaled_amplify,scaled_amplify] at he
    exact ⟨Z,hz,by rw [he]⟩
  rintro _ ⟨Z,hz,rfl⟩
  rw [← scaled_amplify,← scaled_amplify,← channel_sub]
  exact div_le_div_of_nonneg_right (h.2 ⟨Z,hz,rfl⟩) (by norm_num)

theorem distance_eq (hc : Valid C) (ht : Valid T) :
    distance C T = tAll (space b a) 1 (scaled T) (scaled C) :=
  (distance_maximum hc ht).csSup_eq

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
