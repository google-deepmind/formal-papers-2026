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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputSelected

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

theorem chord_remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hb : ChordBound m U V f) {D : E} (hd : HasDerivAt f D 0) :
    ‖f 1 - f 0 - D‖ ≤ (m : ℝ) * (m-1) * ‖V-U‖^2 / 2 := by
  obtain ⟨g,k,hg,hk⟩ := hb
  let B : ℝ := m * ((m:ℝ)-1) * ‖V-U‖^2
  have hl (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖g t - D‖ ≤ B*t := by
    rw [hd.unique (hg 0).1]
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := k) (C := B) (fun x _ => (hg x).2.hasDerivWithinAt)
      (fun x hx => (hk x hx).2) (Set.left_mem_Icc.mpr zero_le_one) ht
    rwa [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).2.continuousAt
  have hi := hc.intervalIntegrable (μ := volume) 0 1
  have he : ∫ t : ℝ in 0..1, g t - D = f 1 - f 0 - D := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hg t).1) hi,
      intervalIntegral.integral_const,sub_zero,one_smul]
  rw [← he]
  apply (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => B*t)
    zero_le_one (Eventually.of_forall fun t ht => hl t ⟨ht.1.le,ht.2⟩)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)).trans_eq
  rw [intervalIntegral.integral_const_mul,integral_id]
  unfold B
  ring

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
