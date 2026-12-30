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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputCompressed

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

/-- `selected` is given by `feed L (selection J) (pureGate m U V)`. -/
def selected (U : Mat n) (L : Matrix (n × r) a ℂ)
    (J : Matrix (b × Fin m) (n × r) ℂ) (V : Mat n) :=
  feed L (selection J) (pureGate m U V)

theorem selected_nominal (hd : Dilation W U L J) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    selected U L J U = channelOutput W U := by
  rw [selected,pureGate_nominal hu,feed_apply,hd.projects,channelMean_nominal hm]

theorem selected_derivative (hd : Dilation W U L J) (hm : 0 < m) (ht : ChannelTest W)
    (hu : Uᴴ * U = 1) {f : ℂ → Mat n} {t : ℂ} {Z : Mat n}
    (h : f t = U) (hf : HasDerivAt f Z t) :
    let P := (m:ℂ) • matrixMean (insertion W U Z)
    HasDerivAt (fun z => selected U L J (f z)) P t ∧
      HasDerivAt (fun z => channelOutput W (f z)) P t := by
  let H := LinearMap.toContinuousLinearMap (feed L (selection J))
  have he : H Z = matrixMean (insertion W U Z) := insertion_average hd Z
  refine ⟨?_,?_⟩
  · have hh := H.hasFDerivAt.comp_hasDerivAt t (power_derivative hm hu h hf)
    rw [map_smul,he] at hh
    exact hh
  · have hh := amplitude_derivative hm ht hf
    rw [h,← hd.projects,insertion_average hd] at hh
    exact hh

theorem selected_chord (hd : Dilation W U L J) (hm : 0 < m) (ht : ChannelTest W)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ChordBound m U V (fun t => selected U L J (Radius.line U V t)) ∧
    ChordBound m U V (fun t => channelOutput W (Radius.line U V t)) :=
  ⟨(power_chord hm hu hv).transfer (feed L (selection J))
    (feed_bound (hd.encoder hm ht hu) (hd.defect hm).1),output_chord ht hm hu hv⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
