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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputIterate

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

omit [DecidableEq b] [DecidableEq e] in
theorem drive_iterate (c : Encoding A Y d r) (o : d) (V : Mat n) (X : Mat a) (m : ℕ) :
    c.circuit o V X m =
      (channelMap (fun i => query c.lead (rebound o c.embed) i V))^[m] (c.state * X * c.stateᴴ) :=
          by
  induction m with
  | zero => rfl
  | succ m ih => rw [Encoding.circuit,ih,Function.iterate_succ_apply',query_map]

theorem delivery (c : Encoding A Y d r) (R : c.Decoder)
    (hu : (A none)ᴴ * A none = 1) (hd : Fintype.card d ≤ budget) (hm : 0 < m) :
    PerformsMap budget m (c.deliver R.o R.z R.complement m) := by
  have hl := @query_stage n d d r (Option (n × r)) _ _ _ _ _ _ _ _
    c.lead (rebound R.o c.embed)
    (c.lead_iso hu) (rebound_complete (W := c.embed) R.o c.isometry)
  have hp := discard_complete (a := d) (b := b) (e := e) (ω := Option d)
    (L := channelDecoder R.z c.readout R.complement)
    (channelDecoder_complete (C := c.readout) (D := R.complement) R.z R.complete)
  convert iterate (n := n) (a := a) (d := d) (b := b) (U := c.state)
    (κ := Option d × e) (ι := Option (n × r)) hl hp hd c.launch hm using 1
  funext V X
  rw [Encoding.deliver,drive_iterate,discard]

theorem no_feedback (hf : Sensor f A) (hm : 0 < m)
    (hl : LabelFree m f A N D Y d r) (hd : Fintype.card d ≤ budget) :
    Sequential budget m f (Operations.cross N N) D := by
  obtain ⟨c,R,ω,_,K,hk,he⟩ := hl
  exact (delivery c R hf.nominal_unitary hd hm).sequential hk he

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
