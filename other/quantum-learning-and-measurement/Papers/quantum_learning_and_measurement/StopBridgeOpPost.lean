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

public import Papers.quantum_learning_and_measurement.StopBridgeOpWire
public import Papers.quantum_learning_and_measurement.EchoChannelKraus

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}

variable {B : r → Matrix h (Slots m n × a) ℂ}

omit [DecidableEq a] [DecidableEq b] [DecidableEq r] in
theorem Normal.through (hb : Normal B) {Q : Matrix b h ℂ} (hq : Qᴴ * Q = 1) :
    Normal (fun i => Q * B i) := by
  intro x hx
  simp only [slice_post]
  exact (hb x hx).through (fun _ => Q) (fun _ => hq)

omit [DecidableEq a] [DecidableEq b] [DecidableEq r] [DecidableEq k] in
theorem Normal.split (hb : Normal B) {Q : k → Matrix b h ℂ} (hq : ∑ j, (Q j)ᴴ * Q j = 1) :
    Normal (fun i : r × k => Q i.2 * B i.1) := by
  intro x hx
  simp only [slice_post]
  exact (hb x hx).split (fun _ => Q) (fun _ => hq)

omit [DecidableEq a] [DecidableEq r] [DecidableEq k] in
theorem Normal.query {B : r → Matrix (n × k) (Slots m n × a) ℂ} (hb : Normal B) :
    Normal (fun i => addSlot (B i)) := by
  intro x hx
  simp only [slice_query]
  exact (hb x hx).query

omit [DecidableEq a] [DecidableEq b] [DecidableEq n] [DecidableEq r] [DecidableEq h]
  [Fintype b] in
theorem wires_through (Q : Matrix b h ℂ) (V : Mat n) (X : Mat a) :
    wires (fun i => Q*B i) V X = Q * wires B V X * Qᴴ := by
  simp only [wires,output_post,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

omit [DecidableEq a] [DecidableEq b] [DecidableEq n] [DecidableEq r] [DecidableEq h]
  [DecidableEq k] [Fintype b] in
theorem wires_split (Q : k → Matrix b h ℂ) (V : Mat n) (X : Mat a) :
    wires (fun i : r × k => Q i.2 * B i.1) V X = channelMap Q (wires B V X) := by
  simp only [wires,channelMap,Fintype.sum_prod_type,output_post,conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  rw [sum_comm]

omit [DecidableEq a] [DecidableEq r] in
theorem wires_query {B : r → Matrix (n × k) (Slots m n × a) ℂ} (V : Mat n) (X : Mat a) :
    wires (fun i => addSlot (B i)) V X =
      (V ⊗ₖ (1:Mat k)) * wires B V X * (V ⊗ₖ (1:Mat k))ᴴ := by
  simp only [wires,output_query,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

omit [DecidableEq a] [DecidableEq h] [DecidableEq n] [Fintype h] in
theorem wires_origin (T : Matrix h a ℂ) (V : Mat n) (X : Mat a) :
    wires (fun _ : Unit => origin n T) V X = T*X*Tᴴ := by simp [wires,origin_output]

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
