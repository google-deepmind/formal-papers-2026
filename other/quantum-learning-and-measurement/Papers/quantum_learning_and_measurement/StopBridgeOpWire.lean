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

public import Papers.quantum_learning_and_measurement.StopBridgeEncoding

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

/-- `Normal` is given by `∀ x : Ket a, ‖x‖ = 1 → NormalFamily (fun w => channelSlice (B w) x)`. -/
def Normal (B : r → Matrix h (Slots m n × a) ℂ) : Prop :=
  ∀ x : Ket a, ‖x‖ = 1 → NormalFamily (fun w => channelSlice (B w) x)

/-- `wires` is given by `∑ i, channelOutput (B i) V * X * (channelOutput (B i) V)ᴴ`. -/
def wires (B : r → Matrix h (Slots m n × a) ℂ) (V : Mat n) (X : Mat a) :=
  ∑ i, channelOutput (B i) V * X * (channelOutput (B i) V)ᴴ

/-- `origin` is given by `Matrix.of fun i w => T i w.2`. -/
def origin (n : Type) (T : Matrix h a ℂ) : Matrix h (Slots 0 n × a) ℂ :=
  Matrix.of fun i w => T i w.2

omit [DecidableEq n] [Fintype h] [DecidableEq h] [Fintype a] [DecidableEq a] in
theorem origin_output (T : Matrix h a ℂ) (V : Mat n) : channelOutput (origin n T) V = T := by
  ext i j
  simp [channelOutput,origin,productKet]

omit [DecidableEq h] in
theorem Normal.origin (n : Type) [Fintype n] [DecidableEq n]
    {T : Matrix h a ℂ} (ht : Tᴴ * T = 1) :
    Normal (fun _ : Unit => Operations.origin n T) := by
  intro x hx C _
  have hh := act_inner T T x x
  rw [ht,Matrix.one_mulVec,← dotProduct_comm x.ofLp,
    ← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K x,hx] at hh
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hh
  simpa [act,channelSlice,Operations.origin,Matrix.trace,Matrix.mul_apply,tensor,
    Matrix.mulVec,dotProduct,Complex.star_def] using hh

omit [Fintype n] [DecidableEq n] [DecidableEq a] [DecidableEq h] [Fintype b] [DecidableEq b] in
theorem slice_post (Q : Matrix b h ℂ) (B : Matrix h (Slots m n × a) ℂ) (x : Ket a) :
    channelSlice (Q*B) x = Q * channelSlice B x := by
  ext i j
  simp only [channelSlice,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

omit [DecidableEq n] [Fintype a] [DecidableEq a] [DecidableEq h] [Fintype b] [DecidableEq b] in
theorem output_post (Q : Matrix b h ℂ) (B : Matrix h (Slots m n × a) ℂ) (V : Mat n) :
    channelOutput (Q*B) V = Q * channelOutput B V := by
  ext i j
  simp only [channelOutput,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

/-- `addSlot` is given by `Matrix.of fun i w => if (w.1 0).1 = i.1 then B ((w.1 0).2,i.2)
(Fin.tail w.1,w.2) else 0`. -/
def addSlot (B : Matrix (n × k) (Slots m n × a) ℂ) :
    Matrix (n × k) (Slots (m+1) n × a) ℂ :=
  Matrix.of fun i w => if (w.1 0).1 = i.1 then B ((w.1 0).2,i.2) (Fin.tail w.1,w.2) else 0

omit [Fintype n] [DecidableEq a] [Fintype k] [DecidableEq k] in
theorem slice_query (B : Matrix (n × k) (Slots m n × a) ℂ) (x : Ket a) :
    channelSlice (addSlot B) x = pureWire (channelSlice B x) := by
  ext ⟨i,j⟩ w
  by_cases he : (w 0).1 = i <;> simp [channelSlice,addSlot,pureWire,he]

omit [Fintype a] [DecidableEq a] in
theorem output_query (B : Matrix (n × k) (Slots m n × a) ℂ) (V : Mat n) :
    channelOutput (addSlot B) V = (V ⊗ₖ (1:Mat k)) * channelOutput B V := by
  ext i x
  let W := Matrix.of fun y z => B y (z,x)
  exact congrFun (pureWire_product W V) i

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
