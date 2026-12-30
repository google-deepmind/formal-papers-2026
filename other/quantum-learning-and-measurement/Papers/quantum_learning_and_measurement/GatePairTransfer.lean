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

public import Papers.quantum_learning_and_measurement.GatePairWire

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choi operators for the two outcomes of a stage

Slicing the output by an environment basis gives Kraus operators.
We establish their exact normalization on all input channels and
their action on the two unitary assignments separately.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {n q r t : Type} [Fintype n] [DecidableEq n] [Fintype r] [Fintype t]

/-- `side` is given by `if b then Sum.inr else Sum.inl`. -/
def side (b : Bool) : Bool → Bool ⊕ Bool := if b then Sum.inr else Sum.inl

/-- `slice` is given by `J.submatrix (fun i => (side b i,η)) id`. -/
def slice (J : Matrix ((Bool ⊕ Bool) × q) t ℂ) (b : Bool) (η : q) :
    Matrix Bool t ℂ := J.submatrix (fun i => (side b i,η)) id

omit [Fintype t] in
theorem partition [Fintype q] (J : Matrix ((Bool ⊕ Bool) × q) t ℂ) :
    (∑ η, (slice J false η)ᴴ * slice J false η) +
      (∑ η, (slice J true η)ᴴ * slice J true η) = Jᴴ * J := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type_right, Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  rfl

theorem slice_act {J : Matrix ((Bool ⊕ Bool) × q) t ℂ} {x : Ket t}
    {y z : Ket Bool} {v : Ket q} {c : ℂ}
    (h : act J x = c • tensorKet (join y z) v) (b : Bool) (η : q) :
    act (slice J b η) x = (c * v η) • (if b then z else y) := by
  ext i
  have he := congrArg (fun u : Ket ((Bool ⊕ Bool) × q) => u (side b i,η)) h
  change act J x (side b i,η) = _
  rw [he]
  cases b <;> simp [tensorKet,join,side] <;> ring

omit [Fintype r] in
theorem iso_pre {q d : Type} [Fintype d] [DecidableEq d] [Fintype q]
    {A : Matrix q d ℂ} (h : Aᴴ * A = 1) (W : Matrix d r ℂ) :
    (A * W)ᴴ * (A * W) = Wᴴ * W := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, h, Matrix.one_mul]

namespace Stage

/-- `transfer` is given by `(M.split ⊗ₖ (1 : Mat (Waste n))) * (M.decode * wire e (M.encode *
W))`. -/
def transfer (M : Stage n) (e : t ≃ (n × n) × r) (W : Matrix Bool r ℂ) :
    Matrix ((Bool ⊕ Bool) × Waste n) t ℂ :=
  (M.split ⊗ₖ (1 : Mat (Waste n))) * (M.decode * wire e (M.encode * W))

theorem transfer_mass {e : t ≃ (n × n) × r} {Y : Mat t} {C : Mat (n × n)} {X : Mat r}
    (M : Stage n) (W : Matrix Bool r ℂ) (he : ProductAt e C X Y) (hc : Channel C) :
    ((M.transfer e W)ᴴ * M.transfer e W * Y).trace = (Wᴴ * W * X).trace := by
  have h : (M.split ⊗ₖ (1 : Mat (Waste n)))ᴴ * (M.split ⊗ₖ (1 : Mat (Waste n))) = 1 := by
    rw [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,
      M.label_iso, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [transfer,iso_pre h,iso_pre M.output_iso,wire_mass _ he hc,iso_pre M.input_iso]

omit [Fintype r] [Fintype t] in
theorem transfer_zero (M : Stage n) (e : t ≃ (n × n) × r) (W : Matrix Bool r ℂ)
    (b : Bool) (hb : M.split = if b then endNow else goOn) (η : Waste n) :
    slice (M.transfer e W) b η = 0 := by
  ext i j
  cases b <;>
    simp [slice,side,transfer,hb,goOn,endNow,Matrix.mul_apply,Fintype.sum_prod_type]

theorem tensor_split (M : Stage n) (z : Ket Bool) (v : Ket (Waste n)) :
    act (M.split ⊗ₖ (1 : Mat (Waste n))) (tensorKet z v) =
      tensorKet (act M.split z) v := by
  ext ⟨i,j⟩
  simp [act,tensorKet,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.one_apply]
  ring

theorem transfer_act (M : Stage n) {e : t ≃ (n × n) × r} {W : Matrix Bool r ℂ}
    {A : Mat n} {x : Ket r} {y : Ket t} {u z : Ket Bool} {v : Ket (Waste n)} {c : ℂ}
    (hy : ∀ a i, y (e.symm (a, i)) = A a.1 a.2 * x i)
    (hw : act W x = c • u) (hr : M.run A u = tensorKet z v) :
    act (M.transfer e W) y = c • tensorKet (act M.split z) v := by
  rw [transfer,act_mul,act_mul,wire_act _ _ A x _ hy,act_mul,hw,
    act_scale,act_scale,act_scale,act_scale]
  unfold run extended at hr
  rw [hr,M.tensor_split]

end Stage

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
