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

public import Papers.quantum_learning_and_measurement.GatePairCircuit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Linear transfer for adjoining a fresh channel

The old Choi index is r, the new index is t. The bijection e locates
the new slot and the old tensor coordinates. The output index of the
new slot is first in its local Choi basis. This proof of normalization
uses trace preservation, with no assumption of a unitary input.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {n q r t : Type} [Fintype n] [DecidableEq n] [Fintype r] [Fintype t]

/-- `wire` is given by `Matrix.of fun x s => if (e s).1.1 = x.1 then W ((e s).1.2,x.2) (e s).2
else 0`. -/
def wire (e : t ≃ (n × n) × r) (W : Matrix (n × q) r ℂ) :
    Matrix (n × q) t ℂ := Matrix.of fun x s =>
  if (e s).1.1 = x.1 then W ((e s).1.2,x.2) (e s).2 else 0

theorem wire_sum (e : t ≃ (n × n) × r) (W : Matrix (n × q) r ℂ) (x : n × q)
    (g : t → ℂ) :
    ∑ s, wire e W x s * g s = ∑ a, ∑ s, W (a,x.2) s * g (e.symm ((x.1,a),s)) := by
  rw [← e.symm.sum_comp (fun s => wire e W x s * g s),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [wire, Matrix.of_apply, Equiv.apply_symm_apply, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']

theorem wire_sum_star (e : t ≃ (n × n) × r) (W : Matrix (n × q) r ℂ) (x : n × q)
    (g : t → ℂ) :
    ∑ s, g s * (wire e W)ᴴ s x =
      ∑ a, ∑ s, g (e.symm ((x.1,a),s)) * Wᴴ s (a,x.2) := by
  simpa only [star_sum,star_mul,star_star,conjTranspose_apply] using
    congrArg star (wire_sum e W x (fun s => star (g s)))

theorem wire_act [Fintype q] [DecidableEq q] (e : t ≃ (n × n) × r)
    (W : Matrix (n × q) r ℂ) (A : Mat n) (x : Ket r) (y : Ket t)
    (hy : ∀ a i, y (e.symm (a, i)) = A a.1 a.2 * x i) :
    act (wire e W) y = act (A ⊗ₖ (1 : Mat q)) (act W x) := by
  ext ⟨i,j⟩
  simp only [act,WithLp.ofLp_toLp,Matrix.mulVec_apply,dotProduct,Matrix.row_apply]
  rw [wire_sum]
  simp [hy,Fintype.sum_prod_type,Matrix.one_apply,Finset.mul_sum,mul_left_comm]

variable {e : t ≃ (n × n) × r} {Y : Mat t} {C : Mat (n × n)} {X : Mat r}

/-- A product input in the coordinates chosen by e. -/
def ProductAt (e : t ≃ (n × n) × r) (C : Mat (n × n)) (X : Mat r) (Y : Mat t) : Prop :=
  ∀ a b i j, Y (e.symm (a,i)) (e.symm (b,j)) = C a b * X i j

theorem wire_contract (W : Matrix (n × q) r ℂ) (he : ProductAt e C X Y) (hc : Channel C)
    (a : n) (j : q) (s : r) :
    ∑ i, (wire e W * Y) (i,j) (e.symm ((i,a),s)) = (W * X) (a,j) s := by
  simp only [Matrix.mul_apply, wire_sum, he _ _ _ _]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b, ∑ u, W (b,j) u * (traceOut C b a * X u s) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      simp only [traceOut,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
    _ = _ := by simp [hc.2,Matrix.one_apply,Finset.sum_ite_irrel]

theorem wire_mass [Fintype q] (W : Matrix (n × q) r ℂ) (he : ProductAt e C X Y)
    (hc : Channel C) :
    ((wire e W)ᴴ * wire e W * Y).trace = (Wᴴ * W * X).trace := by
  rw [← Matrix.trace_mul_cycle (wire e W) Y, ← Matrix.trace_mul_cycle W X]
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs =>
    arg 2
    ext i
    rw [Matrix.mul_apply,wire_sum_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  rw [← Finset.sum_mul,wire_contract W he hc]

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
