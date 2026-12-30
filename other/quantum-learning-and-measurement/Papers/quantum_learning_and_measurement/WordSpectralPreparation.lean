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

public import Papers.quantum_learning_and_measurement.WordSpectralCenter
public import Papers.quantum_learning_and_measurement.UnitaryPureSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Turning a label distribution into a coherent parallel input
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory Real
variable {d n : Type} [Fintype n] [Fintype d]
  {Q T U V : Mat n} {p : d → ℝ} {x : d → n}

/-- `preparation` is given by `Matrix.of fun i k => (√(p k) : ℂ) * Q i (x k)`. -/
def preparation (Q : Mat n) (p : d → ℝ) (x : d → n) : Matrix n d ℂ :=
  Matrix.of fun i k => (√(p k) : ℂ) * Q i (x k)

theorem expectation (hp : ∀ k, 0 ≤ p k) :
    ((preparation Q p x)ᴴ * (T * preparation Q p x)).trace =
      ∑ k, (p k : ℂ) * (Qᴴ * T * Q) (x k) (x k) := by
  rw [Matrix.mul_assoc Qᴴ]
  apply Finset.sum_congr rfl
  intro k _
  rw [diag_apply,Matrix.mul_apply,Matrix.mul_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [preparation,conjTranspose_apply,of_apply,star_mul,Complex.star_def,
    Complex.conj_ofReal,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : ((√(p k) : ℂ))^2 = (p k : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hp k)
  calc
    _ = ((√(p k) : ℂ))^2 * (conj (Q i (x k)) * (T i j * Q j (x k))) := by ring
    _ = _ := by rw [he]

theorem preparation_trace [DecidableEq n] (hq : Qᴴ * Q = 1) (hp : ∀ k, 0 ≤ p k)
    (ho : ∑ k, p k = 1) : (preparation Q p x * (preparation Q p x)ᴴ).trace = 1 := by
  have h := expectation (Q:=Q) (x:=x) (T:=1) hp
  simp only [Matrix.one_mul,hq,Matrix.one_apply_eq,mul_one,
    ← Complex.ofReal_sum,ho,Complex.ofReal_one] at h
  rwa [trace_mul_comm]

theorem sensor_inner (hp : ∀ k, 0 ≤ p k) :
    ⟪pureKet (preparation Q p x) U,pureKet (preparation Q p x) V⟫_ℂ =
      ∑ k, (p k : ℂ) * (Qᴴ * (Uᴴ * V) * Q) (x k) (x k) := by
  rw [pureKet,pureKet,pureVec_inner,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ,expectation hp]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
