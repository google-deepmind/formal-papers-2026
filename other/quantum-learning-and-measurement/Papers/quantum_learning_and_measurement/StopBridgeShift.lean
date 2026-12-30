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

public import Papers.quantum_learning_and_measurement.StopBridgeUniformJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

variable [Nonempty D]

/-- `shift` is given by `if j = x then 1 else 0`. -/
def shift (x j : D) : ℕ := if j = x then 1 else 0

omit [Nonempty D] in
theorem shift_balanced : Balanced (shift (D:=D)) 1 := by
  intro j
  simp [shift]

omit [Fintype D] [Nonempty D] in
theorem shift_diag (x j : D) (z : ℂ) :
    gate (shift x) z j j = 1 + if j = x then z-1 else 0 := by
  by_cases h : j = x <;> simp [gate_values,shift,h]

namespace Uniform

/-- `response` is given by `(((Fintype.card D : ℂ) - 1 + z) / Fintype.card D)^n`. -/
def response (D : Type) [Fintype D] (n : ℕ) (z : ℂ) :=
  (((Fintype.card D : ℂ) - 1 + z) / Fintype.card D)^n

omit [Nonempty D] in
theorem overlap_gate (x : D) (z : ℂ) :
    star (vector D) ⬝ᵥ choiKet (gate (shift x) z) =
    ((Fintype.card D : ℂ) - 1 + z) / Fintype.card D := by
  simp only [dotProduct,vector,Pi.star_apply,Complex.star_def,map_inv₀,map_natCast,
    ← Finset.mul_sum,choiKet,Fintype.sum_prod_type]
  have hh (j : D) : (∑ k, gate (shift x) z j k) = gate (shift x) z j j := by
    simp [gate_values]
  simp only [hh,shift_diag,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_ite_eq',mem_univ,ite_true]
  ring

omit [Nonempty D] in
theorem gate_acceptance (x : D) (n : ℕ) (z : ℂ) :
    law (tester D n) (gate (shift x) z) true = ‖response D n z‖^2 := by
  rw [acceptance,overlap_gate,response,norm_pow]

omit [DecidableEq D] in
theorem response_one (D : Type) [Fintype D] [Nonempty D] (n : ℕ) :
    response D n 1 = 1 := by
  rw [response,sub_add_cancel,div_self card,one_pow]

theorem perfect (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (n : ℕ) :
    law (tester D n) 1 true = 1 ∧ law (tester D n) 1 false = 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty D)
  have ht := gate_acceptance x n 1
  rw [gate_one,response_one,norm_one,one_pow] at ht
  have htotal := normalized (joint D n) 1 (by simp)
  rw [Fintype.sum_bool,ht] at htotal
  exact ⟨ht,by linarith⟩

theorem gate_affinity (x : D) (n : ℕ) (z : ℂ) :
    affinity (law (tester D n) 1) (law (tester D n) (gate (shift x) z)) =
    ‖response D n z‖ := by
  rw [affinity,Fintype.sum_bool,(perfect D n).1,(perfect D n).2,gate_acceptance,
    sqrt_one,sqrt_zero,one_mul,zero_mul,add_zero,sqrt_sq (norm_nonneg _)]

end Uniform
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
