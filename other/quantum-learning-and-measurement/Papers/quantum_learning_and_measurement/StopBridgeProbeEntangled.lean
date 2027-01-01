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

public import Papers.quantum_learning_and_measurement.StopBridgeProbeNorm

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

open Matrix UnitaryMemory
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open QuantumLearning.Block.Lower (traceNorm)
open QuantumLearning.Reset.Testing (Diamond.pure_norm)
namespace Probe
variable {x y : D → ℂ} {δ : ℝ}

variable {p : D → ℝ}
/-- Fields of `Distribution` for the companion construction: `pos`, `total`. -/
structure Distribution (p : D → ℝ) : Prop where
  /-- `Distribution.pos` has type `∀ j, 0 ≤ p j`. -/
  pos : ∀ j, 0 ≤ p j
  /-- `Distribution.total` has type `∑ j, p j = 1`. -/
  total : ∑ j, p j = 1

/-- `purify` is given by `if j.1 = j.2 then u j.1 * (√(p j.1) : ℂ) else 0`. -/
def purify (p : D → ℝ) (u : D → ℂ) (j : D × D) :=
  if j.1 = j.2 then u j.1 * (√(p j.1) : ℂ) else 0

/-- `pair` is given by `purify p (fun _ => 1)`. -/
def pair (p : D → ℝ) := purify p (fun _ => 1)

theorem purify_dot (hp : Distribution p) (u v : D → ℂ) :
    star (purify p u) ⬝ᵥ purify p v = ∑ j, (p j : ℂ) * conj (u j) * v j := by
  simp only [dotProduct,Fintype.sum_prod_type,purify,Pi.star_apply,Complex.star_def,
    apply_ite (starRingEnd ℂ),map_zero,map_mul,Complex.conj_ofReal,
    ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  refine sum_congr rfl fun j _ => ?_
  have he : (√(p j) : ℂ)^2 = p j := by rw [← Complex.ofReal_pow,sq_sqrt (hp.pos j)]
  linear_combination (conj (u j) * v j) * he

theorem purify_unit (hp : Distribution p) (u : D → ℂ) (hu : ∀ j, ‖u j‖ = 1) :
    unit (purify p u) := by
  rw [unit,purify_dot hp]
  simp only [mul_assoc,Complex.conj_mul',hu,Complex.ofReal_one,one_pow,mul_one,
    ← Complex.ofReal_sum,hp.total]

theorem pair_unit (hp : Distribution p) : unit (pair p) :=
  purify_unit hp _ (fun _ => norm_one)

theorem pair_dot (hp : Distribution p) (u : D → ℂ) :
    star (pair p) ⬝ᵥ purify p u = ∑ j, (p j : ℂ) * u j := by
  simp only [pair,purify_dot hp,map_one,mul_one]

theorem amplified (p : D → ℝ) (u : D → ℂ) :
    echoAmplified (choiOp (Matrix.diagonal u)) (ket (pair p)) = ket (purify p u) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [echoAmplified,Matrix.of_apply,choiOp,choiKet,ket,vecMulVec_apply,
    diagonal_apply,Pi.star_apply,apply_ite star,star_zero,ite_mul,zero_mul,mul_ite,mul_zero,
    pair,purify,one_mul]
  by_cases h : i = j <;> by_cases e : k = l <;>
    simp [h,e,mul_left_comm,mul_comm,mul_assoc]

theorem amplified_one (p : D → ℝ) :
    echoAmplified (choiOp (1:Mat D)) (ket (pair p)) = ket (pair p) := by
  simpa only [diagonal_one,pair] using amplified p (fun _ => 1)

theorem bound (hp : Distribution p) (u : D → ℂ) (hu : ∀ j, ‖u j‖ = 1)
    (hc : 1 - ‖∑ j, (p j : ℂ) * u j‖ ^ 2 = δ ^ 2) :
    δ ≤ echoHalfDiamond (choiOp (Matrix.diagonal u)) (choiOp 1) := by
  have hi : traceNorm (ket (pair p)) ≤ 1 := (QuantumLearning.Reset.Testing.Diamond.pure_norm _
      (pair_unit hp).trace).le
  have hh := echoHalfDiamond_bound (choiOp (Matrix.diagonal u)) (choiOp 1) hi
  rw [amplified,amplified_one] at hh
  refine (distance_lower (purify_unit hp u hu) (pair_unit hp) ?_).trans hh
  rw [star_dotProduct,norm_star,pair_dot hp,hc]

end Probe
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
