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

public import Papers.quantum_learning_and_measurement.StopBridgeSendOrder

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}

/-- `Complete` is given by `∑ i, (R i)ᴴ * R i = 1`. -/
def Complete (R : ∀ i, Matrix (L i) B ℂ) := ∑ i, (R i)ᴴ * R i = 1

theorem Complete.trace (h : Complete R') (P : Mat B) :
    ∑ i, (push (R' i) P).trace = P.trace := by
  have he (i : I) : (push (R' i) P).trace = ((R' i)ᴴ * R' i * P).trace := by
    rw [push,trace_mul_comm,Matrix.mul_assoc]
  simp only [he,← trace_sum,← Matrix.sum_mul,show ∑ i, (R' i)ᴴ * R' i = 1 from h,
    Matrix.one_mul]

theorem Complete.weight (h : Complete R') (a : Col B) :
    ∑ i, Certification.weight (R' i * a) = Certification.weight a := by
  have hh := h.trace (project a)
  simp only [push_pure,Finite.outer_trace,← Complex.ofReal_sum] at hh
  exact Complex.ofReal_injective hh

theorem Complete.potential (h : Complete R') (q : X → ℝ) (a : Col B) (b : X → Col B) :
    ∑ i, Cuts.potential q (R' i * a) (fun x => R' i * b x) = Cuts.potential q a b := by
  simp only [Cuts.potential,← Matrix.mul_sub]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← Finset.mul_sum,h.weight]

omit [DecidableEq B] [Fintype Y] in
theorem terminal_weights {M : Matrix Y B ℂ} (a : Col B) (y : Y) :
    (push M (project a) y y).re = ‖(M*a) y ()‖^2 := by
  rw [push_pure,project,Matrix.mul_apply,Fintype.sum_unique,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

theorem terminal_potential {M : Matrix Y B ℂ} (hm : Mᴴ * M = 1)
    (q : X → ℝ) (a : Col B) (b : X → Col B) :
    potential q (M*a) (fun x => M*b x) = potential q a b := by
  simp only [potential,← Matrix.mul_sub,weight_isometry hm]

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
