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

public import Papers.quantum_learning_and_measurement.StopBridgeRunDefect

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
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
namespace Run
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open QuantumLearning.ProductTest.Law (wedge)
variable {b' : X → ℝ}

omit [Fintype D] in
theorem after_sum (L : Run D Y) (G : ∀ y, Run D (Z y))
    (q : X → ℝ) (v : X → Col D) (z : ℂ) (a : ℝ) (b : X → ℝ) :
    (thenDo L G).after q v z a b =
      ∑ y, (G y).after q v z (a * L.target y) (fun x => b x * L.alternative v z x y) := by
  simp only [after,target,alternative,thenDo,path,Fintype.sum_sigma,mul_assoc]
  conv_rhs => rw [sum_comm]
  simp only [Finset.mul_sum]

/-- `Controlled` is given by `∀ a b, 0 ≤ a → (∀ x, 0 ≤ b x) → L.after q v z a b ≤ before q a b + a
* (blockRate D S * L.cost * ‖z-1‖^2)`. -/
def Controlled (L : Run D Y) (q : X → ℝ) (v : X → Col D) (z : ℂ) (S : ℝ) :=
  ∀ a b, 0 ≤ a → (∀ x, 0 ≤ b x) →
    L.after q v z a b ≤ before q a b +
      a * (blockRate D S * L.cost * ‖z-1‖^2)

theorem Controlled.thenDo (hl : Controlled L q v z S) (hg : ∀ y, Controlled (G y) q v z S)
    (h : Valid L) (hu : ∀ y, Valid (G y)) (hv : ∀ x, weight (v x) = 1) (hz : ‖z‖ = 1) :
    Controlled (Run.thenDo L G) q v z S := by
  intro a b ha hb
  rw [after_sum]
  refine le_trans (sum_le_sum fun y _ => hg y _ _ (mul_nonneg ha (h.target.pos y))
    (fun x => mul_nonneg (hb x) ((h.alternative hv hz x).pos y))) ?_
  rw [sum_add_distrib,before_sum,cost_add L hu]
  refine (add_le_add (hl _ _ ha hb) le_rfl).trans_eq ?_
  have he (y : Y) : a * L.target y * (blockRate D S * (G y).cost * ‖z-1‖^2) =
      a * blockRate D S * ‖z-1‖^2 * (L.target y * (G y).cost) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  ring

theorem Controlled.bound (hl : Controlled L q v z S) :
    ∑ x, q x * defect L.target (L.alternative v z x) ≤ blockRate D S * L.cost * ‖z-1‖^2 := by
  have hh := hl 1 (fun _ => 1) zero_le_one (fun _ => zero_le_one)
  simpa only [defect,after,before,one_mul,QuantumLearning.ProductTest.Law.wedge_self,
    mul_zero,sum_const_zero,zero_add] using hh

end Run
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
