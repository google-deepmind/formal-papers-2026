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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsAverage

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

/-- `entropy` is given by `averaged q (deviceLoss L.output v α)`. -/
def entropy (L : Run D Y) (q : X → ℝ) (v : X → Col D) (α : ℝ) :=
  averaged q (deviceLoss L.output v α)

omit [Fintype X] in
theorem Valid.measurable (h : Valid L) (v : X → Col D) (α : ℝ) (x : X) :
    Measurable (deviceLoss L.output v α x) := by
  unfold deviceLoss
  simp only [h.pure]
  refine Average.divergence_measurable ?_ ?_
  · exact fun _ => measurable_const
  intro y
  have hc : Continuous (fun t : ℝ => circle (α*t)) :=
    circle_continuous.comp (continuous_const.mul continuous_id)
  exact (((polynomial_response h.words v x y).continuous.comp hc).norm.pow 2).measurable

omit [Fintype X] in
theorem chain (h : Valid L) (hg : ∀ y, Valid (G y)) (hv : ∀ x, weight (v x) = 1)
    (α : ℝ) (x : X) (t : ℝ) :
    deviceLoss (thenDo L G).output v α x t =
      deviceLoss L.output v α x t +
      ∑ y, ENNReal.ofReal (L.target y) * deviceLoss (G y).output v α x t := by
  let J := choiOp (turn (v x) (circle (α*t)))
  have hh : Channel J := unitary_channel _ (unitary (hv _) (circle_norm _))
  exact Transcript.chain h.target (h.law J hh) (fun y => (hg y).target)
    (fun y => (hg y).law J hh)

theorem entropy_chain (h : Valid L) (hg : ∀ y, Valid (G y)) (hv : ∀ x, weight (v x) = 1)
    (q : X → ℝ) (α : ℝ) :
    (thenDo L G).entropy q v α = L.entropy q v α +
      ∑ y, ENNReal.ofReal (L.target y) * (G y).entropy q v α := by
  have he := funext fun x => funext fun t => chain h hg hv α x t
  rw [entropy,he,averaged.add (h.measurable v α),
    averaged.weighted (fun y => (hg y).measurable v α)]
  rfl

theorem entropy_add (h : Valid L) (hg : ∀ y, Valid (G y)) (hv : ∀ x, weight (v x) = 1)
    (hk : 0 ≤ k) (hh : L.entropy q v α ≤ ENNReal.ofReal (k * L.cost))
    (hj : ∀ y, (G y).entropy q v α ≤ ENNReal.ofReal (k * (G y).cost)) :
    (thenDo L G).entropy q v α ≤ ENNReal.ofReal (k*(thenDo L G).cost) := by
  rw [entropy_chain h hg hv,cost_add L hg,mul_add,ENNReal.ofReal_add
    (mul_nonneg hk h.cost_nonneg)
    (mul_nonneg hk (sum_nonneg fun y _ => mul_nonneg (h.target.pos y) (hg y).cost_nonneg))]
  exact add_le_add hh (averaged.rate_sum hk h.target.pos (fun y => (hg y).cost_nonneg) hj)

end Run
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
