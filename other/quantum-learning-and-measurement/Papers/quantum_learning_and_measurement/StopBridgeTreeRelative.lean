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

public import Papers.quantum_learning_and_measurement.StopBridgeWeightedAverage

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
variable {F : Flow D B Y} {S' : ℝ} {fresh : Bool} {cap : ℕ}
open Average
variable {f₀ : Y → ℂ} {g₀ : X → Y → ℂ → ℂ} {α K : ℝ}

/-- `response` is given by `f (turn (v x) z) y`. -/
def response (f : Mat D → Y → ℂ) (v : X → Col D) (x : X) (y : Y) (z : ℂ) :=
  f (turn (v x) z) y

/-- `loss` is given by `actualCost f (turn (v x) (circle (α*t)))`. -/
def loss (f : Mat D → Y → ℂ) (v : X → Col D) (α : ℝ) (x : X) (t : ℝ) :=
  actualCost f (turn (v x) (circle (α*t)))

/-- `rate` is given by `1800 * blockRate D S * α^2`. -/
def rate (D : Type) [Fintype D] (S α : ℝ) := 1800 * blockRate D S * α^2

theorem rate_nonneg (D : Type) [Fintype D] (hs : 0 ≤ S) (α : ℝ) : 0 ≤ rate D S α :=
  mul_nonneg (mul_nonneg (by norm_num) (blockRate_nonneg D hs)) (sq_nonneg _)

omit [DecidableEq D] in
theorem rate_eq (D : Type) [Fintype D] (S α : ℝ) :
    rate D S α = 5400 * exp 1 * α^2 * (1+S/dim D) / dim D := by
  rw [rate,blockRate]
  ring

omit [Fintype X] [Fintype Y] in
theorem polynomial_response {f : Mat D → Y → ℂ} (h : Expansion f N) (v : X → Col D)
    (x : X) (y : Y) : Differentiable ℂ (response f v x y) :=
  (h y).analytic _ (turn_analytic (v x))

namespace Tree
variable [Nonempty D]

theorem relative (h : Tree D cap true S F) (hv : TwoDesign q v) (ha : 0 < α) (a : Col B) :
    averaged q (loss (fun V => F.run V a) v α) ≤ ENNReal.ofReal (rate D S α * F.cost a) := by
  let f := fun V => F.run V a
  have hp : 0 ≤ blockRate D S * F.cost a :=
    mul_nonneg (blockRate_nonneg D h.nonneg) (F.cost_nonneg _)
  rw [rate,show 1800 * blockRate D S * α^2 * F.cost a =
    1800 * (blockRate D S * F.cost a) * α^2 by ring]
  refine weighted_average (g₀:=response f v) (f₀:=f 1) hv.nonneg hp ha
    (polynomial_response (h.words a) v) (fun x y => by rw [response,turn_one]) ?_
  intro z hz
  have hh := h.amplitude hv hz a
  exact hh.trans_eq (by rw [blockRate];ring)

theorem averaged_loss (h : Tree D cap true S F) (hv : TwoDesign q v) (ha : 0 < α) (a : Col B) :
    (∑ x, ENNReal.ofReal (q x) * ∫⁻ t in Set.Icc (3:ℝ) 4,
      divergence (squareLaw (F.run 1 a))
        (squareLaw (F.run (turn (v x) (circle (α*t))) a))) ≤
      ENNReal.ofReal (5400 * exp 1 * α^2 * (F.cost a / dim D) * (1+S/dim D)) :=
  (h.relative hv ha a).trans_eq (congrArg ENNReal.ofReal (by rw [rate_eq];ring))

end Tree
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
