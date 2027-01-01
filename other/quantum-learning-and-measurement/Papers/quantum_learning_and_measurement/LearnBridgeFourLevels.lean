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

public import Papers.quantum_learning_and_measurement.LearnBridgePilot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Four levels with a selectable relative phase and two parity channels
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open InnerProductSpace

namespace Readout

variable {G : ℝ} {P Q : Spectrum ι M}
  {α : Type} [Fintype α] [DecidableEq α]
open QuantumLearning.Stationary.Wick.Path

/-- Fields of `Phase` for four levels with a selectable relative phase and two parity channels:
`z`, `unit`. -/
structure Phase where
  /-- `Phase.z` has type `ℂ`. -/
  z : ℂ
  /-- `Phase.unit` has type `‖z‖ = 1`. -/
  unit : ‖z‖ = 1

namespace Phase

/-- `opposite` has type `Phase` in four levels with a selectable relative phase and two parity
channels. -/
def opposite (p : Phase) : Phase := ⟨-p.z,by rw [norm_neg,p.unit]⟩
/-- `direct` is given by `⟨1,norm_one⟩`. -/
def direct : Phase := ⟨1,norm_one⟩
/-- `quadrature` has type `Phase` in four levels with a selectable relative phase and two parity
channels. -/
def quadrature : Phase := ⟨-Complex.I,by rw [norm_neg,Complex.norm_I]⟩
/-- `select` is given by `if b then p.z else 1`. -/
def select (p : Phase) (b : Bool) := if b then p.z else 1

theorem select_norm (p : Phase) (b : Bool) : ‖p.select b‖ = 1 := by
  cases b <;> simp [select,p.unit]

theorem conj_unit (p : Phase) : conj p.z * p.z = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,p.unit]
  norm_num

end Phase

namespace Budget
variable (A : Budget ι G) (u v : Path ι) (P : Spectrum ι M) (p : Phase) (odd : Bool)

/-- `choose` is given by `if a then v else u`. -/
def choose (a : Bool) := if a then v else u

/-- `four` in four levels with a selectable relative phase and two parity channels. -/
def four : Setup ι (Bool × Bool) G where
  profile j := (choose u v j.1).flip j.2
  strength := A.strength
  nonneg := A.nonneg
  total := A.total
  prepare _ := 1/2
  detect j := conj (p.select j.1) * parity odd j.2 / 2
  prepared := by norm_num [Fintype.sum_prod_type,Fintype.sum_bool]
  detected := by norm_num [Fintype.sum_prod_type,Fintype.sum_bool,p.select_norm,parity_norm]

theorem four_weight (a j : Bool) :
    (A.four u v p odd).weight (a,j) = p.select a * parity odd j / 4 := by
  change (1/2 : ℂ) * conj (conj (p.select a) * parity odd j / 2) = _
  rw [map_div₀,map_mul,starRingEnd_self_apply,parity_conj,map_ofNat]
  ring

theorem four_pair (a b : Bool) :
    (∑ j, ∑ k, conj ((A.four u v p odd).weight (a,j)) * (A.four u v p odd).weight (b,k) *
      ((choose u v a).flip j).visibility ((choose u v b).flip k) P A.strength) =
    conj (p.select a) * p.select b * (choose u v a).contrast (choose u v b) P A.strength odd / 4 :=
        by
  simp only [A.four_weight,map_div₀,map_mul,parity_conj,map_ofNat,contrast,sum_div,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem four_formula :
    ((A.four u v p odd).probability P : ℂ) =
      ∑ a, ∑ b, conj (p.select a) * p.select b *
        (choose u v a).contrast (choose u v b) P A.strength odd / 4 := by
  rw [Setup.probability_formula]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => A.four_pair u v P p odd a b


end Budget
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
