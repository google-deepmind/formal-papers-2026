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

public import Papers.quantum_learning_and_measurement.LearnBridgeBandWeight

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# True group mass bound from the integrated moment constraint
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}

open Spectrum

/-- Fields of `Moment` for true group mass bound from the integrated moment constraint:
`integrable`, `bound`. -/
structure Moment (P : Spectrum ι M) (s : ℝ) : Prop where
  /-- `Moment.integrable` has type `Integrable (profile s) P.ν`. -/
  integrable : Integrable (profile s) P.ν
  /-- `Moment.bound` has type `(∫ w, profile s w ∂P.ν) ≤ M`. -/
  bound : (∫ w, profile s w ∂P.ν) ≤ M

/-- `Grouped` is given by `∀ j, ∑ n ∈ shell j, P.both n ≤ C / (size j)^σ`. -/
def Grouped (P : Spectrum ι M) (σ C : ℝ) : Prop :=
  ∀ j, ∑ n ∈ shell j, P.both n ≤ C / (size j)^σ

theorem Moment.mass (h : Moment P s) (hs : 0 < s) (j : ℕ) :
    ∑ n ∈ shell j, P.power n ≤ 16*M / (size j)^(order s) := by
  have hp := size_pos j
  let α := 16 / (size j)^(order s)
  unfold power
  rw [← integral_finsetSum _ fun i _ => P.weight_int i]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => P.weight_int i))
    (h.integrable.const_mul α) (shell_weight hs j)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h.bound (by unfold α; positivity : 0 ≤ α)).trans_eq
    (by unfold α; ring)

theorem Moment.group (h : Moment P s) (hs : 0 < s) : Grouped P (order s) (32*M) := by
  intro j
  simp only [both,sum_add_distrib,shell_reflect j P.power]
  exact (add_le_add (h.mass hs j) (h.mass hs j)).trans_eq (by ring)

theorem Grouped.power (h : Grouped P σ C) (j : ℕ) :
    ∑ n ∈ shell j, P.power n ≤ C / (size j)^σ :=
  (sum_le_sum (s := shell j) (fun n _ => le_add_of_nonneg_right
    (P.power_nonneg (-n)))).trans (h j)

theorem Grouped.point (h : Grouped P σ C) (hn : n ∈ shell j) :
    P.both n ≤ C / (size j)^σ :=
  (single_le_sum (f := P.both) (fun i _ => P.both_nonneg i) hn).trans (h j)


end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
