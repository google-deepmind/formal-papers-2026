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

public import Papers.quantum_learning_and_measurement.StopBridgePair
public import Papers.quantum_learning_and_measurement.StopHullExamples

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


open StopTail StopHull

theorem Block.payoff_objective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Block E) (child : Fin b.count → Layout E) (v : E) (A B : ℕ → ℝ)
    (ha : ∀ i ≤ b.count, b.total v i = A i)
    (hb : ∀ i : Fin b.count, (child i).value v = B (i + 1)) (q : ℕ → ℝ) :
    b.payoff child v q = StopHull.objective b.count A B q := by
  rw [Block.payoff, StopHull.objective, ← Fin.sum_univ_eq_sum_range]
  refine congrArg₂ (· + ·) (congrArg (· ^ 2) ?_) (sum_congr rfl fun i _ => by rw [hb i])
  unfold StopHull.response
  refine sum_congr rfl fun i hi => ?_
  rw [StopHull.width, StopHull.width, ha i (mem_range.mp hi).le, ha (i + 1) (mem_range.mp hi)]

namespace Repeat

/-- `grid124` in the companion construction. -/
def grid124 : Grid 3 where
  b i := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 4
  origin := rfl
  step := by intro i hi; interval_cases i <;> decide

/-- `first124` in the companion construction. -/
abbrev first124 := block grid124 (by decide)

/-- `rest124` has type `Layout ℝ` in the companion construction. -/
def rest124 (i : Fin 3) : Layout ℝ :=
  if i.val = 0 then pair 2 4 (by decide) (by decide) else
    if i.val = 1 then pair 1 4 (by decide) (by decide) else pair 1 2 (by decide) (by decide)

/-- `layout124` is given by `Layout.node first124 rest124`. -/
def layout124 := Layout.node first124 rest124

/-- `law124` is given by `↑(lookup i ([(3,196/1369),(2,480/1369),(1,693/1369)] : Atoms ℚ))`. -/
def law124 (i : ℕ) : ℝ :=
  ↑(lookup i ([(3,196/1369),(2,480/1369),(1,693/1369)] : Atoms ℚ))

theorem law124_values :
    law124 0 = 693 / 1369 ∧ law124 1 = 480 / 1369 ∧ law124 2 = 196 / 1369 := by
  norm_num [law124,lookup]

theorem continuation124 :
    (rest124 0).value 1 = 22 ∧ (rest124 1).value 1 = 37 / 2 ∧ (rest124 2).value 1 = 11 / 2 := by
  norm_num [rest124, pair_value, twoValue]

theorem edge124 :
    ((rest124 0).value 1 - (rest124 1).value 1) / (2 - 1) = 7 / 2 ∧
    ((rest124 1).value 1 - (rest124 2).value 1) / (4 - 2) = 13 / 2 := by
  norm_num [continuation124.1,continuation124.2.1,continuation124.2.2]

theorem objective124 (q : ℕ → ℝ) :
    first124.payoff rest124 1 q = StopHull.objective 3 (embed exA) (embed exB) q := by
  apply Block.payoff_objective first124 rest124 1 (embed exA) (embed exB)
  · intro i hi
    change i ≤ 3 at hi
    rw [total]
    interval_cases i <;> norm_num [grid124,embed,exA]
  · intro i
    change Fin 3 at i
    fin_cases i <;> norm_num [embed,exB,rest124,pair_value,twoValue]

theorem gain124 : first124.payoff rest124 1 law124 = 905 / 37 := by
  rw [objective124]
  refine sample_optimal.exact_value.trans ?_
  norm_num

theorem value124 : layout124.value 1 = 905 / 37 := by
  apply Block.evaluate first124 rest124 1 sample_optimal.feasible gain124
  intro q hq
  rw [objective124]
  refine (sample_optimal.upper q hq).trans_eq ?_
  norm_num

theorem physical124 :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Given first124 rest124 law124 P ∧ QubitTree layout124 P ∧ Physical layout124 P ∧
      StopFilter.information (observe 1 P) = 905 / 37 ∧
      ∀ (Z : Type) (_ : Fintype Z) (R : Z → ℝ → ℝ), Physical layout124 R →
        StopFilter.information (observe 1 R) ≤ 905 / 37 := by
  obtain ⟨Ω, f, P, ht, hp, he⟩ := first124.given_attain rest124 1
    (show IsLaw 3 law124 from sample_optimal.feasible)
  refine ⟨Ω, f, P, hp, ht, ht.physical, he.trans gain124, fun Z _ R hR => ?_⟩
  exact (hR.upper 1).2.2.trans_eq value124

/-- `declared` in the companion construction. -/
def declared : List ℕ → Layout ℝ
  | [] => .done
  | 0 :: l => declared l
  | (m + 1) :: l => fixed (m + 1) (Nat.succ_pos _) (declared l)

theorem declared_value (l : List ℕ) :
    (declared l).value 1 = (l.map fun m : ℕ => (m : ℝ)^2).sum := by
  induction l with
  | nil => simp [declared,Layout.value]
  | cons m _ ih =>
    cases m <;> simp [declared, fixed_value, ih]

theorem declared124 (l : List ℕ) (hl : l.Perm [1, 2, 4]) : (declared l).value 1 = 21 := by
  rw [declared_value,(hl.map (fun m : ℕ => (m : ℝ)^2)).sum_eq]
  norm_num

end Repeat
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
