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

public import Papers.quantum_learning_and_measurement.StopBridgeTimelineLayout

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
/-- `signal` is given by `∑ j ∈ range n, (a (k+j)).width v * Real.sqrt (reach D q j)`. -/
def signal (a : ℕ → Gate E) (k n : ℕ) (v : E) (D : Finset ℕ) (q : ℕ → ℝ) :=
  ∑ j ∈ range n, (a (k+j)).width v * Real.sqrt (reach D q j)

/-- `payoff` is given by `signal a k n v D q ^ 2 + ∑ i ∈ D, q i * R i`. -/
def payoff (a : ℕ → Gate E) (k n : ℕ) (v : E) (D : Finset ℕ)
    (R : ℕ → ℝ) (q : ℕ → ℝ) :=
  signal a k n v D q ^ 2 + ∑ i ∈ D, q i * R i

theorem extend (h : ∀ i ∈ D, i ≤ m) (hm : m ≤ n) :
    signal a k n v D q = signal a k m v D q := by
  exact (sum_subset (range_mono hm) fun j _ hj => by
    rw [reach_zero h q (le_of_not_gt (mt mem_range.mpr hj)),Real.sqrt_zero,mul_zero]).symm

theorem grouped (h : ∀ i : Fin d.count, p i = q (d.atIndex i)) (hn : d.last ≤ n) :
    response d.count ((block a k d).total v) p = signal a k n v d.set q := by
  change response d.count (cumulative d.grid ((block a k d).speed v)) p = _
  rw [grouped_response,extend (fun _ hi => d.le_last hi) hn]
  simp only [Choices.grid_last,Choices.group h,signal]
  rfl

theorem evaluate (h : ∀ i : Fin d.count, p i = q (d.atIndex i)) (hn : d.last ≤ n)
    (C : ℕ → Layout E) :
    response d.count ((block a k d).total v) p ^ 2 +
      (∑ i : Fin d.count, p i * (C (d.atIndex i)).value v) =
      payoff a k n v d.set (fun i => (C i).value v) q := by
  rw [grouped h hn,payoff,← d.sum_eq]
  simp only [h]

end QuantumLearning.StopBridge.Timeline
end

end Papers.quantum_learning_and_measurement
