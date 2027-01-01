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

public import Papers.quantum_learning_and_measurement.StopBridgeTimelineEligibility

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
/-- `next` is given by `value a (k+i) (m-i) (suffixes F i) v`. -/
def next (a : ℕ → Gate E) (k m : ℕ) (F : Set (List ℕ)) (v : E) (i : ℕ) :=
  value a (k+i) (m-i) (suffixes F i) v

theorem continuation (h : Family m (Prices.Tree.node d c).allowed) (hi : i ∈ d.set) :
    next a k m (Prices.Tree.node d c).allowed v i = (install a (c i) (k+i)).value v := by
  have hw : Tree.Whole m (.node d c) := h.total
  rw [next,suffix hi,installed (Tree.family (hw.child hi).2) rfl]

theorem bellman (a : ℕ → Gate E) (k : ℕ) (v : E) (h : Family m F) (hm : 0 < m) :
    IsGreatest (opportunities a k m v (possible m F) (next a k m F v))
      (value a k m F v) := by
  obtain ⟨t,rfl⟩ := h.realized
  cases t with
  | endRun =>
    exact False.elim (h.no_nil hm (by simp [Prices.Tree.allowed]))
  | node d c =>
    have hw : Tree.Whole m (.node d c) := h.total
    rw [permitted h,installed h rfl,eq_of_agree (fun i hi => continuation h hi)]
    exact install_value a k v hw.limit c

theorem information [FiniteDimensional ℝ E] (a : ℕ → Gate E) (k : ℕ) (v : E)
    (h : Family m F) :
    IsGreatest {r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
        MeasurablePolicy.Extended.PhysicalLaw (policy a k h) P ∧
        StopFilter.information (observe v P) = r}
      (value a k m F v) := by
  rw [value,dite_eq_left h]
  exact MeasurablePolicy.Extended.optimal _ _

end QuantumLearning.StopBridge.Timeline
end

end Papers.quantum_learning_and_measurement
