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

public import Papers.quantum_learning_and_measurement.ResetBridgeSuprema

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Half the square root of the logarithm is the exact leading ratio

The lower bound needs only the repeated phase with fully permutable
durations. The upper bound allows a different gate angle at every call.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


open Filter Topology ResetInventory.Geometric

namespace Tree

variable {n z : ℝ} {t : Tree} {a b d : Bool}


open ResetInventory Endpoint

variable {m : ℕ} {A : ℕ → Tree → Prop}


theorem ratio_tends (a b : Bool)
    (hb : ∀ᶠ m : ℕ in atTop, ∀ t, A m t → t.budget ≤ m)
    (hw : ∀ z : ℝ, 0 < z → ∀ᶠ m in atTop, A m (experiment canonical z m)) :
    Tendsto (fun m : ℕ => sSup (ratios A a b m)/Real.sqrt (Real.log m))
      atTop (𝓝 (1/2)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro v hv
    obtain ⟨z,hz,hh⟩ := curve_reaches hv
    exact ratio_lower a b hz hh hb (hw z hz)
  · intro v hv
    filter_upwards [hb,eventually_ge_atTop 2,ratio_bound_limit.eventually
      (gt_mem_nhds hv)] with m h hm he
    exact (supremum_upper a b hm h).trans_lt he

/-- `exactCalls` is given by `∀ l ∈ t.durations, l.sum = m`. -/
def exactCalls (m : ℕ) (t : Tree) : Prop := ∀ l ∈ t.durations, l.sum = m

theorem budget_path (t : Tree) : ∃ l ∈ t.durations, t.budget = l.sum := by
  induction t with
  | done => exact ⟨[],by simp [durations],by simp [budget]⟩
  | node m next ih =>
    obtain ⟨i,hi,he⟩ := (budget_max m next).1
    obtain ⟨l,hl,h⟩ := ih i
    refine ⟨(i.val+1)::l,?_,?_⟩
    · rw [durations]
      exact ⟨i,hi,l,hl,rfl⟩
    · rw [he,h]
      simp

lemma exactCalls.budget_eq (h : exactCalls m t) : t.budget = m := by
  obtain ⟨l,hl,he⟩ := t.budget_path
  rw [he,h l hl]

theorem experiment_exact (z : ℝ) :
    ∀ᶠ m in atTop, exactCalls m (experiment canonical z m) := by
  filter_upwards [canonical.paths] with m hp l hl
  exact (hp l (((Endpoint.stack canonical z m).durations l).mp hl)).1

theorem supremal_ratio (a b : Bool) :
    Tendsto (fun m : ℕ => sSup (ratios exactCalls a b m)/Real.sqrt (Real.log m))
      atTop (𝓝 (1/2)) :=
  ratio_tends a b (Eventually.of_forall fun _ _ ht => ht.budget_eq.le)
    (fun z _ => experiment_exact z)

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
