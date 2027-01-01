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

public import Papers.quantum_learning_and_measurement.ResetBridgePerformance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Supremal ratio on actual gates, including fully permutable repeated phases
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Filter Topology ResetInventory Endpoint
namespace Setup

variable {m : ℕ} {z : ℝ}


/-- `ratios` is given by `{x | ∃ S : Setup, allowed S ∧ Tree.exactCalls m S.tree ∧ 0 <
S.performance q b true ∧ x = S.performance r a false / S.performance q b true}`. -/
def ratios (allowed : Setup → Prop) (r q a b : Bool) (m : ℕ) : Set ℝ :=
  {x | ∃ S : Setup, allowed S ∧ Tree.exactCalls m S.tree ∧ 0 < S.performance q b true ∧
    x = S.performance r a false / S.performance q b true}

/-- `tested` is given by `Tree.exactCalls m t ∧ ∃ S : Setup, allowed S ∧ S.tree = t`. -/
def tested (allowed : Setup → Prop) (m : ℕ) (t : Tree) :=
  Tree.exactCalls m t ∧ ∃ S : Setup, allowed S ∧ S.tree = t

lemma ratios_eq (allowed : Setup → Prop) (r q a b : Bool) (m : ℕ) :
    ratios allowed r q a b m = Tree.ratios (tested allowed) a b m := by
  ext x
  simp only [ratios,Tree.ratios,tested,Set.mem_ofPred_eq,performance_eq]
  constructor
  · rintro ⟨S,hS,hc,hp,he⟩
    exact ⟨S.tree,⟨hc,S,hS,rfl⟩,hp,he⟩
  · rintro ⟨_,⟨hc,S,hS,rfl⟩,hp,he⟩
    exact ⟨S,hS,hc,hp,he⟩

theorem ratio_family {allowed : Setup → Prop}
    (h : ∀ z : ℝ, 0 < z → ∀ᶠ m in atTop, allowed (repeated z m)) (r q a b : Bool) :
    Tendsto (fun m : ℕ => sSup (ratios allowed r q a b m)/Real.sqrt (Real.log m))
      atTop (𝓝 (1/2)) := by
  simp only [ratios_eq]
  refine Tree.ratio_tends a b (Eventually.of_forall fun _ _ ht => ht.1.budget_eq.le) ?_
  intro z hz
  filter_upwards [h z hz,Tree.experiment_exact z] with m hm he
  exact ⟨he,repeated z m,hm,repeated_tree z m⟩

/-- `permutable` is given by `∃ γ l, S.Repeated γ ∧ ∀ x, x ∈ S.tree.durations ↔ x.Perm l`. -/
def permutable (S : Setup) :=
  ∃ γ l, S.Repeated γ ∧ ∀ x, x ∈ S.tree.durations ↔ x.Perm l

theorem supremal_ratio (r q a b : Bool) :
    Tendsto (fun m : ℕ => sSup (ratios (fun _ => True) r q a b m)/Real.sqrt (Real.log m))
      atTop (𝓝 (1/2)) ∧
    Tendsto (fun m : ℕ => sSup (ratios permutable r q a b m)/Real.sqrt (Real.log m))
      atTop (𝓝 (1/2)) :=
  ⟨ratio_family (fun _ _ => Eventually.of_forall fun _ => trivial) r q a b,
    ratio_family (fun z _ => Eventually.of_forall fun m =>
      ⟨_,_,repeated_gates z m,repeated_permutations z m⟩) r q a b⟩

end Setup
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
