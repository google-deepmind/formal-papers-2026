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

public import Papers.quantum_learning_and_measurement.StopBridgeAllPrice
public import Papers.quantum_learning_and_measurement.StopCapTree
public import Papers.quantum_learning_and_measurement.StopCapRatio

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace CoherenceLimit
open Budget
variable {d : Choices} {u : ℕ → Tree} {w : ℕ → ℝ} {v : ℝ}


lemma subset_of_last (h : d.last ≤ L) : d.set ⊆ durations L :=
  fun i hi => durations_iff.mpr ⟨d.positive i hi,(d.le_last hi).trans h⟩

/-- `extend` is given by `shiftLaw (includeOnly d.set q)`. -/
def extend (d : Choices) (q : ℕ → ℝ) := shiftLaw (includeOnly d.set q)

lemma extend_support (h : 0 < extend d q j) : j+1 ∈ d.set := by
  by_contra he
  simp [extend,shiftLaw,includeOnly,he] at h

lemma extend_law (h : d.last ≤ L) (hq : Weights d.set q) : IsLaw L (extend d q) :=
  shift_law (hq.includeOnly (subset_of_last h))

lemma extend_feasible (h : d.last ≤ L) (hq : Weights d.set q)
    (ht : Tree.Whole m (.node d u)) : StopCap.Feasible L m (extend d q) :=
  ⟨extend_law h hq,fun _ _ hp => (ht.child (extend_support hp)).1⟩

lemma extend_reward (h : d.last ≤ L) (q : ℕ → ℝ) :
    StopCap.reward L (extend d q) = reward L d.set q := by
  rw [← reward_include (subset_of_last h) q L]
  simp only [reward,spanSum,StopCap.reward,extend,shift_tail]

lemma extend_sum (h : d.last ≤ L) (q f : ℕ → ℝ) :
    ∑ j ∈ range L, extend d q j * f (j+1) = ∑ i ∈ d.set, q i * f i := by
  rw [← include_sum (subset_of_last h) q f,duration_sum]
  rfl

theorem earns (ht : Tree.Whole m t) (hc : Tree.Bounded L t) :
    StopCap.Earns L m t.stopped := by
  induction t generalizing m with
  | endRun =>
    have he : m = 0 := (ht [] (by simp [Tree.allowed])).symm
    rw [he,Tree.stop_value]
    exact .done
  | node d u ih =>
    obtain ⟨q,hq,he⟩ := Tree.bellman d u hc.last
    rw [he,← extend_reward hc.last,← extend_sum hc.last q (fun i => (u i).stopped)]
    refine .block (continuation:=fun j => (u (j+1)).stopped)
      (extend_feasible hc.last hq ht) ?_
    intro j _ hp
    have hi := extend_support hp
    exact ih _ (ht.child hi).2 (hc.child hi)

theorem cap_upper (ht : Tree.Whole m t) (hc : Tree.Bounded L t) :
    t.stopped ≤ StopCap.stopped L m := (earns ht hc).le

theorem declared_upper (hl : 0 < L) (ht : Tree.Whole m t) (hc : Tree.Bounded L t) :
    t.declared ≤ StopCap.declared L m := by
  obtain ⟨l,hh,he⟩ := t.declared_max.1
  have hv : StopCap.Valid L l := fun i hi =>
    ⟨Tree.positive hh i (Multiset.mem_coe.mp hi),hc l hh i (Multiset.mem_coe.mp hi)⟩
  rw [← he,← energy_list,← ht l hh,← Multiset.sum_coe]
  exact StopCap.path_le hl _ hv

end CoherenceLimit
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
