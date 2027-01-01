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

public import Papers.quantum_learning_and_measurement.StopBridgeCapUnique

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


/-- `gains` is given by `{x | ∃ (L m : ℕ) (t : Tree), 0 < L ∧ 0 < m ∧ Full L m t ∧ t.ratio = x}`.
-/
def gains : Set ℝ := {x | ∃ (L m : ℕ) (t : Tree), 0 < L ∧ 0 < m ∧ Full L m t ∧ t.ratio = x}

lemma Full.ratio (h : Full L m t) (hl : 0 < L) :
    t.ratio = StopCap.stopped L m / StopCap.declared L m := by
  rw [Tree.ratio,(h.exact_values hl).1,(h.exact_values hl).2]

lemma ratio_member (hl : 0 < L) (hm : 0 < m) :
    StopCap.stopped L m / StopCap.declared L m ∈ gains := by
  obtain ⟨t,h⟩ := full_tree hl m
  exact ⟨L,m,t,hl,hm,h,h.ratio hl⟩

lemma gain_bound : (3 + √2) / 4 ∈ upperBounds gains := by
  rintro _ ⟨L,m,t,hl,hm,h,rfl⟩
  have hp := (Nat.cast_pos.mpr hm).trans_le h.whole.declared
  rw [Tree.ratio,div_le_iff₀ hp,(h.exact_values hl).1,(h.exact_values hl).2]
  exact StopCap.gain_bound hl

open Filter

theorem cap_supremum : IsLUB gains ((3 + √2) / 4) := by
  refine ⟨gain_bound,fun x hx => le_of_tendsto StopCap.gain_limit ?_⟩
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact hx (ratio_member hL (show 0 < StopCap.exampleBudget L by
    unfold StopCap.exampleBudget
    omega))

theorem capped_exact (hl : 0 < L) (m : ℕ) :
    ∃ (t u : Tree) (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Full L m t ∧ Stock (stock L m) u ∧ u.allowed ⊆ t.allowed ∧
      (control L).Runs u m P ∧ QubitTree u.layout P ∧ Physical u.layout P ∧
      t.declared = StopCap.declared L m ∧
      StopFilter.information (observe 1 P) = t.stopped ∧
      t.stopped = StopCap.stopped L m := by
  obtain ⟨t,ht⟩ := full_tree hl m
  obtain ⟨u,hu⟩ := stock_tree hl m
  obtain ⟨Ω,f,P,_,hr,hq,hp,_,he,_⟩ := optimal_filter hl hu
  obtain ⟨hs,hd⟩ := ht.exact_values hl
  exact ⟨t,u,Ω,f,P,ht,hu,ht.contains (stock_whole hu) (stock_bounded hl hu),hr,hq,hp,
    hd,he.trans hs.symm,hs⟩

end CoherenceLimit
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
