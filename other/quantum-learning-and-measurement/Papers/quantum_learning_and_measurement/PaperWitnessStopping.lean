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

public import Papers.quantum_learning_and_measurement.StopBridgePhaseInventory
public import Papers.quantum_learning_and_measurement.StopBridgeControlsGlobal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! A block of length one and a block of length two. Both orders are allowed. -/

noncomputable section
namespace QuantumLearning.PaperWitness.Stopping

open StopBridge StopBridge.Prices StopBridge.Prices.Labs
open StopBridge.MeasurablePolicy
open StopBridge.Circle StopBridge.Circle.Controls


/-- `blocks` is given by `{1,2}`. -/
def blocks : Multiset ℕ := {1,2}
theorem positive : Positive blocks := by simp [Positive,blocks]
theorem cap : Cap blocks 2 := by simp [Cap,blocks]
theorem weight : energy blocks = 5 := by norm_num [energy,blocks]

/-- `tree` is given by `Classical.choose positive.tree`. -/
def tree := Classical.choose positive.tree
theorem stock : Stock blocks tree := Classical.choose_spec positive.tree

theorem strict :
    sSup (predeclared (permutations blocks)) = 5 ∧
    sSup (predeclared (permutations blocks)) < sSup (continuing (permutations blocks)) ∧
    11/2 ≤ sSup (continuing (permutations blocks)) := by
  have h := unequal positive cap (a := 1) (b := 2)
    (by simp [blocks]) (by simp [blocks]) (by decide)
  refine ⟨?_,h.1,?_⟩
  · rw [stock_eq stock,(declared tree).csSup_eq,stock.fixed_cost,weight]
  have hh := h.2.2
  rw [weight] at hh
  exact le_trans (by norm_num) hh

theorem stopping_gain : 11/2 ≤ tree.layout.value 1 := by
  have h := strict.2.2
  rw [stock_eq stock,(stopped tree).csSup_eq] at h
  exact h

theorem estimator :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ) (Y : Ω → ℝ),
      Extended.PhysicalLaw tree.layout P ∧ Calibrated P Y (ContinuousLinearMap.id ℝ ℝ) ∧
      risk P Y = 1 / tree.layout.value 1 := by
  have hv : (ContinuousLinearMap.id ℝ ℝ) 1 = 1 := rfl
  have hp : 0 < tree.layout.value 1 := lt_of_lt_of_le (by norm_num) stopping_gain
  obtain ⟨ι,_,Ω,_,w,P,Y,_,_,_,_,h,c,r⟩ := Extended.attain tree.layout hv hp
    (fun w he => by change w = 1 at he; rw [he])
  exact ⟨_,_,_,Y,h,c,r⟩

theorem optimal :
    IsLeast (risks (Extended.experiments tree.layout) (ContinuousLinearMap.id ℝ ℝ))
      (1 / tree.layout.value 1) := by
  have hn : (ContinuousLinearMap.id ℝ ℝ) ≠ 0 := by
    intro h
    have hh := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
    norm_num at hh
  obtain ⟨v,hv,_,h⟩ := Extended.precision tree.layout _ hn
  change v = 1 at hv
  subst v
  have hp : 0 < tree.layout.value 1 := lt_of_lt_of_le (by norm_num) stopping_gain
  exact (h.resolve_left (fun r => hp.ne' r.1)).2.1

theorem maxima_three :
    IsGreatest (inventory 3) (rho 3) ∧ IsGreatest (varying 3) (rhoAll 3) := maxima 3

theorem angular_control :
    sInf (achievable angular true blocks) = minimax angular true blocks :=
  Controls.equality angle_loss angular_circular angular_continuous positive

theorem gain_three : 1 < rho 3 := by
  have hx : gain (permutations blocks) ∈ inventory 3 :=
    ⟨blocks,by norm_num [blocks],positive,rfl⟩
  apply lt_of_lt_of_le _ (maxima_three.1.2 hx)
  rw [Labs.gain, strict.1, one_lt_div (by norm_num : (0:ℝ) < 5)]
  exact strict.1.symm.trans_lt strict.2.1


end QuantumLearning.PaperWitness.Stopping
end

end Papers.quantum_learning_and_measurement
