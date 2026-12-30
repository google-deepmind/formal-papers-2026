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

public import Papers.quantum_learning_and_measurement.StopBridgeTimelineRecovery
public import Papers.quantum_learning_and_measurement.StopBridgeFlexible
public import Papers.quantum_learning_and_measurement.StopBridgePhase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Two calls with different phase widths and a choice of gate at each time.
The second setting is available at half the width of the first. -/

noncomputable section
namespace QuantumLearning.PaperWitness.Menus

open StopBridge StopBridge.Prices StopBridge.Timeline
open StopBridge.MeasurablePolicy
open StopBridge.MeasurablePolicy.Secant.Menu (Available CompactMenus)
open StopBridge.MeasurablePolicy.Secant.Menu.Ordered


/-- `g` is given by `ContinuousLinearMap.id ℝ ℝ`. -/
def g : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
/-- `phase` is given by `PhaseGate.gate (((n:ℝ)+1) • g)`. -/
def phase (n : ℕ) := PhaseGate.gate (((n:ℝ)+1) • g)
/-- `menu` is given by `Menu.union (Menu.single (phase n)) (Menu.single (PhaseGate.gate
((((n:ℝ)+1)/2) • g)))`. -/
def menu (n : ℕ) := Menu.union (Menu.single (phase n))
    (Menu.single (PhaseGate.gate ((((n:ℝ)+1)/2) • g)))
/-- `lists` is given by `{[2], [1,1]}`. -/
def lists : Set (List ℕ) := {[2], [1,1]}

theorem valid : Family 2 lists := by
  refine ⟨⟨[2],by simp [lists]⟩,?_,?_⟩ <;> simp [lists]

theorem nonzero : g ≠ 0 := by
  intro h
  have hc := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
  norm_num [g] at hc

theorem available (n : ℕ) : Available ℝ (menu n) := by
  apply Available.fixed
  exact (Set.finite_singleton _).union (Set.finite_singleton _)

theorem compact : CompactMenus (segments menu) := Timeline.available available

theorem width (n : ℕ) : (n:ℝ)+1 ≤ (menu n).width 1 := by
  have hi : phase n ∈ (menu n).choices := Or.inl rfl
  have h := (menu n).width_le hi 1
  simpa [phase,PhaseGate.width,g,abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)] using h

/-- Abbreviation for `schedule 0 valid`. -/
abbrev T := schedule 0 valid
/-- Abbreviation for `segments menu`. -/
abbrev data := segments menu

theorem positive : 9 ≤ T.value data 1 := by
  have h := (best menu 0 1 valid).2 ⟨[2],by simp [lists],rfl⟩
  rw [preset_eq valid] at h
  refine le_trans ?_ h
  simp only [cost,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_zero]
  have a := width 0
  have b := width 1
  norm_num at a b
  nlinarith

theorem active :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ), Feed.Realizable data T.paths P ∧
      9 ≤ StopFilter.information (observe 1 P) := by
  obtain ⟨Ω,_,P,h,e⟩ := (Feed.maximum T compact 1).1
  exact ⟨Ω,_,P,h,e.symm ▸ positive⟩

theorem calibrated :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ) (Y : Ω → ℝ),
      Feed.Realizable data T.paths P ∧ Calibrated P Y g ∧ risk P Y = 1 / T.value data 1 := by
  have hv : g 1 = 1 := rfl
  have hp : 0 < T.value data 1 := lt_of_lt_of_le (by norm_num) positive
  have hm : ∀ w, g w = 1 → T.value data 1 ≤ T.value data w := by
    intro w hw
    change w = 1 at hw
    rw [hw]
  obtain ⟨ι,_,Ω,_,w,P,Y,_,_,_,_,h,c,r⟩ := Feed.attain T compact hv hp hm
  exact ⟨_,_,_,Y,h,c,r⟩

theorem optimum :
    IsLeast (risks (Feed.laboratory data T) g) (1 / T.value data 1) ∧
    IsLeast (risks (T.all (Declared.Flexible data)) g) (1 / T.value data 1) := by
  have hp : 0 < T.value data 1 := lt_of_lt_of_le (by norm_num) positive
  obtain ⟨v,hv,_,h⟩ := Feed.profile T compact g nonzero
  obtain ⟨u,hu,_,k⟩ := Declared.Schedules.menu_profile (σ := data) (S := T) g nonzero
  change v = 1 at hv
  change u = 1 at hu
  subst u
  subst v
  exact ⟨(h.resolve_left (fun r => hp.ne' r.1)).2.1,
    (k.resolve_left (fun r => hp.ne' r.1)).2.1⟩

theorem prescribed :
    ∃ V, PointBellman phase 2 lists 1 V ∧ V [] = 9 := by
  have h : IsGreatest (cost (fixed phase) 1 0 '' lists) 9 := by
    constructor
    · refine ⟨[2],by simp [lists],?_⟩
      norm_num [cost,Finset.sum_range_succ,fixed_width,phase,PhaseGate.width,g]
    rintro _ ⟨l,hl,rfl⟩
    simp only [lists, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl <;>
      norm_num [cost,Finset.sum_range_succ,fixed_width,phase,PhaseGate.width,g]
  obtain ⟨y,⟨⟨v,hv,V,hV,hy⟩,_⟩,⟨⟨u,hu,hu'⟩,_⟩,_⟩ := point_profile phase valid nonzero
  change v = 1 at hv
  change u = 1 at hu
  subst u
  subst v
  exact ⟨V,hV,hy.trans (hu'.unique h)⟩


end QuantumLearning.PaperWitness.Menus
end

end Papers.quantum_learning_and_measurement
