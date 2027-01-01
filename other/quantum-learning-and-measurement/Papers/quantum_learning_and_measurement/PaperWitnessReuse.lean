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

public import Papers.quantum_learning_and_measurement.PaperWitnessDevices
public import Papers.quantum_learning_and_measurement.ResetBridgeFitAll
public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteAllPorts
public import Papers.quantum_learning_and_measurement.ResetBridgeRenewThreshold

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! A two-call choice, binary input and output, and a reusable finite fit. -/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Reuse

open Devices CombFactor Reset Reset.Reuse StopBridge
open Reset.Reuse.Fit Reset.Reuse.Compete Reset.Renewal


/-- `L` is given by `{[2], [1,1]}`. -/
def L : Set (List ℕ) := {[2], [1,1]}

theorem schedules : Reset.Schedules 2 L := by
  refine ⟨⟨[2], by simp [L]⟩, ?_, ?_⟩
  · simp [L]
  · simp [L]

theorem paths : Paths 2 L 2 := by
  intro l h
  refine ⟨schedules.positive l h, ?_⟩
  change l = [2] ∨ l = [1,1] at h
  rcases h with rfl | rfl <;> norm_num [Reset.Reuse.weight, Declared.cost, Reset.Reuse.charge]

theorem separate :
    X 0 ≠ Y 0 ∧ distance (S 0) L (X 0) (Y 0) ≤
      min 1 (√(10*2) * proxy (S 0) (X 0) (Y 0) 2) :=
  ⟨signal,segment (traceFree 0) (physical _ 0) (physical _ 0)
    (by norm_num) (by norm_num) paths⟩

/-- `trials` is given by `10^14 * (d+1)^2`. -/
def trials (d : ℕ) := 10^14 * (d+1)^2
/-- `radius` is given by `multiplier ((1/4)/2) * d * √(2/(trials d : ℝ))`. -/
def radius (d : ℕ) : ℝ := multiplier ((1/4)/2) * d * √(2/(trials d : ℝ))

theorem interior (d : ℕ) : radius d < 1/2 := by
  have h : 0 < (trials d : ℝ) := by unfold trials; positivity
  have hs : (radius d)^2 < (1/2:ℝ)^2 := by
    rw [radius, multiplier, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by positivity), ← mul_div_assoc, div_lt_iff₀ h]
    unfold trials
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg (d:ℝ)]
  nlinarith

theorem finite_fit :
    ∃ p : Eval Devices.Bit (Model (S 0)), Lab (S 0) 2 (trials (dim (S 0))) p ∧
      FiniteLaw (S 0) p ∧
      p (X 0) (miss (fun W => distance (S 0) L (X 0) W.val < 1/2)) ≤ 1/4 := by
  obtain ⟨p,hp,hf,h⟩ := all_schedules (traceFree 0)
    (show 0 < trials (dim (S 0)) by unfold trials; positivity)
    (show 0 < (2:ℕ) by decide) (show 0 < (1/4:ℝ) by norm_num) (by norm_num)
  refine ⟨p,hp,hf,le_trans ?_ (h (X 0) (physical _ _))⟩
  obtain ⟨ι,_,a,r,hr,he⟩ := hf
  rw [he _ _,he _ _]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
    ((hr (X 0) (physical _ _)).1 i)
  apply miss_mono
  exact fun W good => lt_of_le_of_lt
    (le_trans (good L 2 (by norm_num) paths) (min_le_right _ _)) (interior _)

/-- `port` is given by `[⟨⟨Bool⟩,⟨Bool⟩⟩]`. -/
def port : List Port := [⟨⟨Bool⟩,⟨Bool⟩⟩]
theorem live : Access port := by
  exact ⟨[],⟨⟨Bool⟩,⟨Bool⟩⟩,[],rfl,by decide,by decide⟩

theorem any_port :
    ∃ A : Set ℕ, FinitePorts.Achieved A port 2 (1/10^8) (1/4) := by
  have hc : FinitePorts.core port = port := by
    unfold port
    rw [FinitePorts.core,ite_eq_right (by decide)]
  rcases FinitePorts.finite_ports port (by unfold port; decide) (by unfold port; decide)
      (show 0 < (2:ℕ) by decide) (show 0 < (1/10^8:ℝ) by norm_num)
      (by norm_num [Block.Lower.scale]) (show 0 < (1/4:ℝ) by norm_num)
      (by norm_num) with trivial | useful
  · rw [hc] at trivial
    exact False.elim (List.cons_ne_nil _ _ trivial.1)
  obtain ⟨a,q,u,T,_,_,_,pre,e,_,_,_,_,_,_,sub,all⟩ := useful
  rw [hc] at all
  exact ⟨_,all _ (Set.Subset.refl _) sub⟩

theorem threshold :
    lowerFactor (1/4) * (2:ℕ) / (1/40)^2 ≤ classicalCalls (portSpace port) L 2 (1/40) (1/4) ∧
    classicalCalls (portSpace port) L 2 (1/40) (1/4) ≤
      stoppedCalls (portSpace port) L 2 (1/40) (1/4) ∧
    stoppedCalls (portSpace port) L 2 (1/40) (1/4) ≤
      (2 * ceilingFactor (portSpace port) (1/4)) * (2:ℕ) / (1/40)^2 := by
  apply memory_threshold live (by unfold port; decide) (by unfold port; decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) schedules
  have h := F_bound 2 L
  norm_num at h ⊢
  linarith


end QuantumLearning.PaperWitness.Reuse
end

end Papers.quantum_learning_and_measurement
