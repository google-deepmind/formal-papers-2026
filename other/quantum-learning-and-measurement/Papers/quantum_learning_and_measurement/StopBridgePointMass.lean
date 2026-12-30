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

public import Papers.quantum_learning_and_measurement.StopBridgeSublists

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}

variable {D : Finset ℕ} {a b : ℕ}

/-- `spike` is given by `if i = j then 1 else 0`. -/
def spike (i j : ℕ) : ℝ := if i = j then 1 else 0

lemma spike_weights (hi : i ∈ D) : Weights D (spike i) := by
  constructor
  · intro j _
    unfold spike
    split <;> norm_num
  simp [spike,hi]

lemma spike_test (hi : i ∈ D) (f : ℕ → ℝ) :
    ∑ j ∈ D, spike i j * f j = f i := by
  simp [spike,ite_mul,hi]

lemma spike_reach (hi : i ∈ D) (j : ℕ) :
    reach D (spike i) j = if j < i then 1 else 0 := by
  simpa only [reach,mul_ite,mul_one,mul_zero] using
    spike_test hi (fun k => if j < k then 1 else 0)

lemma tail_count (h : i ≤ L) : ∑ j ∈ range L, (if j < i then (1:ℝ) else 0) = i := by
  have he : (range L).filter (· < i) = range i := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [Finset.sum_boole,he,Finset.card_range]

lemma spike_reward (hi : i ∈ D) (hl : i ≤ L) :
    reward L D (spike i) = (i:ℝ)^2 := by
  rw [reward,spanSum]
  have he (j : ℕ) : √(reach D (spike i) j) = if j < i then 1 else 0 := by
    rw [spike_reach hi]
    split <;> simp
  simp only [he,tail_count hl]

/-- `quarter` is given by `(3/4) * spike a i + (1/4) * spike b i`. -/
def quarter (a b i : ℕ) := (3/4) * spike a i + (1/4) * spike b i

lemma quarter_test (ha : a ∈ D) (hb : b ∈ D) (f : ℕ → ℝ) :
    ∑ i ∈ D, quarter a b i * f i = 3/4 * f a + 1/4 * f b := by
  simp only [quarter,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum]
  rw [spike_test ha,spike_test hb]

lemma quarter_weights (ha : a ∈ D) (hb : b ∈ D) : Weights D (quarter a b) := by
  constructor
  · intro i hi
    have h1 := (spike_weights ha).nonneg _ hi
    have h2 := (spike_weights hb).nonneg _ hi
    unfold quarter
    positivity
  simpa using (quarter_test ha hb (fun _ => 1)).trans (by norm_num : (3/4:ℝ)*1+1/4*1=1)

lemma quarter_sqrt (ha : a ∈ D) (hb : b ∈ D) (hab : a < b) (j : ℕ) :
    √(reach D (quarter a b) j) =
      (1/2) * (if j < a then 1 else 0) + (1/2) * (if j < b then 1 else 0) := by
  have he := quarter_test ha hb (fun i => if j < i then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at he
  rw [reach,he]
  by_cases h1 : j < a
  · norm_num [h1,h1.trans hab]
  by_cases h2 : j < b
  · norm_num [h1,h2,Real.sqrt_div]
  norm_num [h1,h2]

lemma quarter_reward (ha : a ∈ D) (hb : b ∈ D) (hab : a < b) (hl : b ≤ L) :
    reward L D (quarter a b) = ((a:ℝ)/2 + (b:ℝ)/2)^2 := by
  simp only [reward,spanSum,quarter_sqrt ha hb hab,sum_add_distrib,← Finset.mul_sum,
    tail_count (hab.le.trans hl),tail_count hl]
  ring

namespace Tree

variable {d : Choices} {c : ℕ → Tree}

theorem first (hi : i ∈ d.set) :
    (i:ℝ)^2 + (c i).stopped ≤ (node d c).stopped := by
  have h := policy d c le_rfl (spike_weights hi)
  rwa [spike_reward hi (d.le_last hi),spike_test hi (fun j => (c j).stopped)] at h

theorem mix (ha : a ∈ d.set) (hb : b ∈ d.set) (hab : a < b) :
    ((a:ℝ)/2 + (b:ℝ)/2)^2 + (3/4 * (c a).stopped + 1/4 * (c b).stopped) ≤
      (node d c).stopped := by
  have h := policy d c le_rfl (quarter_weights ha hb)
  rwa [quarter_reward ha hb hab (d.le_last hb),quarter_test ha hb (fun i => (c i).stopped)] at h

theorem at_least_declared (t : Tree) : t.declared ≤ t.stopped := by
  induction t with
  | endRun => exact le_rfl
  | node d c ih =>
    obtain ⟨i,hi,he⟩ := declared_best d c
    rw [he]
    exact (add_le_add le_rfl (ih i)).trans (first hi)

end Tree
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
