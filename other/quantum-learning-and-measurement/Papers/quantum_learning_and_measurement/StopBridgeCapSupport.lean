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

public import Papers.quantum_learning_and_measurement.StopBridgeCapUpper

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


/-- `packed` is given by `w (i-1)`. -/
def packed (w : ℕ → ℝ) (i : ℕ) := w (i-1)

/-- `Supported` is given by `∀ j < L, 0 < w j → j+1 ∈ d.set`. -/
def Supported (L : ℕ) (d : Choices) (w : ℕ → ℝ) :=
  ∀ j < L, 0 < w j → j+1 ∈ d.set

lemma packed_nonneg (h : d.last ≤ L) (hw : IsLaw L w) (hi : i ∈ d.set) :
    0 ≤ packed w i := by
  obtain ⟨h1,h2⟩ := durations_iff.mp (subset_of_last h hi)
  exact hw.nonneg _ (by omega : i-1 < L)

lemma Supported.sum (ha : Supported L d w) (h : d.last ≤ L) (hw : IsLaw L w) (f : ℕ → ℝ) :
    ∑ i ∈ d.set, packed w i * f i = ∑ j ∈ range L, w j * f (j+1) := by
  have he : ∑ i ∈ d.set, packed w i * f i = ∑ i ∈ durations L, packed w i * f i := by
    refine sum_subset (subset_of_last h) (fun i hi hn => ?_)
    obtain ⟨h1,h2⟩ := durations_iff.mp hi
    have hl : i-1 < L := by omega
    rcases (hw.nonneg _ hl).eq_or_lt with hz|hp
    · simp [packed,← hz]
    have hm := ha _ hl hp
    rw [Nat.sub_add_cancel h1] at hm
    exact (hn hm).elim
  rw [he,duration_sum]
  simp only [packed,Nat.add_sub_cancel]

lemma Supported.weights (ha : Supported L d w) (h : d.last ≤ L) (hw : IsLaw L w) :
    Weights d.set (packed w) := by
  refine ⟨fun _ hi => packed_nonneg h hw hi,?_⟩
  simpa only [mul_one,hw.mass] using ha.sum h hw (fun _ => 1)

lemma Supported.reward (ha : Supported L d w) (h : d.last ≤ L) (hw : IsLaw L w) :
    Prices.reward L d.set (packed w) = StopCap.reward L w := by
  have he (j : ℕ) : reach d.set (packed w) j = tail L w j := by
    rw [reach_mark,ha.sum h hw (fun i => mark i j)]
    have hh : shiftLaw (packed w) = w := by funext i; simp [shiftLaw,packed]
    have hx := shift_tail L (packed w) j
    rw [hh,reach_mark,duration_sum] at hx
    simpa only [packed,Nat.add_sub_cancel] using hx
  simp only [Prices.reward,spanSum,he,StopCap.reward]

theorem uses (hu : StopCap.Uses L B v) (ht : Stock B t) (hc : Cap B L) :
    v ≤ t.stopped := by
  induction hu generalizing t with
  | done => exact t.nonneg
  | @block B w c k hk ha _ ih =>
    cases t with
    | endRun =>
      have hp : 0 < w k := hk.final_mass.symm ▸ hk.pos
      have hx := ha _ hk.lt hp
      simp [ht.empty] at hx
    | node d u =>
      have hl := ht.limit hc
      have hs : Supported L d w := fun j hj hp => ht.available.mpr (ha j hj hp)
      have hb := Tree.policy d u hl (hs.weights hl hk.law)
      rw [hs.reward hl hk.law,hs.sum hl hk.law (fun i => (u i).stopped)] at hb
      rw [StopFilter.unit_information hk]
      refine le_trans (add_le_add le_rfl (sum_le_sum ?_)) hb
      intro j hj
      have hj' := mem_range.mp hj
      rcases (hk.law.nonneg _ hj').eq_or_lt with hz|hp
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left
        (ih j hj' hp (ht.child (hs j hj' hp)) (hc.erase _)) hp.le

end CoherenceLimit
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
