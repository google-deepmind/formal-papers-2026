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

public import Papers.quantum_learning_and_measurement.StopCapChain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Full-record filter optimum with an exact pathwise budget

The Bellman optimum also holds for the Fisher information obtained by
differentiating the entire experiment. The attaining experiment consumes
the very same multiset on every positive-probability record at every angle.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopCap

open StopTail StopFilter Experiment

variable {L m q r t j : ℕ} {w : ℕ → ℝ} {B : Multiset ℕ} {v : ℝ}

theorem Experiment.empty_info : Experiment.empty.info = 0 := by
  change (∑ _i : Unit, contribution (fun _ => 1)) = 0
  simp [contribution]

theorem bind_info (ht : Last L w t) (F : ℕ → Experiment) :
    ((gate ht).bind (fun y => F (index y))).info =
      reward L w + ∑ j ∈ range L, w j * (F j).info := by
  rw [chain, gate_info]
  exact congrArg (fun z => reward L w + z) (gate_expect ht (fun j => (F j).info))

theorem bind_complete (ht : Last L w t) (F : ℕ → Experiment)
    (ha : ∀ j < L, 0 < w j → j + 1 ∈ B)
    (hc : ∀ j < L, 0 < w j → (F j).complete (B.erase (j + 1))) :
    ((gate ht).bind (fun y => F (index y))).complete B := by
  rintro ⟨y, z⟩ x hp
  change 0 < (gate ht).prob y x * (F (index y)).prob z x at hp
  have hy := pos_of_mul_pos_left hp ((F (index y)).nonneg z x)
  have hz := pos_of_mul_pos_right hp ((gate ht).nonneg y x)
  obtain ⟨hi, hw⟩ := record_support (gates (fun _ => 1)) ht x y hy
  change {index y + 1} + (F (index y)).lengths z = B
  rw [hc _ hi hw z x hz, Multiset.singleton_add, Multiset.cons_erase (ha _ hi hw)]

/-- Every multiset construction yields an actual analytic likelihood. -/
theorem Uses.realized (hu : Uses L B v) :
    ∃ e : Experiment, Built L e ∧ e.complete B ∧ e.info = v := by
  induction hu with
  | done =>
    exact ⟨Experiment.empty, .done, fun _ _ _ => rfl, Experiment.empty_info⟩
  | @block B w c t ht ha _ ih =>
    have hs (j : ℕ) : ∃ e : Experiment, Built L e ∧
        (j < L → 0 < w j → e.complete (B.erase (j + 1)) ∧ e.info = c j) := by
      by_cases h : j < L ∧ 0 < w j
      · obtain ⟨e, he, hc, hv⟩ := ih j h.1 h.2
        exact ⟨e, he, fun _ _ => ⟨hc, hv⟩⟩
      · exact ⟨Experiment.empty, .done, fun hj hp => False.elim (h ⟨hj, hp⟩)⟩
    choose F hf hnext using hs
    refine ⟨_, Built.block ht F hf, bind_complete ht F ha
      (fun j hj hp => (hnext j hj hp).1), ?_⟩
    rw [bind_info, unit_information ht]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rcases (ht.law.nonneg j (mem_range.mp hj)).eq_or_lt with hz | hp
    · simp [← hz]
    rw [(hnext j (mem_range.mp hj) hp).2]

/-- The observed count of calls is exact on every possible record. -/
def exactBudget (e : Experiment) (m : ℕ) : Prop :=
  ∀ y x, 0 < e.prob y x → (e.lengths y).sum = m

theorem Experiment.has_outcome (e : Experiment) : ∃ y, 0 < e.prob y 0 := by
  by_contra! h
  have he : ∑ y, e.prob y 0 ≤ 0 := sum_nonpos fun y _ => h y
  rw [e.total] at he
  exact one_pos.not_ge he

theorem gate_has_duration (ht : Last L w t) (hj : j < L) (hp : 0 < w j) :
    ∃ y : Record t, index y = j ∧ 0 < (gate ht).prob y 0 := by
  by_contra h
  have he : (∑ y : Record t, if index y = j then (gate ht).prob y 0 else 0) ≤ 0 := by
    refine sum_nonpos fun y _ => ?_
    split
    next hy => exact le_of_not_gt fun hf => h ⟨y, hy, hf⟩
    next => exact le_rfl
  have hh : (∑ y : Record t, if index y = j then (gate ht).prob y 0 else 0) = w j :=
    duration_zero ht (gates_origin L (fun _ => 1)) hj
  exact hp.not_ge (hh.symm.trans_le he)

/-- A nominal budget constraint already suffices for the upper bound. -/
theorem Experiment.Built.earns {e : Experiment} (he : Built L e)
    (hb : ∀ y, 0 < e.prob y 0 → (e.lengths y).sum = m) :
    Earns L m e.info := by
  induction he generalizing m with
  | done =>
    have hz : 0 = m := hb () zero_lt_one
    rw [← hz, Experiment.empty_info]
    exact .done
  | @block t w ht F _ ih =>
    have hs (j : ℕ) (hj : j < L) (hp : 0 < w j)
        (z : (F j).Ω) (hz : 0 < (F j).prob z 0) :
        j + 1 + ((F j).lengths z).sum = m := by
      obtain ⟨y, rfl, hy⟩ := gate_has_duration ht hj hp
      have h := hb ⟨y, z⟩ (mul_pos hy hz)
      change (({index y + 1} : Multiset ℕ) + (F (index y)).lengths z).sum = m at h
      rwa [Multiset.sum_add, Multiset.sum_singleton] at h
    have hw : Feasible L m w := by
      refine ⟨ht.law, fun j hj hp => ?_⟩
      obtain ⟨z, hz⟩ := (F j).has_outcome
      exact (Nat.le_add_right _ _).trans_eq (hs j hj hp z hz)
    rw [bind_info]
    refine Earns.block (continuation := fun j => (F j).info) hw fun j hj hp => ?_
    refine ih j fun z hz => ?_
    rw [← hs j hj hp z hz, Nat.add_sub_cancel_left]

theorem inventory_experiment (q : ℕ) (hr : r < L) :
    ∃ e : Experiment, Built L e ∧ e.complete (inventory L q r) ∧
      exactBudget e (q * L + r) ∧
      e.info = ((q : ℝ) * L + r) * L - (r : ℝ) * ((L : ℝ) - r) / ((q : ℝ) + 1) := by
  obtain ⟨e, he, hc, hv⟩ := (inventory_uses q hr).realized
  refine ⟨e, he, hc, fun y x hp => ?_, hv.trans (stopped_eq q hr)⟩
  rw [hc y x hp, inventory_sum]

theorem filter_optimum (hL : 0 < L) (m : ℕ) :
    IsGreatest {v | ∃ e : Experiment, Built L e ∧ exactBudget e m ∧ e.info = v}
      (stopped L m) := by
  constructor
  · obtain ⟨e, he, _, hb, hv⟩ := inventory_experiment (m / L) (Nat.mod_lt m hL)
    rw [decompose] at hb
    rw [← stopped_eq (m / L) (Nat.mod_lt m hL), decompose] at hv
    exact ⟨e, he, hb, hv⟩
  · rintro _ ⟨e, he, hb, rfl⟩
    exact (he.earns (fun y => hb y 0)).le


end QuantumLearning.StopCap
end

end Papers.quantum_learning_and_measurement
