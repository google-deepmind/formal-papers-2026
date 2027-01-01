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

public import Papers.quantum_learning_and_measurement.StopBridgeCapTransmission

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


lemma step_upper (ht : Tree.Whole m (.node d u)) (hc : Tree.Bounded L (.node d u))
    (hq : Weights d.set q) :
    reward L d.set q + (∑ i ∈ d.set, q i * (u i).stopped) ≤
      StopCap.step L m (extend d q) (StopCap.stopped L) := by
  rw [StopCap.step,extend_reward hc.last,extend_sum hc.last q (fun i => StopCap.stopped L (m-i))]
  exact add_le_add le_rfl (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (cap_upper (ht.child hi).2 (hc.child hi)) (hq.nonneg i hi))

lemma unique_rule (hl : 0 < L) (hw : StopCap.Feasible L m w)
    (he : StopCap.stopped L m ≤ StopCap.step L m w (StopCap.stopped L)) :
    ∀ j < L, w j = rule L m j := by
  have hm := StopCap.decompose L m
  have ht := le_antisymm (StopCap.step_le hw) he
  have hf : StopCap.Feasible L (m/L*L+m%L) w := by rwa [hm]
  have hx : StopCap.step L (m/L*L+m%L) w (StopCap.stopped L) =
      StopCap.stopped L (m/L*L+m%L) := by rwa [hm]
  exact StopCap.policy_unique (Nat.mod_lt m hl) hf hx

variable {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ}

lemma given_law {b : Block ℝ} {child : Fin b.count → Layout ℝ} (hp : Given b child w P) :
    IsLaw b.count w := by
  cases hp with
  | @step A _ _ C R hc he hn =>
    have hh (i : Fin b.count) : StopBridge.mass (line 1 (b.output C i)) 0 = w i := by
      simpa only [StopBridge.mass,line,zero_smul] using he i
    refine ⟨fun i hi => ?_,?_⟩
    · exact (b.output_regular C 1 ⟨i,hi⟩).mass_nonneg 0 |>.trans_eq (hh ⟨i,hi⟩)
    rw [← Fin.sum_univ_eq_sum_range]
    exact (sum_congr rfl (fun i _ => (hh i).symm)).trans (b.output_normalized hc 1 0)

theorem physical_unique (hl : 0 < L) (ht : Tree.Whole m (.node d u))
    (hc : Tree.Bounded L (.node d u))
    (hp : Given d.block (fun i => (u (d.atIndex i)).layout) w P)
    (he : StopFilter.information (observe 1 P) = StopCap.stopped L m) :
    ∀ j < L, extend d (d.unload w) j = rule L m j := by
  have hq := d.unload_law (given_law hp)
  have hh := (hp.upper 1).trans_eq
    (Choices.evaluation (fun i => (d.inverse w i).symm) hc.last (fun i => (u i).layout))
  rw [he] at hh
  exact unique_rule hl (extend_feasible hc.last hq ht) (hh.trans (step_upper ht hc hq))

end CoherenceLimit
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
