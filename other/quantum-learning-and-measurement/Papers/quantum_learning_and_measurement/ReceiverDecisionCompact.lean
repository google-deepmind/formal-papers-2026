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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionAffinity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Maximizing the affinity over acceptable laws
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {A : Type*} [Fintype A]

theorem laws_compact : IsCompact {p : A → ℝ | Law p} := by
  refine (isCompact_Icc (a := (0:A → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have h : IsClosed {p : A → ℝ | ∀ a, 0 ≤ p a} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    exact h.inter (isClosed_eq (by fun_prop : Continuous (fun p : A → ℝ => ∑ i, p i))
      continuous_const)
  · intro p hp
    exact ⟨hp.1,Law.le_one hp⟩

theorem valid_compact : IsCompact {p : Pair A | Valid p} :=
  laws_compact.prod laws_compact

theorem affinity_continuous :
    Continuous (fun p : Pair A => affinity p.1 p.2) := by
  unfold affinity
  fun_prop

theorem max_affinity {G : Set (Pair A)} (hg : IsClosed G)
    {x : Pair A} (hx : x ∈ G) (hl : Valid x) :
    ∃ y ∈ G, Valid y ∧ ∀ z ∈ G, Valid z → affinity z.1 z.2 ≤ affinity y.1 y.2 := by
  obtain ⟨y,⟨hy,h'⟩,hmax⟩ := (valid_compact.inter_right hg).exists_isMaxOn
    ⟨x,hl,hx⟩ affinity_continuous.continuousOn
  exact ⟨y,h',hy,fun _ hz hu => hmax ⟨hu,hz⟩⟩

theorem arbitrary_count {a b : ℝ} (h : ∀ n : ℕ, 0 < n → a ≤ b+1/Real.sqrt n) : a ≤ b := by
  by_contra! hn
  have he : 0 < a-b := sub_pos.mpr hn
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/(a-b))^2)
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (sq_nonneg _) hn
  have hb : 1/(a-b) < Real.sqrt n := (Real.lt_sqrt_of_sq_lt hn)
  have hl : 1/Real.sqrt n < a-b := by
    rwa [div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ he]
  linarith only [h n (Nat.cast_pos.mp hp),hl]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
