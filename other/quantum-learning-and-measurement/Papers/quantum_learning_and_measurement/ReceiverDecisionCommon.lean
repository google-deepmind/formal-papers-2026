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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionTranslate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The most similar acceptable pair for a common, unrestricted background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype A]
variable {R : Sensor E A} {e : E} {N : Submodule ℝ E} {G : Set (Pair A)}

theorem common_background (hc : Convex ℝ G) (hg : IsClosed G) (h : meets R e N G) :
    ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2 := by
  obtain ⟨p,hp,hl,hm⟩ := max_affinity hg (h _ N.zero_mem)
    ⟨R.normalized _,R.normalized _⟩
  refine ⟨p,hp,hl,?_⟩
  have hb (z : E) (hz : z ∈ N) :
      Real.arccos (affinity p.1 p.2) ≤ clip ‖e-z‖ := by
    have hu := Real.arccos_le_arccos (translated hc h hm hz)
    rwa [Real.arccos_cos (x:=clip ‖e-z‖) (le_min (norm_nonneg _) (by positivity))
      ((min_le_right _ (π/2)).trans (by linarith [Real.pi_pos]))] at hu
  have hd : Real.arccos (affinity p.1 p.2) ≤ separation e N := by
    apply le_min _ ((hb 0 N.zero_mem).trans (min_le_right _ _))
    rw [Metric.le_infDist (show (N : Set E).Nonempty from ⟨0,N.zero_mem⟩)]
    intro z hz
    rw [dist_eq_norm]
    exact (hb z hz).trans (min_le_left _ _)
  have ha := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
    ((angle_range e N).2.trans (by linarith [Real.pi_pos])) hd
  rwa [Real.cos_arccos (by linarith [affinity_nonneg p.1 p.2]) (affinity_le hl.1 hl.2)] at ha

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
