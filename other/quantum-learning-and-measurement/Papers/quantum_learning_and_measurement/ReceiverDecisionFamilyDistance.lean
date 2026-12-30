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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionFamilySupport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The least distinguishable waveform after removal of the common background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Family

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {N : Submodule ℝ E}


/-- `least` is given by `Metric.infDist 0 (N.mkQ '' S)`. -/
def least (S : Set E) (N : Submodule ℝ E) := Metric.infDist 0 (N.mkQ '' S)

/-- `Small` is given by `∀ e ∈ S, Metric.infDist e (N : Set E) ≤ π/2`. -/
def Small (S : Set E) (N : Submodule ℝ E) : Prop :=
  ∀ e ∈ S, Metric.infDist e (N : Set E) ≤ π/2

theorem lower (N : Submodule ℝ E) {e : E} (h : e ∈ S) :
    least S N ≤ Metric.infDist e (N : Set E) := by
  rw [← quotient_distance,← dist_zero_left]
  exact Metric.infDist_le_dist_of_mem (mem_image_of_mem N.mkQ h)

theorem greatest {r : ℝ} (hs : S.Nonempty)
    (h : ∀ e ∈ S, r ≤ Metric.infDist e (N : Set E)) : r ≤ least S N := by
  apply (Metric.le_infDist (hs.image N.mkQ)).mpr
  rintro _ ⟨e,he,rfl⟩
  rw [dist_zero_left,quotient_distance]
  exact h _ he

theorem phase_family (N : Submodule ℝ E) (hc : Convex ℝ S) :
    ∃ L : Phase E, Rejects L N ∧ ∀ e ∈ S, least S N ≤ L.eval e := by
  obtain ⟨g,hg,h⟩ := support _ (hc.linear_image N.mkQ)
  refine ⟨⟨g.comp N.mkQ, fun z => (hg _).trans (Submodule.Quotient.norm_mk_le N z)⟩,
    fun x hx => ?_,fun e he => h _ (mem_image_of_mem N.mkQ he)⟩
  change g (N.mkQ x) = _
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero N).mpr hx,map_zero]

theorem phase_interval {L : Phase E} (h : Rejects L N) (hs : Small S N)
    (ha : ∀ e ∈ S, least S N ≤ L.eval e) {e : E} (he : e ∈ S) :
    L.eval e ∈ Icc (least S N) (π/2) :=
  ⟨ha _ he,((le_abs_self _).trans (phase_le L h _)).trans (hs e he)⟩

end QuantumLearning.Receiver.Decision.Family


end

end Papers.quantum_learning_and_measurement
