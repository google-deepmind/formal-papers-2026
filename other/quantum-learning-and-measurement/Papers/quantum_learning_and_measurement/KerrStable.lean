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

public import Papers.quantum_learning_and_measurement.KerrCapture

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Perturbations on the future timelike mass shell
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- The small perturbations can involve all four components. They need not
preserve axial symmetry, the equatorial orbit or zero angular momentum. -/
theorem stable_daughter {b : ℝ} (hb : smallKick b) {X : Type*}
    {F : Filter X} {u : X → Momentum}
    (he : Tendsto (fun x => (u x).e) F (𝓝 (daughter b).e))
    (hl : Tendsto (fun x => (u x).l) F (𝓝 (daughter b).l))
    (hp : Tendsto (fun x => (u x).p) F (𝓝 (daughter b).p))
    (hz : Tendsto (fun x => (u x).z) F (𝓝 (daughter b).z))
    (hm : ∀ᶠ x in F, normSq (u x) = -1) : ∀ᶠ x in F, Captured (u x) := by
  have p := daughter_permit hb
  have d := daughter_state (slow hb)
  have hr : Tendsto (fun x => radialSpeed (u x)) F (𝓝 (radialSpeed (daughter b))) :=
    (hp.const_mul delta).div_const _
  have ht : Tendsto (fun x => futureTime (u x)) F (𝓝 (futureTime (daughter b))) :=
    ((he.const_mul _).sub (hl.const_mul _)).div_const _
  have hq : Tendsto (fun x => (u x).l^2+carter (u x)) F
      (𝓝 ((daughter b).l^2+carter (daughter b))) :=
    (hl.pow 2).add ((hz.const_mul start).pow 2)
  have h₁ : 1-1/(2*start) < (daughter b).e^2 := by
    unfold start
    linarith only [(daughter_energy hb).1]
  have h₂ : (daughter b).l^2 + carter (daughter b) < 1 := by
    simpa [(constants_daughter b).2.1] using (kick_iff (slow hb)).mpr hb
  filter_upwards [hm,ht.eventually (lt_mem_nhds d.future),hr.eventually (gt_mem_nhds d.inwards),
    he.eventually (lt_mem_nhds p.positive),(he.pow 2).eventually (lt_mem_nhds h₁),
    hq.eventually (gt_mem_nhds h₂)] with x hm' ht' hr' he' h₁' h₂'
  exact criterion ⟨hm',ht',hr'⟩ ⟨p.spin,p.start,he',le_of_lt h₁',sq_nonneg _,le_of_lt h₂'⟩

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
