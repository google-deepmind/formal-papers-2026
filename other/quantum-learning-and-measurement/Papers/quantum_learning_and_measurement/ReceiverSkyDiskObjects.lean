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

public import Papers.quantum_learning_and_measurement.ReceiverSkyUncertainOdds
public import Papers.quantum_learning_and_measurement.ReceiverSkyVirgo

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Which missing masses can exactly imitate a given contrast?
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver Metric

/-- `skyWithUnknown` is given by `{t | ∃ c ∈ directions s m d, skyAction (C+c) = t}`. -/
def skyWithUnknown {ι : Type} (C : ℂ) (s : Finset ι) (m d : ι → ℝ) : Set (Tape Times) :=
  {t | ∃ c ∈ directions s m d, skyAction (C+c) = t}

theorem unknown_eq {ι : Type} (C : ℂ) (s : Finset ι) (m d : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hd : ∀ i ∈ s, 0 < d i) :
    skyWithUnknown C s m d = uncertainSky C (skyRadius s m d) := by
  ext t
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨C+c,by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      using (possible_disk s m d hm hd c).mp hc,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x-C,(possible_disk s m d hm hd _).mpr
      (by simpa only [mem_closedBall,dist_eq_norm] using hx),by rw [add_sub_cancel]⟩

theorem unknown_indistinct {ι : Type} (A B : ℂ) (s : Finset ι) (m d : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hd : ∀ i ∈ s, 0 < d i) :
    (∃ t, t ∈ skyWithUnknown A s m d ∧ t ∈ skyWithUnknown B s m d) ↔
      ‖B-A‖ ≤ 2 * skyRadius s m d := by
  rw [unknown_eq A s m d hm hd,unknown_eq B s m d hm hd,two_mul]
  exact indistinct_skies A B (radius_nonneg s m d hm hd) (radius_nonneg s m d hm hd)

/-- The two alternative directions belong to different candidate skies. -/
def withBody (A : ℂ) (m d : ℝ) :=
  skyWithUnknown A ({()} : Finset Unit) (fun _ => m) (fun _ => d)

theorem body_indistinct (A B : ℂ) {m d : ℝ} (hm : 0 ≤ m) (hd : 0 < d) :
    (∃ t, t ∈ withBody A m d ∧ t ∈ withBody B m d) ↔
      ‖B-A‖ * d^3 ≤ 3 * gmSun * m := by
  unfold withBody
  rw [unknown_indistinct A B _ _ _ (fun _ _ => hm) (fun _ _ => hd)]
  simp only [skyRadius,Finset.sum_singleton,favorable,strength]
  have e : (2:ℝ) * (3/2 * (gmSun*m / d^3)) = 3 * gmSun * m / d^3 := by ring
  rw [e,le_div_iff₀ (by positivity : 0 < d^3)]

theorem same_direction_no_change (A B z : ℂ) (m d : ℝ) :
    (B + source m d z) - (A + source m d z) = B-A := by abel

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
