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

public import Papers.quantum_learning_and_measurement.ReceiverSkyRotation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The change in trajectory satisfies a forced linear equation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

variable {T t A c : ℝ} {E F G : ℝ → ℂ} {x y v u : ℝ → ℂ} {z : ℂ}

lemma vary_forcing (he : Continuous E) (hf : Continuous F)
    (hd : ∀ s, E s - F s = c • G s)
    (hy : ContinuousOn y (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    evolve E y t - evolve F y t = c • evolve G y t := by
  have hv (H : ℝ → ℂ) (h : Continuous H) :
      ContinuousOn (fun s => (t-s) • forcing H y s) (Icc 0 t) := by
    have hc := hy.mono (Icc_subset_Icc_right ht.2)
    unfold forcing pull
    fun_prop
  unfold evolve shear
  rw [← intervalIntegral.integral_sub ((hv E he).intervalIntegrable_of_Icc ht.1)
    ((hv F hf).intervalIntegrable_of_Icc ht.1),← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [forcing,pull,← smul_sub,← sub_mul,hd,smul_mul_assoc,smul_comm (t-s) c]

theorem evolve_increment (he : Continuous E) (hf : Continuous F)
    (hd : ∀ s, E s - F s = c • G s)
    (h : Trajectory vacuum E T x v) (hx : x 0 = z) (hv : v 0 = 0)
    (g : Trajectory vacuum F T y u) (hy : y 0 = z) (hu : u 0 = 0)
    (ht : t ∈ Icc 0 T) :
    x t - y t = evolve E (x-y) t + c • evolve G y t := by
  rw [motion_eq h he hx hv ht,motion_eq g hf hy hu ht,add_sub_add_left_eq_sub,
    ← evolve_sub he (path_continuous h) (path_continuous g) ht,
    ← vary_forcing he hf hd (path_continuous g) ht]
  abel

lemma trajectory_size (e : Small E T A) (hs : T ^ 2 * A ≤ 1 / 2)
    (h : Trajectory vacuum E T x v) (hx : x 0 = z) (hv : v 0 = 0) (ht : t ∈ Icc 0 T) :
    ‖x t-z‖ ≤ (T^2*A)*(2*‖z‖) := by
  rw [motion_eq h e.field hx hv ht,add_sub_cancel_left]
  exact evolve_bound e.bound (by positivity) e.size (e.separation_bound hs h hx hv) ht

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
