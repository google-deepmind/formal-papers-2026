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

public import Papers.quantum_learning_and_measurement.DustPath

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniqueness of both the position and velocity histories
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

variable {E x y v u : ℝ → ℂ} {T A : ℝ} {b : ℂ}

theorem path_continuous (h : Trajectory vacuum E T x v) : ContinuousOn x (Icc 0 T) :=
  fun t ht => (h.position t ht).continuousAt.continuousWithinAt

theorem motion_eq (h : Trajectory vacuum E T x v) (he : Continuous E)
    (hx : x 0 = b) (hv : v 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t = b + evolve E x t := by
  have hh := integrated_motion h he ht
  rw [hx,hv,smul_zero,add_zero] at hh
  exact sub_eq_iff_eq_add'.mp hh

/-- `restrictPath` is given by `⟨_,(path_continuous h).domRestrict⟩`. -/
def restrictPath (h : Trajectory vacuum E T x v) : Paths T :=
  ⟨_,(path_continuous h).domRestrict⟩

theorem Small.fixed (e : Small E T A) (h : Trajectory vacuum E T x v)
    (hx : x 0 = b) (hv : v 0 = 0) :
    Function.IsFixedPt (e.advance b) (restrictPath h) := by
  apply ContinuousMap.ext
  intro t
  have hc : EqOn (liftPath e.duration (restrictPath h)) x (Icc 0 T) :=
    fun _ ht => lift_inside _ _ ht
  change b + evolve E (liftPath e.duration (restrictPath h)) t = x t
  rw [evolve_congr E hc t.property]
  exact (motion_eq h e.field hx hv t.property).symm

theorem velocity_eq (h : Trajectory vacuum E T x v) (he : Continuous E)
    (hv : v 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    v t = impulse (forcing E x) t := by
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hx := (path_continuous h).mono hs
  have hc : ContinuousOn (forcing E x) (Icc 0 t) := by unfold forcing pull; fun_prop
  have hd : ∀ r ∈ uIcc 0 t, HasDerivAt v (forcing E x r) r := by
    rw [uIcc_of_le ht.1]
    intro r hr
    simpa only [vacuum,zero_add,forcing] using h.acceleration r (hs hr)
  rw [impulse,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc ht.1),hv,sub_zero]

theorem Small.unique (e : Small E T A)
    (h : Trajectory vacuum E T x v) (g : Trajectory vacuum E T y u)
    (hx : x 0 = y 0) (hv : v 0 = 0) (hu : u 0 = 0) :
    EqOn x y (Icc 0 T) ∧ EqOn v u (Icc 0 T) := by
  have he := (e.contraction (y 0)).fixedPoint_unique' (e.fixed h hx hv) (e.fixed g rfl hu)
  have hs : EqOn x y (Icc 0 T) :=
    fun t ht => congrArg (fun f : Paths T => f ⟨t,ht⟩) he
  refine ⟨hs,fun t ht => ?_⟩
  rw [velocity_eq h e.field hv ht,velocity_eq g e.field hu ht]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hst
  rw [forcing,forcing,hs (Icc_subset_Icc_right ht.2 hst)]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
