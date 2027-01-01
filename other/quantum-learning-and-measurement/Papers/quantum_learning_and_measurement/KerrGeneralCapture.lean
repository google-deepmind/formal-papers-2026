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

public import Papers.quantum_learning_and_measurement.KerrPolarClock

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# General finite proper-time capture, including the Carter latitude equation
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology

variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

/-- `metric` is given by `r^2 + a^2 * y^2`. -/
def metric (a r y : ℝ) := r^2 + a^2 * y^2

theorem capture {w : ℝ} (p : Permit a R e l q) (u : Data a e l q x w) :
    0 < e-a*l/(2*horizon a) ∧
    ∃ (T : ℝ) (r v y k : ℝ → ℝ), T ∈ Ioc 0 (limitTime a R) ∧
      r 0 = R ∧ y 0 = x ∧ k 0 = w ∧ r T = horizon a ∧ Passes a R r v ∧
      (∀ t ∈ Ico 0 T, horizon a < r t) ∧
      ∀ t ∈ Icc 0 T, v t < 0 ∧ y t ^ 2 ≤ 1 ∧
        HasDerivAt r (v t) t ∧ HasDerivAt y (k t / metric a (r t) (y t)) t ∧
        (metric a (r t) (y t))^2 * (v t)^2 = radial a e l q (r t) ∧
        k t ^ 2 = polar (flattening a e) l q (y t ^ 2) := by
  obtain ⟨s,b,v,d,c,g,h,j,r,n⟩ := angular_chart p u
  let y := distanceAngle a R e l q b
  let x₀ := path s a R e l q y
  have small : ∀ i ∈ Icc 0 (length a R), y i ^ 2 ≤ 1 :=
    fun i hi => g i (d.cv.ordConnected.out d.zero d.last hi)
  have at₀ : x₀ 0 = 0 := solve_zero (lapse_ok d c)
  refine ⟨future_generator p,arrival a R e l q y,position s a R e l q y,speed s a R e l q y,
    y ∘ x₀,fun t => v (minoClock a R e l q (x₀ t)),⟨arrival_pos p d c,on_time p d c small⟩,
    at_start d c,?_,?_,arrives d c,through p d c small,fun _ => exterior p d c,?_⟩
  · rw [Function.comp_apply,at₀]
    exact r
  · change v (minoClock a R e l q (x₀ 0)) = w
    rw [at₀,minoClock,prim_zero,n]
  · intro t ht
    obtain ⟨_,hx,eq⟩ := clock p d c ht
    exact ⟨inward p d c ht,g _ hx,radial_deriv p d c ht,
      angular_proper d c hx eq (h _ hx),compatible p d c ht,j _ hx⟩

theorem every_profile (p : Permit a R e l q) (c : Continuous z)
    (b : ∀ y ∈ Icc 0 (length a R), z y ^ 2 ≤ 1) :
    ∃ (s : Set ℝ), Interval a R e l q s ∧
      Passes a R (position s a R e l q z) (speed s a R e l q z) ∧
      ∀ {r v : ℝ → ℝ} {T : ℝ}, Arc a R e l q z r v T →
        ∀ t ∈ Icc 0 T, t ≤ arrival a R e l q z ∧
          position s a R e l q z t = r t ∧ speed s a R e l q z t = v t := by
  obtain ⟨s,d⟩ := covers p
  exact ⟨s,d,through p d c.continuousOn b,fun f _ => arc_extension p d c.continuousOn f⟩

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
