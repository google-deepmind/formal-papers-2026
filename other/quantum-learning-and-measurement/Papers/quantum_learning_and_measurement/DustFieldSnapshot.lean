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

public import Papers.quantum_learning_and_measurement.DustFieldSky

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The four derivatives at an individual epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


theorem local_deriv {x : Track} {t : ℝ} (h : LocalTrack x t) (m : ℂ) :
    HasDerivAt (moment m x) (first m x t) t ∧
    HasDerivAt (first m x) (strain m x t) t ∧
    HasDerivAt (strain m x) (third m x t) t ∧
    HasDerivAt (third m x) (2 * field m x t) t := by
  have hz := h.position
  have hv := h.velocity
  have ha := h.acceleration
  have hj := h.jerk
  refine ⟨?_,?_,?_,?_⟩
  · convert (hz.mul hz).const_mul m using 1
    · funext u; simp only [moment,pow_two,Pi.mul_apply]
    · unfold first; ring
  · convert (hz.mul hv).const_mul (2*m) using 1
    · rfl
    · unfold strain; ring
  · convert ((hv.mul hv).fun_add (hz.mul ha)).const_mul (2*m) using 1
    · funext u; simp only [strain,pow_two,Pi.mul_apply]
    · unfold third; ring
  · have hw := ((hv.mul ha).const_mul (3:ℂ)).fun_add (hz.mul hj)
    convert hw.const_mul (2*m) using 1
    · funext u
      simp only [third,Pi.mul_apply]
      ring
    · unfold field; ring

variable {ι : Type*} {t : ℝ}

theorem sum_at (s : Finset ι) (m : ι → ℂ) {x : ι → Track} (h : ∀ i ∈ s, LocalTrack (x i) t) :
    HasDerivAt (collect s m x moment) (collect s m x first t) t ∧
    HasDerivAt (collect s m x first) (collect s m x strain t) t ∧
    HasDerivAt (collect s m x strain) (collect s m x third t) t ∧
    HasDerivAt (collect s m x third) (2*collect s m x field t) t := by
  refine ⟨?_,?_,?_,?_⟩
  · exact HasDerivAt.fun_sum (fun i hi => (local_deriv (h i hi) (m i)).1)
  · exact HasDerivAt.fun_sum (fun i hi => (local_deriv (h i hi) (m i)).2.1)
  · exact HasDerivAt.fun_sum (fun i hi => (local_deriv (h i hi) (m i)).2.2.1)
  · rw [collect,Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun i hi => (local_deriv (h i hi) (m i)).2.2.2)

variable [DecidableEq ι] {bodies : Finset ι} {m : ι → ℝ} {x v : ι → XYZ}

/-- `sourceAt` is given by `collect bodies (coefficients m c D) (skyPath b bodies m x v)`. -/
def sourceAt (b : Basis) (bodies : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (c D : ℝ) :=
  collect bodies (coefficients m c D) (skyPath b bodies m x v)

theorem at_epoch (b : Basis) (h : Dynamics bodies m x v t) (c D : ℝ) :
    let source := sourceAt b bodies m x v c D
    HasDerivAt (source moment) (source first t) t ∧
    HasDerivAt (source first) (source strain t) t ∧
    HasDerivAt (source strain) (source third t) t ∧
    HasDerivAt (source third) (2*source field t) t :=
  sum_at bodies _ (fun _ hi => projected_at b h hi)

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
