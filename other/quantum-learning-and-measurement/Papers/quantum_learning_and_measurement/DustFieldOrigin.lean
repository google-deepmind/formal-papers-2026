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

public import Papers.quantum_learning_and_measurement.DustFieldOrbitSplit
public import Papers.quantum_learning_and_measurement.DustFieldCentre

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recentring positions and velocities leaves the internal forces unchanged
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate

variable {ι : Type*}

lemma project_sub (b : Basis) (x y : XYZ) (t : ℝ) :
    project b (x-y) t = project b x t - project b y t := by
  simp only [project,Pi.sub_apply,Complex.ofReal_sub,mul_sub,Finset.sum_sub_distrib]

variable [DecidableEq ι]

theorem reframe (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (y u : XYZ) :
    planets s m (fun i => x i-y) = planets s m x ∧
    rates s m (fun i => x i-y) (fun i => v i-u) = rates s m x v ∧
    changes s m (fun i => x i-y) (fun i => v i-u) = changes s m x v := by
  have hp : planets s m (fun i => x i-y) = planets s m x := by
    funext i k t
    simp only [planets,sub_sub_sub_cancel_right]
  refine ⟨hp,?_,?_⟩
  · funext i k t
    simp only [rates,sub_sub_sub_cancel_right]
  funext i k t
  simp only [changes,hp,sub_sub_sub_cancel_right]

/-- `skyTide` is given by `totalTide s (fun i => (m i:ℂ)) (directionsAt x b t) (directionsAt v b
t) (directionsAt (planets s m x) b t) (directionsAt (rates s m x v) b t) (directionsAt (changes s
m x v) b t)`. -/
def skyTide (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (b : Basis) (t : ℝ) :=
  totalTide s (fun i => (m i:ℂ)) (directionsAt x b t) (directionsAt v b t)
    (directionsAt (planets s m x) b t) (directionsAt (rates s m x v) b t)
    (directionsAt (changes s m x v) b t)

theorem projected_source (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ)
    (b : Basis) (t c D : ℝ) :
    sourceAt b s m x v c D field t = skyTide s m x v b t / ((c:ℂ)^4*D) := by
  unfold sourceAt collect skyTide totalTide
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coefficients,field,skyPath,fourth,directionsAt]
  ring

theorem shift_tide (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (b : Basis)
    (t : ℝ) (y u : XYZ) :
    skyTide s m (fun i => x i-y) (fun i => v i-u) b t = skyTide s m x v b t := by
  obtain ⟨ha,hj,hw⟩ := reframe s m x v y u
  have hw0 := snap_balance s m x v b t
  have hj0 := jerk_balance s m x v b t
  rw [skyTide,skyTide,ha,hj,hw]
  unfold totalTide fourth directionsAt
  have ep : (∑ i ∈ s, (m i:ℂ) * project b (changes s m x v i) t) = 0 := hw0
  have eq : (∑ i ∈ s, (m i:ℂ) * project b (rates s m x v i) t) = 0 := hj0
  conv_rhs =>
    rw [← sub_zero (∑ i ∈ s, _),← mul_zero (project b y t),
      ← ep,← sub_zero (_ - _),← mul_zero (4*project b u t),← eq]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [project_sub,project_sub]
  ring

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
