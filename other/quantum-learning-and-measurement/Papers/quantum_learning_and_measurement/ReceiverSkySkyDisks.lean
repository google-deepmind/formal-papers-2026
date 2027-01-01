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

public import Papers.quantum_learning_and_measurement.ReceiverSkyFamilyEquality
public import Papers.quantum_learning_and_measurement.ReceiverSkyUnseen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two bounded errors add in the worst case for a static sky comparison
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver Metric

/-- Known prediction C plus an arbitrary projected error of radius r. -/
def uncertainSky (C : ℂ) (r : ℝ) : Set (Tape Times) :=
  skyAction '' closedBall C r

theorem sky_nonempty (C : ℂ) {r : ℝ} (hr : 0 ≤ r) : (uncertainSky C r).Nonempty :=
  (nonempty_closedBall.mpr hr).image _

theorem split_error {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (z : ℂ) (hz : ‖z‖ ≤ r + s) :
    ∃ x y : ℂ, ‖x‖ ≤ r ∧ ‖y‖ ≤ s ∧ y-x=z := by
  by_cases hp : r+s=0
  · rw [hp,norm_le_zero_iff] at hz
    exact ⟨0,0,by simpa using hr,by simpa using hs,by simp [hz]⟩
  have hn : 0 < r+s := lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm hp)
  have h (t : ℝ) (ht : 0 ≤ t) : ‖(t/(r+s)) • z‖ ≤ t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht hn.le)]
    exact (mul_le_mul_of_nonneg_left hz (div_nonneg ht hn.le)).trans (div_mul_cancel₀ _ hp).le
  refine ⟨-((r/(r+s)) • z),(s/(r+s)) • z,?_,h _ hs,?_⟩
  · rw [norm_neg]; exact h _ hr
  · rw [sub_neg_eq_add,← add_smul,← add_div,add_comm s r,div_self hp,one_smul]

theorem disk_gap (A B : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    gaps (uncertainSky A r) (uncertainSky B s) = uncertainSky (B-A) (r+s) := by
  ext e
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    refine ⟨b-a,?_,map_sub _ _ _⟩
    rw [mem_closedBall,dist_eq_norm,show b-a-(B-A) = (b-B)-(a-A) by abel]
    rw [mem_closedBall,dist_eq_norm] at ha hb
    exact (norm_sub_le _ _).trans ((add_le_add hb ha).trans_eq (add_comm _ _))
  · rintro ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_eq_norm] at hz
    obtain ⟨x,y,hx,hy,h⟩ := split_error hr hs _ hz
    refine ⟨_,⟨A+x,?_,rfl⟩,_,⟨B+y,?_,rfl⟩,?_⟩
    · rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    · rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    · rw [← map_sub];congr 1
      rw [show B+y-(A+x) = B-A+(y-x) by abel,h,add_sub_cancel]

theorem disk_convex (A : ℂ) (r : ℝ) : Convex ℝ (uncertainSky A r) :=
  (convex_closedBall A r).linear_image skyAction

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
