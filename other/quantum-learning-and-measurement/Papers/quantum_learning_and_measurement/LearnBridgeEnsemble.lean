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

public import Papers.quantum_learning_and_measurement.LearnBridgeSinhPower
public import Papers.quantum_learning_and_measurement.LearnBridgeClip

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The finite random first-endpoint law
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Law X} {Q : Law Y} {a u : X → E} {b : Y → E} {r c : ℝ}

open MeasureTheory ProbabilityTheory

omit [Fintype X] in
theorem common_signs [Finite X] (h : ∀ x, ‖u x‖ ≤ 1) :
    ∃ (m : ℕ) (R : Law (Fin m)) (g : Fin m → X → ℝ), Rounded u R g := by
  let _ := Fintype.ofFinite X
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let F : E → X × X → ℝ := fun z p => signTest z (u p.1) * signTest z (u p.2)
  have hi : Integrable F (stdGaussian E) :=
    integrable_pi_iff.mpr fun p => sign_cov_int (h p.1) (h p.2)
  obtain ⟨m, z, w, hw, hs, he⟩ := Block.Cubature.quadrature hi
  let R : Law (Fin m) := ⟨w, hw, hs⟩
  refine ⟨m, R, fun i x => signTest (z i) (u x), fun i x => sign_bound (h x) _, ?_⟩
  intro x y
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X × X => ℝ) (x,y)
  have hh := congrArg L he
  rw [map_sum, ← L.integral_comp_comm hi] at hh
  simp only [map_smul] at hh
  exact hh.trans (sign_cov (u x) (u y))

variable {Z : Type*} [Fintype Z] {R : Law Z} {g : Z → X → ℝ}

theorem mean_square_test (hu : ∀ x, ‖u x‖ ≤ 1) (hf : FrameBound P u r)
    (hr : 0 < r) (h : Rounded u R g) (a : X → E) (v : E) :
    Real.exp (-1) * ‖vector P u (fun x => ⟪a x,v⟫)‖^2 ≤
      R.avg (fun i => ⟪vector P a (g i),v⟫^2) ∧
    R.avg (fun i => ⟪vector P a (g i),v⟫^2) ≤ r * P.avg (fun x => ⟪a x,v⟫^2) := by
  simp_rw [vector_inner, mul_comm (g _ _)]
  exact rounded_bounds h hr hf hu _

theorem mean_vector_norm (ha : ∀ x, ‖a x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hf : FrameBound P u r) (hr : 0 < r) (h : Rounded u R g) :
    R.avg (fun i => ‖vector P a (g i)‖^2) ≤ r := by
  let e := stdOrthonormalBasis ℝ E
  simp_rw [← e.sum_sq_inner_left]
  rw [R.sum_avg]
  refine (sum_le_sum fun i _ => (mean_square_test hu hf hr h a (e i)).2).trans ?_
  rw [← Finset.mul_sum, ← P.sum_avg]
  simp_rw [e.sum_sq_inner_left]
  exact mul_le_of_le_one_right hr.le (P.upper fun x => pow_le_one₀ (norm_nonneg _) (ha x))

/-- `energy` is given by `P.avg (fun x => Q.avg (fun y => ⟪a x,b y⟫^2))`. -/
def energy (P : Law X) (Q : Law Y) (a : X → E) (b : Y → E) :=
  P.avg (fun x => Q.avg (fun y => ⟪a x,b y⟫^2))

theorem mean_vector_energy (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1)
    (hr : 0 < r) (he : energy P Q a b = r)
    (h : Rounded ((spectrum P a).clipped r) R g) :
    3/4 * Real.exp (-1) * r^2 ≤
      R.avg (fun i => Q.avg (fun y => ⟪vector P a (g i),b y⟫^2)) := by
  let A := spectrum P a
  have h₁ (y : Y) :
      Real.exp (-1) * (r * P.avg (fun x => ⟪a x,b y⟫^2) - r^2/4) ≤
        R.avg (fun i => ⟪vector P a (g i),b y⟫^2) := by
    apply le_trans _ (mean_square_test (A.clipped_small hr ha) (A.clipped_frame hr)
      hr h a (b y)).1
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hh := mul_le_of_le_one_right (show 0 ≤ r^2/4 by positivity)
      (show ‖b y‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg _) (hb y))
    linarith only [A.clipped_lower hr (b y), hh]
  rw [R.comm]
  refine le_trans ?_ (Q.mono h₁)
  rw [Q.left, Q.sub, Q.left, Q.const, Q.comm]
  unfold energy at he
  rw [he]
  exact le_of_eq (by ring)

theorem random_endpoint (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1)
    (hr : 0 < r) (he : energy P Q a b = r) :
    ∃ (m : ℕ) (R : Law (Fin m)) (g : Fin m → X → ℝ),
      (∀ i x, |g i x| ≤ 1) ∧ R.avg (fun i => ‖vector P a (g i)‖^2) ≤ r ∧
      3/4 * Real.exp (-1) * r^2 ≤
        R.avg (fun i => Q.avg (fun y => ⟪vector P a (g i),b y⟫^2)) := by
  let A := spectrum P a
  obtain ⟨m, R, g, h⟩ := common_signs (A.clipped_small hr ha)
  exact ⟨m, R, g, h.1, mean_vector_norm ha (A.clipped_small hr ha)
    (A.clipped_frame hr) hr h, mean_vector_energy ha hb hr he h⟩


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
