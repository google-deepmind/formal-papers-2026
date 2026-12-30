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

public import Papers.quantum_learning_and_measurement.LearnBridgeJoint
public import Papers.quantum_learning_and_measurement.LearnBridgeMixture

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact conditional beta law

The weighted angular readout in each layer is a positive mixture of
beta laws indexed by the count K. The weights have the binomial K
marginal and the measured layer marginal. The empty complement case
is represented by a point mass at one.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {ρ Q : Mat D} {v : Vec D} {t i : ℕ}

/-- `directionValue` is given by `mass Q (gram u.val)`. -/
def directionValue (Q : Mat D) (u : CircleGrid D i) := mass Q (gram u.val)

/-- `directionLaw` is given by `((surface D i).withDensity (fun u => ENNReal.ofReal (angularWeight
t i ρ u))).map (directionValue Q)`. -/
def directionLaw (t i : ℕ) (Q ρ : Mat D) :=
  ((surface D i).withDensity (fun u => ENNReal.ofReal (angularWeight t i ρ u))).map
    (directionValue Q)

omit [Nonempty D] in
omit [DecidableEq D] in
theorem value_meas (Q : Mat D) : Measurable (directionValue (i := i) Q) := by
  classical
  exact ((Lower.pairL Q).continuous.comp (continuous_gram.comp continuous_subtypeVal)).measurable

theorem direction_finite (t i : ℕ) (Q : Mat D) (hρ : Mixed ρ) :
    IsFiniteMeasure (directionLaw t i Q ρ) := by
  rw [← integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ)), directionLaw,
    integrable_map_measure continuous_const.aestronglyMeasurable (value_meas Q).aemeasurable,
    integrable_withDensity_iff_integrable_smul'
      (angularWeight_continuous t i ρ).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (angularWeight_nonneg t i hρ _),
    smul_eq_mul, mul_one]
  exact compact_int (angularWeight_continuous t i ρ)

omit [Nonempty D] in
theorem direction_bound (t i : ℕ) (hq : IsStarProjection Q) (ρ : Mat D) :
    OnUnit (directionLaw t i Q ρ) := by
  rw [OnUnit, directionLaw, ae_map_iff (p := fun x : ℝ => x ∈ Set.Icc 0 1)
    (value_meas Q).aemeasurable measurableSet_Icc]
  exact ae_of_all _ fun u => event_bounds hq (unit_gram u)

/-- `shape` is given by `k.val + (i+1)`. -/
def shape (i : ℕ) (k : Fin (t + 1)) := k.val + (i+1)

omit [Nonempty D] in
theorem count_group (Q ρ : Mat D) (t i : ℕ) (f : ℕ → ℝ) :
    ∑ S : Finset (Fin t), f S.card * joint Q ρ i S =
    ∑ k : Fin (t+1), f k.val * countProb Q ρ t i k.val := by
  let c := fun S : Finset (Fin t) => (⟨S.card, Nat.lt_succ_of_le
    (by simpa only [Fintype.card_fin] using card_le_univ S)⟩ : Fin (t+1))
  rw [← sum_fiberwise univ c]
  apply sum_congr rfl
  intro k _
  have he : univ.filter (fun S => c S = k) = powersetCard k.val (univ : Finset (Fin t)) := by
    ext S
    simp [mem_powersetCard, Fin.ext_iff, c]
  rw [he, countProb, Finset.mul_sum]
  apply sum_congr rfl
  intro S hs
  rw [(mem_powersetCard.mp hs).2]

theorem direction_transform (t i : ℕ) (hv : ‖v‖ = 1) (hρ : Mixed ρ) :
    TransformIdentity (directionLaw t i (ray v) ρ) (area D i+t)
      (shape (t := t) i) (fun k => countProb (ray v) ρ t i k.val) := by
  intro s hs
  have hm : Measurable (fun x : ℝ => (1-s*x)⁻¹^(area D i+t)) := by fun_prop
  rw [directionLaw, integral_map (value_meas _).aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (angularWeight_continuous t i ρ).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (angularWeight_nonneg t i hρ _), smul_eq_mul,
    mul_comm (angularWeight _ _ _ _)]
  exact (angular_count_transform t i ρ hv hs.le).trans
    (count_group (ray v) ρ t i (fun k => (1-s)⁻¹ ^ (k+(i+1))))

theorem conditional_beta (t i : ℕ) (hv : ‖v‖ = 1) (hρ : Mixed ρ) :
    directionLaw t i (ray v) ρ =
      betaMix (area D i+t) (shape (t := t) i)
        (fun k => countProb (ray v) ρ t i k.val) := by
  have := direction_finite t i (ray v) hρ
  have hq := ray_projection hv
  have harea : i+1 ≤ area D i := Nat.le_mul_of_pos_left _ Fintype.card_pos
  apply beta_identity (direction_bound t i hq ρ) (by omega) _ _ _ (direction_transform t i hv hρ)
  · intro k
    unfold shape
    omega
  · intro k
    unfold shape
    omega
  · intro k
    exact sum_nonneg fun S _ => joint_nonneg hq hρ _ S


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
