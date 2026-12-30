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

public import Papers.quantum_learning_and_measurement.LearnBridgeCellAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ordered matrix products of the cell averages
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh Probe Volterra
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {M : Bath E a} {r : Cells n m} {x : Times n}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {N : Bath F a}

/-- `boxMean` is given by `(volume.real (box T r))⁻¹ • ∫ t in box T r, A t`. -/
def boxMean (T : ℝ) (r : Cells n m) (A : Times n → ℂ) :=
  (volume.real (box T r))⁻¹ • ∫ t in box T r, A t

/-- `Bath.amplitude` is given by `amp (M.couplings J) M.e M.e`. -/
def Bath.amplitude (M : Bath E a) (J : Letters n) := amp (M.couplings J) M.e M.e

omit [CompleteSpace E] in
theorem Bath.amplitude_measurable (M : Bath E a) (ha : 0 < a) (J : Letters n) :
    Measurable (M.amplitude J) :=
  amp_measurable ha (M.couplings_limited _) (M.couplings_strong _) _ _

omit [CompleteSpace E] in
theorem Bath.amplitude_bound (M : Bath E a) (ha : 0 ≤ a) (J : Letters n) (x : Times n) :
    ‖M.amplitude J x‖ ≤ a^n :=
  amp_size ha (M.couplings_limited _) M.unit.le M.unit.le x

omit [CompleteSpace E] in
theorem Bath.amplitude_integrable (M : Bath E a) (ha : 0 < a) (T : ℝ) (J : Letters n) :
    IntegrableOn (M.amplitude J) (timeCube T n) :=
  integrable_cube T (M.amplitude_measurable ha J).stronglyMeasurable (M.amplitude_bound ha.le J)

omit [CompleteSpace E] in
theorem action_product (A : TimeOps n E) (x : Times n) (w : E) :
    product A x w = act A w x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [product_succ, act]
    change A 0 (x 0) (product (fun i : Fin n => A i.succ) (Fin.tail x) w) = _
    rw [ih]

omit [CompleteSpace E] in
theorem Bath.amplitude_product (M : Bath E a) (J : Letters n) (x : Times n) :
    M.amplitude J x = expect M.e (product (M.couplings J) x) := by
  rw [Probe.expect_apply, action_product]
  rfl

omit [CompleteSpace E] in
theorem scaled_product (D : Fin n → Op E) (c : ℝ) :
    (List.ofFn fun i => c • D i).prod = c^n • (List.ofFn D).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      ih (fun i => D i.succ), smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']

theorem Bath.integral_product (M : Bath E a) (T : ℝ) (J : Letters n) (r : Cells n m) :
    (∫ x in box T r, M.amplitude J x) =
      expect M.e (List.ofFn fun i => ∫ t in cell T (r i), M.field (J i) t).prod := by
  have hi (i) : Integrable (M.couplings J i) (volume.restrict (cell T (r i))) :=
    Probe.Generator.local_integrable (F := M.field (J i)) ⟨M.bochner _, M.bound _⟩ _ _
  rw [box, volume_pi, Measure.restrict_pi_pi]
  simp_rw [M.amplitude_product]
  rw [(expect M.e).integral_comp_comm (product_integrable hi), product_integral hi]
  rfl

theorem Bath.averaged_amplitude (M : Bath E a) (hT : 0 < T) (hm : 0 < m) (J : Letters n)
    (hx : x ∈ box T r) :
    (M.averaged hT m).amplitude J x = boxMean T r (M.amplitude J) := by
  rw [Bath.amplitude_product, boxMean, M.integral_product, box_real hT hm, ← inv_pow,
    ← ContinuousLinearMap.map_smul_of_tower, ← scaled_product]
  refine congrArg (expect M.e) (congrArg List.prod (congrArg List.ofFn ?_))
  funext i
  exact M.stepField_cell hT (mem_box.mp hx i) (J i)


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
