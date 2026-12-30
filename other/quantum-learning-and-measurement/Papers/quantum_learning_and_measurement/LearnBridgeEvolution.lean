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

public import Papers.quantum_learning_and_measurement.LearnBridgeResponseBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bochner measurability and norm bounds of the ordered ket
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `evolveFrom` is given by `(M.insertions J t).foldl (fun u A => A u) v`. -/
def evolveFrom (M : Bath E a) (J : Letters n) (t : Times n) (v : E) :=
  (M.insertions J t).foldl (fun u A => A u) v

theorem evolve_succ (M : Bath E a) (J : Letters (n + 1)) (t : Times (n + 1)) (v : E) :
    evolveFrom M J t v =
      evolveFrom M (Fin.tail J) (Fin.tail t) (M.field (J 0) (t 0) v) := by
  unfold evolveFrom Bath.insertions
  rw [List.ofFn_succ, List.foldl_cons]
  rfl

theorem evolveFrom_bound (ha : 0 ≤ a) (M : Bath E a) (J : Letters n) (t : Times n) (v : E) :
    ‖evolveFrom M J t v‖ ≤ a^n * ‖v‖ := by
  induction n generalizing v with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ n ih =>
    rw [evolve_succ, pow_succ, mul_assoc]
    exact (ih (Fin.tail J) (Fin.tail t) _).trans (mul_le_mul_of_nonneg_left
      ((M.field _ _).le_of_opNorm_le (M.bound _ _) _) (pow_nonneg ha n))

theorem evolveFrom_strong {Z : Type*} [MeasurableSpace Z] (M : Bath E a)
    (J : Letters n) {t : Z → Times n} {v : Z → E} (ht : Measurable t)
    (hv : StronglyMeasurable v) :
    StronglyMeasurable (fun z => evolveFrom M J (t z) (v z)) := by
  induction n generalizing v with
  | zero => exact hv
  | succ n ih =>
    simp_rw [evolve_succ]
    apply ih (Fin.tail J) (t := fun z => Fin.tail (t z))
    · exact Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp ht
    · have hc : Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact hc.comp_stronglyMeasurable
        (((M.bochner (J 0)).comp_measurable ((measurable_pi_apply (0 : Fin (n+1))).comp ht)).prodMk
            hv)

theorem Bath.evolve_bound (M : Bath E a) (ha : 0 ≤ a) (J : Letters n) (t : Times n) :
    ‖M.evolve J t‖ ≤ a^n := by
  have hh := evolveFrom_bound ha M J t M.e
  rw [M.unit, mul_one] at hh
  exact hh

theorem Bath.evolve_strong (M : Bath E a) (J : Letters n) :
    StronglyMeasurable (M.evolve J) :=
  evolveFrom_strong (t := id) (v := fun _ => M.e) M J measurable_id stronglyMeasurable_const


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
