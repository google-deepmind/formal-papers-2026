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

public import Papers.quantum_learning_and_measurement.LearnBridgeSingleAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Comparing two averaged moments on ordered rectangles
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh
variable {m : ℕ} {r : Cells n m} {F G H : Times n → ℂ}
variable {R : Relations n} {A B : Times n → ℂ}

/-- `regionError` is given by `restricted R (fun x => ‖F x - G x‖)`. -/
def regionError (R : Relations n) (F G : Times n → ℂ) :=
  restricted R (fun x => ‖F x - G x‖)

theorem region_nonneg (R : Relations n) (F G : Times n → ℂ) (x : Times n) :
    0 ≤ regionError R F G x :=
  restricted_nonneg R (fun _ => norm_nonneg _) x

theorem region_integrable (R : Relations n) (hf : IntegrableOn F (timeCube T n))
    (hg : IntegrableOn G (timeCube T n)) :
    IntegrableOn (regionError R F G) (timeCube T n) :=
  (Integrable.sub hf hg).norm.indicator (allowed_measurable R)

theorem region_mass {R : Relations n} (hT : 0 < T) (hr : Function.Injective r)
    (ho : Ordered R r) (F G : Times n → ℂ) :
    mass T (regionError R F G) m r = ∫ x in box T r, ‖F x - G x‖ :=
  setIntegral_congr_fun (box_measurable _ _) fun _ hx =>
    Set.indicator_of_mem ((order_box hT hr hx R).mpr ho) (fun x => ‖F x-G x‖)

theorem ordered_means (hT : 0 < T) (hm : 0 < m) (hr : Function.Injective r)
    (hf : IntegrableOn F (box T r)) (hg : IntegrableOn G (box T r))
    (ha : ∀ x ∈ box T r, A x = boxMean T r F)
    (hb : ∀ x ∈ box T r, B x = boxMean T r G) :
    mass T (regionError R A B) m r ≤ mass T (regionError R F G) m r := by
  refine restrict_mass hT hr (mass_nonneg (region_nonneg R F G) _ _ _) ?_
  intro ho
  rw [region_mass hT hr ho]
  refine le_trans (le_of_eq ?_) (mean_difference hT hm hf hg)
  exact setIntegral_congr_fun (box_measurable _ _) fun x hx => by
    simp only [ha x hx, hb x hx]

theorem region_partition (hT : 0 < T) (hm : 0 < m) (R : Relations n)
    (hf : IntegrableOn F (timeCube T n)) (hg : IntegrableOn G (timeCube T n)) :
    overTime T R (fun x => F x-G x) = ∑ r : Cells n m, mass T (regionError R F G) m r :=
  cube_integral hT hm (region_integrable R hf hg)

theorem region_bound {c : ℝ} (R : Relations n) (ha : ∀ x, ‖A x‖ ≤ c) (hb : ∀ x, ‖B x‖ ≤ c)
    (x : Times n) : regionError R A B x ≤ 2*c := by
  have hc := (norm_nonneg (A 0)).trans (ha _)
  exact restricted_le R (fun t => (norm_sub_le _ _).trans
    ((add_le_add (ha t) (hb t)).trans_eq (two_mul _).symm)) (by positivity) x


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
