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

public import Papers.quantum_learning_and_measurement.LearnBridgeBoxDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# L¹ convergence of the unrestricted cell averages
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

theorem cube_error (hT : 0 < T) (hm : 0 < m)
    (hf : IntegrableOn F (timeCube T n)) (hg : IntegrableOn G (timeCube T n))
    (hh : IntegrableOn H (timeCube T n)) (hq : QuietOn T m H ε)
    (havg : ∀ r : Cells n m, ∀ x ∈ box T r, G x = boxMean T r F) :
    (∫ x in timeCube T n, ‖F x-G x‖) ≤
      2 * ((∫ x in timeCube T n, ‖F x-H x‖) + T^n * ε) := by
  have hi : IntegrableOn (fun x => ‖F x-G x‖) (timeCube T n) := (Integrable.sub hf hg).norm
  have hk : IntegrableOn (fun x => ‖F x-H x‖) (timeCube T n) := (Integrable.sub hf hh).norm
  have hc : IntegrableOn (fun _ => ε) (timeCube T n) := integrableOn_const (cube_finite _ _)
  have he : (∫ _x in timeCube T n, ε) = T^n*ε := by
    rw [setIntegral_const, cube_real hT, smul_eq_mul]
  rw [cube_integral hT hm hi, ← he, ← integral_add' hk hc,
    cube_integral hT hm (Integrable.add hk hc), mul_sum]
  refine sum_le_sum fun r _ => ?_
  have hp : (∫ x in box T r, ‖F x-G x‖) = ∫ x in box T r, ‖F x - boxMean T r F‖ :=
    setIntegral_congr_fun (box_measurable _ _) fun x hx => by simp only [havg r x hx]
  rw [hp]
  exact quiet_box hT hm (hf.mono_set (box_subset hT r)) (hh.mono_set (box_subset hT r)) hq

theorem mean_convergence (hT : 0 < T) (hf : IntegrableOn F (timeCube T n))
    (A : ℕ → Times n → ℂ) (hi : ∀ m, IntegrableOn (A m) (timeCube T n))
    (havg : ∀ m, 0 < m → ∀ r : Cells n m, ∀ x ∈ box T r, A m x = boxMean T r F)
    (he : 0 < ε) :
    ∀ᶠ m in atTop, (∫ x in timeCube T n, ‖F x-A m x‖) ≤ ε := by
  let η := ε / (2*(1+T^n))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨H,_,herr,hc,hh⟩ := Integrable.exists_hasCompactSupport_integral_sub_le hf hη
  filter_upwards [eventually_gt_atTop 0, quiet_fine hT hc hη] with m hm hq
  refine (cube_error hT hm hf (hi m) hh hq (havg m hm)).trans ?_
  have hv : 2*(1+T^n)*η = ε := mul_div_cancel₀ _ (by positivity)
  linarith


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
