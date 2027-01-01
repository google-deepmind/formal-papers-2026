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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignEarth
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separation at the exact distance from a convex family of signals
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Family

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]

theorem scale_bound (f : F →L[ℝ] ℝ) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (h : ∀ x ∈ Metric.ball (0 : F) r, f x < u) (z : F) :
    r * |f z| ≤ u * ‖z‖ := by
  by_contra! hb
  have hp : 0 < |f z| := pos_of_mul_pos_right (lt_of_le_of_lt
    (mul_nonneg hu.le (norm_nonneg _)) hb) hr.le
  let a := u/|f z|
  have ha : 0 < a := div_pos hu hp
  have ht : ‖a • z‖ < r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (div_mul_eq_mul_div _ _ _).trans_lt ((div_lt_iff₀ hp).mpr hb)
  have hx : |f (a • z)| < u := by
    apply abs_lt.mpr
    have hl := h (-(a • z)) (by rwa [Metric.mem_ball,dist_zero_right,norm_neg])
    rw [map_neg] at hl
    exact ⟨neg_lt.mp hl,h _ (by rwa [Metric.mem_ball,dist_zero_right])⟩
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos ha,
    show a*|f z| = u from div_mul_cancel₀ u hp.ne'] at hx
  exact (lt_irrefl _) hx

theorem support (A : Set F) (hA : Convex ℝ A) :
    ∃ g : F →ₗ[ℝ] ℝ, (∀ x, |g x| ≤ ‖x‖) ∧ (∀ z ∈ A, Metric.infDist 0 A ≤ g z) := by
  let r := Metric.infDist 0 A
  by_cases hr : 0 < r
  · have hd : Disjoint (Metric.ball (0:F) r) A := by
      rw [Set.disjoint_left]
      intro x hx hz
      exact (not_lt.mpr (Metric.infDist_le_dist_of_mem (x := 0) hz))
        (by rwa [dist_comm,← Metric.mem_ball])
    obtain ⟨f,u,hf,ha⟩ := geometric_hahn_banach_open (convex_ball _ _) Metric.isOpen_ball hA hd
    have hu := hf 0 (Metric.mem_ball_self hr)
    rw [map_zero] at hu
    refine ⟨(r/u) • f.toLinearMap,fun x => ?_,fun z hz => ?_⟩
    · change |r/u * f x| ≤ _
      rw [abs_mul,abs_of_pos (div_pos hr hu),div_mul_eq_mul_div,div_le_iff₀ hu,mul_comm ‖x‖]
      exact scale_bound f hr hu hf x
    · change r ≤ r/u * f z
      rw [div_mul_eq_mul_div,le_div_iff₀ hu]
      exact mul_le_mul_of_nonneg_left (ha z hz) hr.le
  · refine ⟨0,fun x => by simp,fun z _ => ?_⟩
    exact le_of_not_gt hr

end QuantumLearning.Receiver.Decision.Family


end

end Papers.quantum_learning_and_measurement
