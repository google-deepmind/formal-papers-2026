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

public import Papers.quantum_learning_and_measurement.StopBridgeStateInstall

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {K : Matrix (B × ι) (Slots m D) ℂ} {U V : Mat D}

lemma state_drift_bound (hm : 0 < m) (n : ℕ) (r : ℝ) :
    stateDrift m n r ≤ 3/2 * Real.sqrt n * ((m:ℝ)*r)^2 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha : (m:ℝ) * ((m:ℝ)-1) * r^2 ≤ ((m:ℝ)*r)^2 := by
    have he : (m:ℝ) * ((m:ℝ)-1) ≤ (m:ℝ)^2 := by nlinarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  have h0 : 0 ≤ (m:ℝ) * ((m:ℝ)-1) * r^2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h)) (sq_nonneg _)
  have hb := (sq_le_sq₀ h0 (sq_nonneg _)).mpr ha
  rw [stateDrift,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  conv_rhs => rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) n)
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (pow_nonneg (sq_nonneg ((m:ℝ)*r)) 2)
  linarith only [hc,hp]

lemma state_scale_bound (hm : 0 < m) (n : ℕ) {r δ : ℝ} (h : 0 ≤ r) (hr : r ≤ δ) :
    min 1 (stateDrift m n r) ≤ 3/2 * stateScale m n δ := by
  rw [stateScale,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/2)]
  refine le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans
    ((state_drift_bound hm n r).trans ?_))
  rw [mul_assoc]
  gcongr

omit [DecidableEq ι] in
theorem state_upper (hm : 0 < m) (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D Unit B, Matches U (installed S m U) (state K) ∧
      ∀ (n : ℕ) (δ : ℝ) (V : Mat D), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
        traceNorm (copies n (installed S m U V) - copies n (state K V)) / 2 ≤
          3/2 * stateScale m n δ := by
  classical
  obtain ⟨S,hs⟩ := state_design hm ht hu
  have he : SecondOrder U (installed S m U) (state K) := by
    refine ⟨3 * (m:ℝ)^2,fun V hv => ?_⟩
    have h := (hs V hv 1).trans (state_drift_bound hm _ _)
    rw [Nat.cast_one,Real.sqrt_one] at h
    linarith only [h,copies_single (installed S m U V) (state K V)]
  refine ⟨S,he.matches hu (S.smooth_state _ _ _),fun n δ V hv hb => ?_⟩
  have h := (installed_valid S m hu hv).bound (state_valid ht hv) n
  exact (le_min h (hs V hv n)).trans (state_scale_bound hm n (norm_nonneg _) hb)

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
