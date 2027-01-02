/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleGaussianVolume
public import Papers.arxiv_2612_50207.SphericalAnalysisSample
import Mathlib.Tactic

/-! # Scaling one feature in the spherical sampling space -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory

variable {n p q : ℕ}
local notation "I" => Fin (p+1) ⊕ Fin (q+1)
local notation "D" => SphericalSample n p q

/-- Multiply one feature in every observation by the same scalar. -/
noncomputable def sphericalScaleColumn (j : I) (s : ℝ) (d : D) : D :=
  fun i ↦ toLp 2 (fun k ↦ (if k = j then s else 1) * d i k)

private noncomputable def scaleEquiv (j : I) (s : ℝ) (hs : s ≠ 0) : D ≃ₗ[ℝ] D where
  toFun := sphericalScaleColumn j s
  invFun := sphericalScaleColumn j s⁻¹
  left_inv d := by
    ext i k
    by_cases hk : k = j <;> simp [sphericalScaleColumn, hk, ← mul_assoc, hs]
  right_inv d := by
    ext i k
    by_cases hk : k = j <;> simp [sphericalScaleColumn, hk, ← mul_assoc, hs]
  map_add' a b := by ext i k; simp [sphericalScaleColumn, mul_add]
  map_smul' r a := by ext i k; simp [sphericalScaleColumn, mul_left_comm]

/-- A measurable event which occurs at at most one positive feature scale on
each data set has zero probability under each conditional Gaussian law. -/
theorem sphericalSamplingKernel_null_of_unique_scale (n p q : ℕ) (ρ : ℝ) (hρ : |ρ| < 1)
    (θ : SphericalParameters p q) (j : Fin (p+1) ⊕ Fin (q+1)) (E : Set (SphericalSample n p q))
    (hm : MeasurableSet E)
    (h : ∀ d s t, 0 < s → s < t → ¬ (sphericalScaleColumn j s d ∈ E ∧
      sphericalScaleColumn j t d ∈ E)) : sphericalSamplingKernel n p q ρ θ E = 0 := by
  apply sphericalSamplingKernel_ac_volume n p q ρ hρ θ
  let T := fun r (d : SphericalSample n p q) ↦ sphericalScaleColumn j (Real.exp r) d
  apply volume_null_of_countable_sections T E ?_ hm ?_ ?_
  · apply Measurable.of_eval
    intro i
    apply (MeasurableEquiv.toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro k
    change Measurable (fun z : ℝ × SphericalSample n p q ↦
      (if k = j then Real.exp z.1 else 1) * z.2 i k)
    split <;> fun_prop
  · exact fun r ↦ volume_ac_map_linearEquiv (scaleEquiv j (Real.exp r) (Real.exp_pos r).ne')
  · intro d
    apply Set.Subsingleton.countable
    intro r hr u hu
    rcases lt_trichotomy r u with hlt | heq | hgt
    · exact False.elim (h d _ _ (Real.exp_pos r) (Real.exp_lt_exp.mpr hlt) ⟨hr,hu⟩)
    · exact heq
    · exact False.elim (h d _ _ (Real.exp_pos u) (Real.exp_lt_exp.mpr hgt) ⟨hu,hr⟩)

/-- Centering commutes with scaling a feature; the resulting Gram matrix is a
diagonal congruence of the original Gram matrix for either convention. -/
theorem sphericalScaleColumn_analysis_gram (j : I) (s : ℝ) (c : Bool) (d : D) :
    let A : Matrix I I ℝ := diagonal (fun k ↦ if k = j then s else 1)
    let Z : Matrix (Fin n) I ℝ := fun i ↦ (sphericalAnalysisSample c d i).ofLp
    empiricalGram (fun i ↦ (sphericalAnalysisSample c (sphericalScaleColumn j s d) i).ofLp)
      = Aᵀ * empiricalGram Z * A := by
  intro A Z
  have h : (fun i ↦ (sphericalAnalysisSample c (sphericalScaleColumn j s d) i).ofLp) = Z * A := by
    ext i k
    rw [Matrix.mul_diagonal]
    cases c with
    | false => simp [Z, sphericalScaleColumn, mul_comm]
    | true =>
      change (∑ l, sampleCenter n i l * ((if k = j then s else 1) * d l k)) =
        (∑ l, sampleCenter n i l * d l k) * _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      ring
  rw [h]
  simp only [empiricalGram, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end Papers.arxiv_2612_50207
