/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-! # Row rotations of a Gaussian data matrix

Generate independent standard Gaussian columns, then mix the features by a covariance
square root. Transposing an array of independent scalar Gaussians gives the same
product law with the indices exchanged. Thus this construction has precisely the
law of the independent centered Gaussian rows in Appendix B.1.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ J

/-- Read the data matrix by columns, with the Euclidean norm in observation space. -/
noncomputable def observationColumns (r : Fin n → F) : J → E :=
  fun j ↦ toLp 2 fun i ↦ r i j

theorem transpose_gaussian_array {I K : Type*} [Fintype I] [Fintype K] :
    MeasurePreserving (fun (a : I → K → ℝ) (k : K) (i : I) ↦ a i k)
      (Measure.pi fun _ : I ↦ Measure.pi fun _ : K ↦ gaussianReal 0 1)
      (Measure.pi fun _ : K ↦ Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  let g := gaussianReal 0 1
  have h₁ : MeasurePreserving (MeasurableEquiv.curry I K ℝ).symm
      (Measure.infinitePi fun _ : I ↦ Measure.infinitePi fun _ : K ↦ g)
      (Measure.infinitePi fun _ : I × K ↦ g) :=
    ⟨(MeasurableEquiv.curry I K ℝ).symm.measurable,
      Measure.infinitePi_map_curry_symm (fun _ : I ↦ fun _ : K ↦ g)⟩
  let swap := MeasurableEquiv.piCongrLeft (fun _ : K × I ↦ ℝ) (Equiv.prodComm I K)
  have h₂ : MeasurePreserving swap (Measure.infinitePi fun _ : I × K ↦ g)
      (Measure.infinitePi fun _ : K × I ↦ g) :=
    ⟨swap.measurable, Measure.infinitePi_map_piCongrLeft
      (fun _ : K × I ↦ g) (Equiv.prodComm I K)⟩
  have h₃ : MeasurePreserving (MeasurableEquiv.curry K I ℝ)
      (Measure.infinitePi fun _ : K × I ↦ g)
      (Measure.infinitePi fun _ : K ↦ Measure.infinitePi fun _ : I ↦ g) :=
    ⟨(MeasurableEquiv.curry K I ℝ).measurable,
      Measure.infinitePi_map_curry (fun _ : K ↦ fun _ : I ↦ g)⟩
  have hswap : (⇑(MeasurableEquiv.curry K I ℝ) ∘ ⇑swap ∘ ⇑(MeasurableEquiv.curry I K ℝ).symm) =
      (fun a k i ↦ a i k) := by
    funext a k i
    simp [swap, Function.comp_def, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
      MeasurableEquiv.curry]
  simpa only [Measure.infinitePi_eq_pi, hswap] using h₃.comp (h₂.comp h₁)

/-- Column j of the design after right multiplication by A. -/
noncomputable def mixColumns (A : Matrix J J ℝ) (z : J → E) (j : J) : E :=
  ∑ k, A j k • z k

theorem mixed_column_law (S : Matrix J J ℝ) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).map observationColumns =
      (Measure.pi fun _ : J ↦ stdGaussian E).map (mixColumns (n := n) (CFC.sqrt S)) := by
  let P := Measure.pi fun _ : J ↦ stdGaussian E
  have hcoord : MeasurePreserving (ofLp : E → Fin n → ℝ) (stdGaussian E)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hrow : MeasurePreserving (fun r : J → ℝ ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (toLp 2 r))
      (Measure.pi fun _ : J ↦ gaussianReal 0 1) (multivariateGaussian 0 S) := by
    refine ⟨by fun_prop, ?_⟩
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have hall := (measurePreserving_pi _ _ fun _ : Fin n ↦ hrow).comp
    (transpose_gaussian_array.comp (measurePreserving_pi _ _ fun _ : J ↦ hcoord))
  rw [← hall.map_eq, Measure.map_map (by unfold observationColumns; fun_prop) hall.measurable]
  congr 1
  funext z j
  ext i
  change ((CFC.sqrt S) *ᵥ (fun k ↦ z k i)) j = (mixColumns (CFC.sqrt S) z j) i
  simp [mixColumns, mulVec, dotProduct]

/-- Independent zero-mean Gaussian rows with any common covariance have a column
law invariant under simultaneously applying the same orthogonal map to every column. -/
theorem gaussian_columns_rotationInvariant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Fin n → Ω → F) (S : Matrix J J ℝ)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (O : E ≃ₗᵢ[ℝ] E) :
    let ν := P.map (fun ω ↦ observationColumns (fun i ↦ R i ω))
    ν.map (fun z j ↦ O (z j)) = ν := by
  have hR : AEMeasurable (fun ω i ↦ R i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
  have hc : Measurable (observationColumns (J := J) (n := n)) := by
    unfold observationColumns
    fun_prop
  have heq : P.map (fun ω ↦ observationColumns (fun i ↦ R i ω)) =
      (Measure.pi fun _ : J ↦ stdGaussian E).map (mixColumns (CFC.sqrt S)) := by
    change P.map (observationColumns ∘ fun ω i ↦ R i ω) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hR,
      hi.map_fun_eq_pi_map (fun i ↦ (hlaw i).aemeasurable)]
    simp_rw [fun i ↦ (hlaw i).map_eq]
    exact mixed_column_law S
  dsimp only
  rw [heq]
  let Q := Measure.pi fun _ : J ↦ stdGaussian E
  have hO : Q.map (fun z j ↦ O (z j)) = Q :=
    (measurePreserving_pi _ _ fun _ : J ↦
      (show MeasurePreserving O (stdGaussian E) (stdGaussian E) from
        ⟨O.continuous.measurable, stdGaussian_map O⟩)).map_eq
  have hm : Measurable (mixColumns (n := n) (CFC.sqrt S)) := by unfold mixColumns; fun_prop
  change (Q.map _).map _ = Q.map _
  conv_rhs => rw [← hO]
  rw [Measure.map_map (by fun_prop) hm, Measure.map_map hm (by fun_prop)]
  congr 1
  funext z j
  simp [mixColumns, map_sum]

end Papers.arxiv_2612_50207
