/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo A. Gomes,
   "Quantifying and minimizing collision intensity in stationary crowd flow", arXiv:2611.07837
   (v2), https://arxiv.org/abs/2611.07837. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Section 3: The Collision Functional

Formalization of Sections 2 (notation primitives) and 3 of Ashrafyan–Gomes (`arXiv:2611.07837`,
`arXiv:2611.07837v2`):

* Unit circle vector `eTheta θ = (cos θ, sin θ)` (`\eqref{etheta}`).
* Positive and negative parts `posPart a = max a 0`, `negPart a = max (-a) 0`.
* Symmetric velocity gradient `symmVelGrad v x = (1/2) (Dv(x) + Dv(x)ᵀ)` and quadratic form.
* Assumption 1 (`ass:local_regularity`): `LocalRegularity Ω v m α`.
* Small-radius relative influx `influxRadius m v x r` (`F_r(x)`).
* Lemma 3.1 (`lem:Fr_asymptotics`): `lemma_3_1_influx_asymptotics` (uniform `O(r^{2+α})` remainder
  on compact subsets `K Subset Ω`) and `lemma_3_1_influx_limit`.
* Collision integral `collisionIntegral A` (`I(A)`), local collision intensity
  `localCollisionIntensity m v x` (`𝒞(x)`), and total collision functional
  `totalCollisionFunctional Ω m v` (`𝒞_Ω`, valued in `ℝ≥0∞`).
* Proposition 3.2 (`prop:collision_integral`): `proposition_3_2_collision_integral` giving the
  exact 3-case eigenvalue formula.
* Remark 3.3 (`rem:traceless_collision_integral`): `remark_3_3_traceless_collision_integral`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-- The planar Euclidean space `ℝ²`. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Helper to construct a vector in `ℝ²` from two real coordinates. -/
def mkR2 (x y : ℝ) : R2 :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkR2_apply_zero (x y : ℝ) : mkR2 x y 0 = x := by
  simp [mkR2]

@[simp]
theorem mkR2_apply_one (x y : ℝ) : mkR2 x y 1 = y := by
  simp [mkR2]

theorem inner_mkR2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪mkR2 x₁ y₁, mkR2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

theorem norm_sq_mkR2 (x y : ℝ) : ‖mkR2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem norm_mkR2 (x y : ℝ) : ‖mkR2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (mkR2 x y)), norm_sq_mkR2]

theorem mkR2_eta (v : R2) : mkR2 (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> simp

/-- Positive part `a⁺ := max {a, 0}`. -/
@[expose] def posPart (a : ℝ) : ℝ := max a 0

/-- Negative part `a⁻ := max {-a, 0}`. -/
@[expose] def negPart (a : ℝ) : ℝ := max (-a) 0

@[simp]
theorem posPart_def (a : ℝ) : posPart a = max a 0 := rfl

@[simp]
theorem negPart_def (a : ℝ) : negPart a = max (-a) 0 := rfl

theorem posPart_nonneg (a : ℝ) : 0 ≤ posPart a := le_max_right a 0

theorem negPart_nonneg (a : ℝ) : 0 ≤ negPart a := le_max_right (-a) 0

theorem posPart_neg_mul_eq (r t : ℝ) (hr : 0 ≤ r) :
    posPart (-(r * t)) = r * negPart t := by
  unfold posPart negPart
  rw [← mul_neg, mul_max_of_nonneg _ _ hr, mul_zero]

theorem abs_posPart_sub_posPart_le (a b : ℝ) :
    |posPart a - posPart b| ≤ |a - b| := by
  unfold posPart
  have h1 : max a 0 ≤ max b 0 + |a - b| := by
    refine max_le ?_ (le_trans (le_max_right b 0) (le_add_of_nonneg_right (abs_nonneg _)))
    linarith [le_max_left b 0, le_abs_self (a - b)]
  have h2 : max b 0 ≤ max a 0 + |a - b| := by
    refine max_le ?_ (le_trans (le_max_right a 0) (le_add_of_nonneg_right (abs_nonneg _)))
    linarith [le_max_left a 0, neg_abs_le (a - b)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem continuous_negPart : Continuous negPart :=
  continuous_neg.max continuous_const

/-- Unit circle parametrization `e(θ) := (cos θ, sin θ)` (`\eqref{etheta}`). -/
def eTheta (θ : ℝ) : R2 :=
  mkR2 (Real.cos θ) (Real.sin θ)

@[simp]
theorem eTheta_apply_zero (θ : ℝ) : eTheta θ 0 = Real.cos θ := by
  simp [eTheta]

@[simp]
theorem eTheta_apply_one (θ : ℝ) : eTheta θ 1 = Real.sin θ := by
  simp [eTheta]

@[simp]
theorem norm_eTheta (θ : ℝ) : ‖eTheta θ‖ = 1 := by
  rw [eTheta, norm_mkR2, Real.cos_sq_add_sin_sq, Real.sqrt_one]

theorem continuous_eTheta : Continuous eTheta := by
  have h : Continuous fun θ : ℝ ↦
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ] := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  exact h

theorem eTheta_add_two_pi (θ : ℝ) : eTheta (θ + 2 * π) = eTheta θ := by
  ext i
  fin_cases i
  · simp [eTheta, Real.cos_add_two_pi]
  · simp [eTheta, Real.sin_add_two_pi]

/-- Quadratic form `xᵀ A x` for a `2 × 2` real matrix `A` and vector `x : ℝ²`. -/
def matQuadForm (A : Matrix (Fin 2) (Fin 2) ℝ) (x : R2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, x i * A i j * x j

theorem matQuadForm_eq_dotProduct (A : Matrix (Fin 2) (Fin 2) ℝ) (x : R2) :
    matQuadForm A x = dotProduct (fun i ↦ x i) (A.mulVec fun j ↦ x j) := by
  simp only [matQuadForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem matQuadForm_symm_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (x : R2) :
    matQuadForm ((1 / 2 : ℝ) • (A + Aᵀ)) x = matQuadForm A x := by
  simp only [matQuadForm, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, Fin.sum_univ_two]
  ring

/-- Matrix representation of the Fréchet derivative `Dv(x)` in the standard basis of `ℝ²`. -/
@[expose] def fderivMatrix (v : R2 → R2) (x : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ v x (EuclideanSpace.single j 1)) i

theorem fderivMatrix_apply (v : R2 → R2) (x : R2) (i j : Fin 2) :
    fderivMatrix v x i j = (fderiv ℝ v x (EuclideanSpace.single j 1)) i := rfl

/-- Symmetric velocity gradient `A(x) := (1/2) (Dv(x) + Dv(x)ᵀ)`. -/
@[expose] def symmVelGrad (v : R2 → R2) (x : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (fderivMatrix v x + (fderivMatrix v x)ᵀ)

theorem symmVelGrad_apply (v : R2 → R2) (x : R2) (i j : Fin 2) :
    symmVelGrad v x i j = (1 / 2 : ℝ) * (fderivMatrix v x i j + fderivMatrix v x j i) := rfl

theorem symmVelGrad_isSymm (v : R2 → R2) (x : R2) : (symmVelGrad v x).IsSymm := by
  ext i j
  simp [symmVelGrad, Matrix.transpose_apply]
  ring

theorem inner_fderiv_eq_matQuadForm (v : R2 → R2) (x w : R2) :
    ⟪fderiv ℝ v x w, w⟫_ℝ = matQuadForm (symmVelGrad v x) w := by
  rw [symmVelGrad, matQuadForm_symm_eq]
  have hw : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hlin : fderiv ℝ v x w =
      w 0 • fderiv ℝ v x (EuclideanSpace.single 0 1) +
        w 1 • fderiv ℝ v x (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hw]
    simp [map_add, map_smul]
  rw [hlin]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, star_trivial,
    matQuadForm, fderivMatrix, Matrix.of_apply]
  ring

theorem inner_fderiv_eTheta_eq (v : R2 → R2) (x : R2) (θ : ℝ) :
    ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ = matQuadForm (symmVelGrad v x) (eTheta θ) :=
  inner_fderiv_eq_matQuadForm v x (eTheta θ)

/-- Collision integral `I(A) := ∫_0^{2π} (e(θ)ᵀ A e(θ))⁻ dθ` (Proposition 3.2). -/
@[expose] def collisionIntegral (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), negPart (matQuadForm A (eTheta θ))

theorem collisionIntegral_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    collisionIntegral A = ∫ θ in (0 : ℝ)..(2 * π), negPart (matQuadForm A (eTheta θ)) := rfl

theorem collisionIntegral_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ collisionIntegral A := by
  refine intervalIntegral.integral_nonneg (by positivity) ?_
  intro θ _
  exact negPart_nonneg _

/-- Local regularity (Assumption 1, `ass:local_regularity`):
`v ∈ C^{1,α}_loc(Ω; ℝ²)`, `m ∈ C^{0,1}_loc(Ω)`, `m ≥ 0`, `α ∈ (0, 1]`. -/
structure LocalRegularity (Ω : Opens R2) (v : R2 → R2) (m : R2 → ℝ) (α : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_le_one : α ≤ 1
  v_diff : DifferentiableOn ℝ v Ω
  v_fderiv_holder : ∀ K : Set R2, IsCompact K → K ⊆ Ω →
    ∃ C : ℝ≥0, HolderOnWith C ⟨α, alpha_pos.le⟩ (fderiv ℝ v) K
  m_nonneg : ∀ x ∈ (Ω : Set R2), 0 ≤ m x
  m_lip : ∀ K : Set R2, IsCompact K → K ⊆ Ω →
    ∃ L : ℝ≥0, LipschitzOnWith L m K

/-- Small-radius relative influx
`F_r(x) := ∫_{∂B_r(x)} m(y) (-(v(y) - v(x)) · ν(y))⁺ ds`,
parametrized by `y = x + r e(θ)`, `ν(y) = e(θ)`, `ds = r dθ`. -/
@[expose] def influxRadius (m : R2 → ℝ) (v : R2 → R2) (x : R2) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π),
    m (x + r • eTheta θ) *
      posPart (-⟪v (x + r • eTheta θ) - v x, eTheta θ⟫_ℝ) * r

theorem influxRadius_def (m : R2 → ℝ) (v : R2 → R2) (x : R2) (r : ℝ) :
    influxRadius m v x r =
      ∫ θ in (0 : ℝ)..(2 * π),
        m (x + r • eTheta θ) *
          posPart (-⟪v (x + r • eTheta θ) - v x, eTheta θ⟫_ℝ) * r := rfl

/-- Local collision intensity `𝒞(x) := (m(x)² / π) I(A(x))`. -/
@[expose] def localCollisionIntensity (m : R2 → ℝ) (v : R2 → R2) (x : R2) : ℝ :=
  m x ^ 2 / π * collisionIntegral (symmVelGrad v x)

theorem localCollisionIntensity_def (m : R2 → ℝ) (v : R2 → R2) (x : R2) :
    localCollisionIntensity m v x =
      m x ^ 2 / π * collisionIntegral (symmVelGrad v x) := rfl

theorem localCollisionIntensity_nonneg (m : R2 → ℝ) (v : R2 → R2) (x : R2) :
    0 ≤ localCollisionIntensity m v x := by
  unfold localCollisionIntensity
  exact mul_nonneg (div_nonneg (sq_nonneg _) Real.pi_pos.le) (collisionIntegral_nonneg _)

/-- Total collision functional `𝒞_Ω := ∫_Ω 𝒞(x) dx ∈ [0, +∞]` (`\eqref{eq:total_collision}`). -/
def totalCollisionFunctional (Ω : Opens R2) (m : R2 → ℝ) (v : R2 → R2) : ℝ≥0∞ :=
  ∫⁻ x in (Ω : Set R2), ENNReal.ofReal (localCollisionIntensity m v x) ∂volume

/-! ### Lemma 3.1: Small-radius asymptotics of the influx -/

/-- **Lemma 3.1 (`lem:Fr_asymptotics`)**: Under Assumption 1, for every compact `K ⊆ Ω`,
there exist `ρ_K > 0` and `C_K ≥ 0` such that `K_{ρ_K} ⊆ Ω` and for all `x ∈ K` and `0 < r < ρ_K`,
`|F_r(x) - r² m(x) ∫_0^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ| ≤ C_K r^{2+α}`. -/
theorem lemma_3_1_influx_asymptotics {Ω : Opens R2} {v : R2 → R2} {m : R2 → ℝ} {α : ℝ}
    (hreg : LocalRegularity Ω v m α) {K : Set R2} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ρ > 0, ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ K, Metric.closedBall x ρ ⊆ Ω) ∧
      ∀ x ∈ K, ∀ r, 0 < r → r < ρ →
        |influxRadius m v x r -
            r ^ 2 * m x * ∫ θ in (0 : ℝ)..(2 * π),
              negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ| ≤
          C * r ^ (2 + α) := by
  by_cases hKne : K.Nonempty
  · -- Find uniform distance `ρ > 0` from compact `K` to closed `(Ω : Set R2)ᶜ`.
    have hρ : ∃ ρ > 0, IsCompact (cthickening ρ K) ∧ cthickening ρ K ⊆ Ω := by
      by_cases hcompl : ((Ω : Set R2)ᶜ).Nonempty
      · have hcl : IsClosed (Ω : Set R2)ᶜ := Ω.isOpen.isClosed_compl
        have hdisj : Disjoint K (Ω : Set R2)ᶜ := Set.disjoint_compl_right_iff_subset.mpr hKΩ
        obtain ⟨δ, hδpos, hδ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
        exact ⟨δ, hδpos, hK.cthickening, hδ⟩
      · refine ⟨1, zero_lt_one, hK.cthickening, ?_⟩
        intro y _
        by_contra hy
        exact hcompl ⟨y, hy⟩
    obtain ⟨ρ₀, hρ₀_pos, hKρ_cpt, hKρ_sub⟩ := hρ
    let ρ := min ρ₀ 1
    have hρ_pos : 0 < ρ := lt_min hρ₀_pos zero_lt_one
    have hρ_le_one : ρ ≤ 1 := min_le_right _ _
    have hKρ'_sub : cthickening ρ K ⊆ Ω :=
      (cthickening_mono (min_le_left _ _) K).trans hKρ_sub
    have hKρ'_cpt : IsCompact (cthickening ρ K) := hK.cthickening
    have hball_sub : ∀ x ∈ K, Metric.closedBall x ρ ⊆ cthickening ρ K :=
      fun x hx y hy ↦ mem_cthickening_of_dist_le y x ρ K hx (by simpa [mem_closedBall] using hy)
    -- Extract Hölder constant for `Dv` and Lipschitz constant for `m` on `cthickening ρ K`.
    obtain ⟨Cv, hCv⟩ := hreg.v_fderiv_holder (cthickening ρ K) hKρ'_cpt hKρ'_sub
    obtain ⟨Lm, hLm⟩ := hreg.m_lip (cthickening ρ K) hKρ'_cpt hKρ'_sub
    -- Bound `‖fderiv ℝ v x‖` and `|m x|` uniformly on `K`.
    have hDv_cont : ContinuousOn (fderiv ℝ v) (cthickening ρ K) :=
      hCv.continuousOn hreg.alpha_pos
    have hm_cont : ContinuousOn m (cthickening ρ K) := hLm.continuousOn
    obtain ⟨Mv, hMv⟩ : ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ x ∈ K, ‖fderiv ℝ v x‖ ≤ Mv := by
      have hb : IsCompact ((fun x ↦ ‖fderiv ℝ v x‖) '' cthickening ρ K) :=
        hKρ'_cpt.image_of_continuousOn hDv_cont.norm
      obtain ⟨M, hM⟩ := hb.isBounded.subset_closedBall 0
      refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
      have hmem : ‖fderiv ℝ v x‖ ∈ closedBall (0 : ℝ) M :=
        hM ⟨x, self_subset_cthickening _ hx, rfl⟩
      simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      exact (le_abs_self _).trans (hmem.trans (le_max_left _ _))
    obtain ⟨Mm, hMm⟩ : ∃ Mm : ℝ, 0 ≤ Mm ∧ ∀ x ∈ K, |m x| ≤ Mm := by
      have hb : IsCompact ((fun x ↦ |m x|) '' cthickening ρ K) :=
        hKρ'_cpt.image_of_continuousOn hm_cont.abs
      obtain ⟨M, hM⟩ := hb.isBounded.subset_closedBall 0
      refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
      have hmem : |m x| ∈ closedBall (0 : ℝ) M :=
        hM ⟨x, self_subset_cthickening _ hx, rfl⟩
      simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at hmem
      exact hmem.trans (le_max_left _ _)
    have hMv_nonneg : 0 ≤ Mv := hMv.1
    have hMm_nonneg : 0 ≤ Mm := hMm.1
    -- Explicit remainder constant `C`.
    refine ⟨ρ, hρ_pos, 2 * π * ((Mm + (Lm : ℝ)) * (Cv : ℝ) + (Lm : ℝ) * Mv),
      by positivity, fun x hx ↦ (hball_sub x hx).trans hKρ'_sub, ?_⟩
    intro x hx r hr_pos hr_lt
    -- Taylor remainder bound for `v` along the segment `[x, y] ⊆ closedBall x ρ ⊆ Ω`.
    have htaylor : ∀ θ : ℝ,
        ‖v (x + r • eTheta θ) - v x - fderiv ℝ v x (r • eTheta θ)‖ ≤
          (Cv : ℝ) * r ^ (1 + α) := by
      intro θ
      let w : R2 := r • eTheta θ
      let g : ℝ → R2 := fun t ↦ v (x + t • w) - t • fderiv ℝ v x w
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ cthickening ρ K := by
        intro t ht
        refine hball_sub x hx ?_
        simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ht.1, w, norm_smul, abs_of_pos hr_pos, norm_eTheta,
          mul_one]
        exact (mul_le_of_le_one_left hr_pos.le ht.2).trans hr_lt.le
      have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt g (fderiv ℝ v (x + t • w) w - fderiv ℝ v x w) t := by
        intro t ht
        have hxtw : x + t • w ∈ (Ω : Set R2) := hKρ'_sub (hseg t ht)
        have hv_at : HasFDerivAt v (fderiv ℝ v (x + t • w)) (x + t • w) :=
          ((hreg.v_diff.differentiableAt (Ω.isOpen.mem_nhds hxtw)).hasFDerivAt)
        have hlin_at : HasDerivAt (fun s : ℝ ↦ x + s • w) w t := by
          simpa using (hasDerivAt_id t).smul_const w |>.const_add x
        have h1 : HasDerivAt (fun s : ℝ ↦ v (x + s • w)) (fderiv ℝ v (x + t • w) w) t :=
          hv_at.comp_hasDerivAt t hlin_at
        have h2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ v x w) (fderiv ℝ v x w) t := by
          simpa using (hasDerivAt_id t).smul_const (fderiv ℝ v x w)
        exact h1.sub h2
      have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
          ‖fderiv ℝ v (x + t • w) w - fderiv ℝ v x w‖ ≤ (Cv : ℝ) * r ^ (1 + α) := by
        intro t ht
        have hdist : dist (fderiv ℝ v (x + t • w)) (fderiv ℝ v x) ≤
            (Cv : ℝ) * dist (x + t • w) x ^ α := by
          have := hCv.dist_le (hseg t ⟨ht.1, ht.2.le⟩) (self_subset_cthickening _ hx)
          exact this
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hdist
        have hwnorm : ‖w‖ = r := by
          simp [w, norm_smul, abs_of_pos hr_pos, norm_eTheta]
        have htwnorm : ‖t • w‖ ≤ r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hwnorm]
          exact mul_le_of_le_one_left hr_pos.le ht.2.le
        calc ‖fderiv ℝ v (x + t • w) w - fderiv ℝ v x w‖
            = ‖(fderiv ℝ v (x + t • w) - fderiv ℝ v x) w‖ := by simp
          _ ≤ ‖fderiv ℝ v (x + t • w) - fderiv ℝ v x‖ * ‖w‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((Cv : ℝ) * ‖t • w‖ ^ α) * r := by
              rw [hwnorm]
              exact mul_le_mul_of_nonneg_right hdist hr_pos.le
          _ ≤ ((Cv : ℝ) * r ^ α) * r := by
              have hpow := Real.rpow_le_rpow (norm_nonneg _) htwnorm hreg.alpha_pos.le
              gcongr
          _ = (Cv : ℝ) * r ^ (1 + α) := by
              rw [mul_assoc, mul_comm (r ^ α) r, ← Real.rpow_one_add' hr_pos.le]
              linarith [hreg.alpha_pos]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) (f' := fun t ↦ fderiv ℝ v (x + t • w) w - fderiv ℝ v x w)
        (s := Icc (0 : ℝ) 1) (C := (Cv : ℝ) * r ^ (1 + α))
        (fun t ht ↦ (hderiv t ht).hasDerivWithinAt)
        (fun t ht ↦ by
          by_cases hlt : t < 1
          · exact hbound t ⟨ht.1, hlt⟩
          · have ht1 : t = 1 := le_antisymm ht.2 (not_lt.mp hlt)
            subst ht1
            have hdist := hCv.dist_le (hseg 1 ⟨zero_le_one, le_rfl⟩)
              (self_subset_cthickening _ hx)
            rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, one_smul] at hdist
            have hwnorm : ‖w‖ = r := by
              simp [w, norm_smul, abs_of_pos hr_pos, norm_eTheta]
            calc ‖fderiv ℝ v (x + (1 : ℝ) • w) w - fderiv ℝ v x w‖
                = ‖(fderiv ℝ v (x + w) - fderiv ℝ v x) w‖ := by simp
              _ ≤ ‖fderiv ℝ v (x + w) - fderiv ℝ v x‖ * ‖w‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ ((Cv : ℝ) * r ^ α) * r := by
                  rw [hwnorm] at hdist ⊢
                  exact mul_le_mul_of_nonneg_right hdist hr_pos.le
              _ = (Cv : ℝ) * r ^ (1 + α) := by
                  rw [mul_assoc, mul_comm (r ^ α) r, ← Real.rpow_one_add' hr_pos.le]
                  linarith [hreg.alpha_pos])
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hmv' : ‖g 1 - g 0‖ ≤ (Cv : ℝ) * r ^ (1 + α) := by
        simpa [Real.norm_eq_abs] using hmv
      have heq_g : v (x + r • eTheta θ) - v x - fderiv ℝ v x (r • eTheta θ) = g 1 - g 0 := by
        simp [g, w]; abel
      rw [heq_g]
      exact hmv'
    -- Pointwise integrand bound for every `θ`.
    have hpt : ∀ θ : ℝ,
        |m (x + r • eTheta θ) * posPart (-⟪v (x + r • eTheta θ) - v x, eTheta θ⟫_ℝ) * r -
            r ^ 2 * m x * negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ| ≤
          ((Mm + (Lm : ℝ)) * (Cv : ℝ) + (Lm : ℝ) * Mv) * r ^ (2 + α) := by
      intro θ
      let y := x + r • eTheta θ
      let a := -r * ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ
      let p1 := posPart (-⟪v y - v x, eTheta θ⟫_ℝ)
      let p0 := r * negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ
      have hy_mem : y ∈ cthickening ρ K := hball_sub x hx <| by
        simp [y, mem_closedBall, dist_eq_norm, norm_smul, abs_of_pos hr_pos, norm_eTheta, hr_lt.le]
      have hp0_eq : p0 = posPart a := by
        have := posPart_neg_mul_eq r ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ hr_pos.le
        simpa [p0, a, neg_mul] using this.symm
      have hp_diff : |p1 - p0| ≤ (Cv : ℝ) * r ^ (1 + α) := by
        rw [hp0_eq]
        calc |posPart (-⟪v y - v x, eTheta θ⟫_ℝ) - posPart a|
            ≤ |-⟪v y - v x, eTheta θ⟫_ℝ - a| := abs_posPart_sub_posPart_le _ _
          _ = |⟪v y - v x - fderiv ℝ v x (r • eTheta θ), eTheta θ⟫_ℝ| := by
              have : -⟪v y - v x, eTheta θ⟫_ℝ - a =
                  -⟪v y - v x - fderiv ℝ v x (r • eTheta θ), eTheta θ⟫_ℝ := by
                simp only [a, map_smul, real_inner_smul_left, inner_sub_left]
                ring
              rw [this, abs_neg]
          _ ≤ ‖v y - v x - fderiv ℝ v x (r • eTheta θ)‖ * ‖eTheta θ‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖v y - v x - fderiv ℝ v x (r • eTheta θ)‖ := by rw [norm_eTheta, mul_one]
          _ ≤ (Cv : ℝ) * r ^ (1 + α) := htaylor θ
      have hm_diff : |m y - m x| ≤ (Lm : ℝ) * r := by
        have := hLm.dist_le_mul y hy_mem x (self_subset_cthickening _ hx)
        simpa [y, dist_eq_norm, norm_smul, abs_of_pos hr_pos, norm_eTheta] using this
      have hm_y_le : |m y| ≤ Mm + (Lm : ℝ) := by
        have : |m y| ≤ |m x| + |m y - m x| := by
          calc |m y| = |m x + (m y - m x)| := by ring_nf
            _ ≤ |m x| + |m y - m x| := abs_add_le _ _
        calc |m y| ≤ Mm + (Lm : ℝ) * r := by linarith [hMm.2 x hx, hm_diff]
          _ ≤ Mm + (Lm : ℝ) * 1 := by
              gcongr
              exact hr_lt.le.trans hρ_le_one
          _ = Mm + (Lm : ℝ) := by ring
      have hp0_le : p0 ≤ Mv * r := by
        have hneg_le : negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ ≤ Mv := by
          unfold negPart
          refine max_le ?_ hMv_nonneg
          calc -⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ
              ≤ |⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ| := neg_le_abs _
            _ ≤ ‖fderiv ℝ v x (eTheta θ)‖ * ‖eTheta θ‖ := abs_real_inner_le_norm _ _
            _ = ‖fderiv ℝ v x (eTheta θ)‖ := by rw [norm_eTheta, mul_one]
            _ ≤ ‖fderiv ℝ v x‖ * ‖eTheta θ‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ v x‖ := by rw [norm_eTheta, mul_one]
            _ ≤ Mv := hMv.2 x hx
        simpa [p0, mul_comm] using mul_le_mul_of_nonneg_left hneg_le hr_pos.le
      have hr_pow : r * r ≤ r ^ (1 + α) := by
        have hle : r ≤ r ^ α := by
          have := Real.rpow_le_rpow_of_exponent_ge hr_pos
            (hr_lt.le.trans hρ_le_one) hreg.alpha_le_one
          simpa using this
        calc r * r ≤ r * r ^ α := mul_le_mul_of_nonneg_left hle hr_pos.le
          _ = r ^ (1 + α) := by
              rw [← Real.rpow_one_add' hr_pos.le]
              linarith [hreg.alpha_pos]
      have hterm_eq :
          m y * p1 * r -
            r ^ 2 * m x * negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ =
          (m y * (p1 - p0) + (m y - m x) * p0) * r := by
        simp only [p0]
        ring
      rw [hterm_eq, abs_mul, abs_of_pos hr_pos]
      have hinner : |m y * (p1 - p0) + (m y - m x) * p0| ≤
          ((Mm + (Lm : ℝ)) * (Cv : ℝ) + (Lm : ℝ) * Mv) * r ^ (1 + α) := by
        calc |m y * (p1 - p0) + (m y - m x) * p0|
            ≤ |m y * (p1 - p0)| + |(m y - m x) * p0| := abs_add_le _ _
          _ = |m y| * |p1 - p0| + |m y - m x| * |p0| := by rw [abs_mul, abs_mul]
          _ = |m y| * |p1 - p0| + |m y - m x| * p0 := by
              rw [abs_of_nonneg (mul_nonneg hr_pos.le (negPart_nonneg _))]
          _ ≤ (Mm + (Lm : ℝ)) * ((Cv : ℝ) * r ^ (1 + α)) + ((Lm : ℝ) * r) * (Mv * r) := by
              have hp0_nn : 0 ≤ p0 := mul_nonneg hr_pos.le (negPart_nonneg _)
              gcongr
          _ = (Mm + (Lm : ℝ)) * (Cv : ℝ) * r ^ (1 + α) + (Lm : ℝ) * Mv * (r * r) := by ring
          _ ≤ (Mm + (Lm : ℝ)) * (Cv : ℝ) * r ^ (1 + α) + (Lm : ℝ) * Mv * r ^ (1 + α) := by
              gcongr
          _ = ((Mm + (Lm : ℝ)) * (Cv : ℝ) + (Lm : ℝ) * Mv) * r ^ (1 + α) := by ring
      calc |m y * (p1 - p0) + (m y - m x) * p0| * r
          ≤ (((Mm + (Lm : ℝ)) * (Cv : ℝ) + (Lm : ℝ) * Mv) * r ^ (1 + α)) * r :=
            mul_le_mul_of_nonneg_right hinner hr_pos.le
        _ = ((Mm + (Lm : ℝ)) * (Cv : ℝ) + (Lm : ℝ) * Mv) * r ^ (2 + α) := by
            rw [mul_assoc, mul_comm (r ^ (1 + α)) r, ← Real.rpow_one_add' hr_pos.le]
            · congr 2; ring
            · linarith [hreg.alpha_pos]
    -- Integrate the pointwise bound over `[0, 2π]`.
    have hcont1 : Continuous fun θ : ℝ ↦
        m (x + r • eTheta θ) *
          posPart (-⟪v (x + r • eTheta θ) - v x, eTheta θ⟫_ℝ) * r := by
      have hmap : Continuous fun θ : ℝ ↦ x + r • eTheta θ :=
        continuous_const.add (continuous_eTheta.const_smul r)
      have hm_θ : Continuous fun θ : ℝ ↦ m (x + r • eTheta θ) :=
        hm_cont.comp_continuous hmap fun θ ↦ hball_sub x hx <| by
          simp [mem_closedBall, dist_eq_norm, norm_smul, abs_of_pos hr_pos, norm_eTheta, hr_lt.le]
      have hv_θ : Continuous fun θ : ℝ ↦ v (x + r • eTheta θ) :=
        hreg.v_diff.continuousOn.comp_continuous hmap fun θ ↦ hKρ'_sub <| hball_sub x hx <| by
          simp [mem_closedBall, dist_eq_norm, norm_smul, abs_of_pos hr_pos, norm_eTheta, hr_lt.le]
      exact (hm_θ.mul (((hv_θ.sub continuous_const).inner continuous_eTheta).neg.max
        continuous_const)).mul continuous_const
    have hcont2 : Continuous fun θ : ℝ ↦
        r ^ 2 * m x * negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ :=
      continuous_const.mul (continuous_negPart.comp
        (((fderiv ℝ v x).continuous.comp continuous_eTheta).inner continuous_eTheta))
    have heq_int : influxRadius m v x r -
          r ^ 2 * m x * ∫ θ in (0 : ℝ)..(2 * π),
            negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ =
        ∫ θ in (0 : ℝ)..(2 * π),
          (m (x + r • eTheta θ) * posPart (-⟪v (x + r • eTheta θ) - v x, eTheta θ⟫_ℝ) * r -
            r ^ 2 * m x * negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ) := by
      rw [influxRadius, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
          (hcont2.intervalIntegrable _ _)]
    rw [heq_int]
    calc |∫ θ in (0 : ℝ)..(2 * π),
            (m (x + r • eTheta θ) * posPart (-⟪v (x + r • eTheta θ) - v x, eTheta θ⟫_ℝ) * r -
              r ^ 2 * m x * negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ)|
        ≤ ∫ θ in (0 : ℝ)..(2 * π),
            |m (x + r • eTheta θ) * posPart (-⟪v (x + r • eTheta θ) - v x, eTheta θ⟫_ℝ) * r -
              r ^ 2 * m x * negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ ∫ _ in (0 : ℝ)..(2 * π),
            ((Mm + (Lm : ℝ)) * (Cv : ℝ) + (Lm : ℝ) * Mv) * r ^ (2 + α) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            ((hcont1.sub hcont2).abs.intervalIntegrable _ _)
            (intervalIntegrable_const) ?_
          intro θ _
          exact hpt θ
      _ = 2 * π * ((Mm + (Lm : ℝ)) * (Cv : ℝ) + (Lm : ℝ) * Mv) * r ^ (2 + α) := by
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, zero_lt_one, 0, le_rfl, by simp [hKne], by simp [hKne]⟩

/-- Limit consequence of Lemma 3.1: `lim_{r→0⁺} F_r(x) / (π r²) = (m(x)/π) I(A(x))`. -/
theorem lemma_3_1_influx_limit {Ω : Opens R2} {v : R2 → R2} {m : R2 → ℝ} {α : ℝ}
    (hreg : LocalRegularity Ω v m α) {x : R2} (hx : x ∈ (Ω : Set R2)) :
    Tendsto (fun r : ℝ ↦ influxRadius m v x r / (π * r ^ 2)) (𝓝[>] 0)
      (𝓝 (m x / π * collisionIntegral (symmVelGrad v x))) := by
  obtain ⟨ρ, hρ, C, hC, _, hbound⟩ :=
    lemma_3_1_influx_asymptotics hreg (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx)
  have hgoal_eq : m x / π * collisionIntegral (symmVelGrad v x) =
      m x / π * ∫ θ in (0 : ℝ)..(2 * π), negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ := by
    unfold collisionIntegral
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [inner_fderiv_eTheta_eq]
  rw [hgoal_eq]
  have htend_rhs : Tendsto (fun r : ℝ ↦ (C / π) * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hrα : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[≥] 0) (𝓝 (0 ^ α)) :=
        (Real.continuousAt_rpow_const 0 α (Or.inr hreg.alpha_pos.le)).continuousWithinAt
      rw [Real.zero_rpow hreg.alpha_pos.ne'] at h1
      exact h1.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    simpa using hrα.const_mul (C / π)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ htend_rhs
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hr_pos : 0 < r := hr.1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
  have hb := hbound x (mem_singleton x) r hr_pos hr.2
  have heq : influxRadius m v x r / (π * r ^ 2) -
        m x / π * ∫ θ in (0 : ℝ)..(2 * π), negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ =
      (influxRadius m v x r -
          r ^ 2 * m x * ∫ θ in (0 : ℝ)..(2 * π),
            negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ) / (π * r ^ 2) := by
    field_simp
  rw [norm_norm, Real.norm_eq_abs, heq, abs_div,
    abs_of_pos (show 0 < π * r ^ 2 by positivity)]
  calc |influxRadius m v x r -
          r ^ 2 * m x * ∫ θ in (0 : ℝ)..(2 * π),
            negPart ⟪fderiv ℝ v x (eTheta θ), eTheta θ⟫_ℝ| / (π * r ^ 2)
      ≤ (C * r ^ (2 + α)) / (π * r ^ 2) :=
        div_le_div_of_nonneg_right hb (by positivity)
    _ = (C / π) * r ^ α := by
        rw [Real.rpow_add hr_pos, Real.rpow_two]
        field_simp

/-! ### Proposition 3.2: Explicit form of the collision integral -/

private lemma integral_negPart_cos_add (c d : ℝ) (hc : |c| < d) :
    ∫ θ in (0 : ℝ)..(2 * π), negPart (c + d * Real.cos (2 * θ)) =
      2 * Real.sqrt (d ^ 2 - c ^ 2) - 2 * c * Real.arccos (c / d) := by
  have hd : 0 < d := lt_of_le_of_lt (abs_nonneg c) hc
  have hper : Function.Periodic (fun t : ℝ ↦ negPart (c + d * Real.cos t)) (2 * π) := by
    intro t
    simp [Real.cos_add_two_pi]
  -- Change of variable `t = 2 * θ` and `2π`-periodicity.
  have hsub : ∫ θ in (0 : ℝ)..(2 * π), negPart (c + d * Real.cos (2 * θ)) =
      ∫ t in (0 : ℝ)..(2 * π), negPart (c + d * Real.cos t) := by
    have h1 := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ negPart (c + d * Real.cos t)) (a := (0 : ℝ)) (b := 2 * π) (c := 2) two_ne_zero
    rw [mul_zero, show (2 : ℝ) * (2 * π) = 2 * π + 2 * π by ring] at h1
    have h2 : ∫ t in (0 : ℝ)..(2 * π + 2 * π), negPart (c + d * Real.cos t) =
        (∫ t in (0 : ℝ)..(2 * π), negPart (c + d * Real.cos t)) +
        ∫ t in (2 * π)..(2 * π + 2 * π), negPart (c + d * Real.cos t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_negPart.comp (continuous_const.add
          (continuous_const.mul Real.continuous_cos))).intervalIntegrable _ _)
        ((continuous_negPart.comp (continuous_const.add
          (continuous_const.mul Real.continuous_cos))).intervalIntegrable _ _)).symm
    have h3 : ∫ t in (2 * π)..(2 * π + 2 * π), negPart (c + d * Real.cos t) =
        ∫ t in (0 : ℝ)..(2 * π), negPart (c + d * Real.cos t) := by
      have := hper.intervalIntegral_add_eq (2 * π) 0
      simpa using this
    rw [h1, h2, h3]
    simp [smul_eq_mul]
    ring
  rw [hsub]
  -- Split `[0, 2π]` at `θ₀ = arccos (-c / d)` and `2π - θ₀`.
  let θ₀ := Real.arccos (-c / d)
  have hcd_abs : |-c / d| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hd]
    exact (div_lt_one hd).mpr hc
  have hcd_mem : -c / d ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hcd_abs
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr hcd_mem.2
  have hθ₀_lt_pi : θ₀ < π := Real.arccos_lt_pi.mpr hcd_mem.1
  have hcos_θ₀ : Real.cos θ₀ = -c / d := Real.cos_arccos hcd_mem.1.le hcd_mem.2.le
  have hsin_θ₀ : Real.sin θ₀ = Real.sqrt (d ^ 2 - c ^ 2) / d := by
    rw [Real.sin_arccos]
    have hsq_eq : 1 - (-c / d) ^ 2 = (d ^ 2 - c ^ 2) / d ^ 2 := by field_simp
    have hnum_nn : 0 ≤ d ^ 2 - c ^ 2 := by
      have : c ^ 2 < d ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
      linarith
    rw [hsq_eq, Real.sqrt_div hnum_nn, Real.sqrt_sq hd.le]
  have hcont_f : Continuous fun t : ℝ ↦ negPart (c + d * Real.cos t) :=
    continuous_negPart.comp (continuous_const.add (continuous_const.mul Real.continuous_cos))
  have hsplit : ∫ t in (0 : ℝ)..(2 * π), negPart (c + d * Real.cos t) =
      (∫ t in (0 : ℝ)..θ₀, negPart (c + d * Real.cos t)) +
      (∫ t in θ₀..(2 * π - θ₀), negPart (c + d * Real.cos t)) +
      (∫ t in (2 * π - θ₀)..(2 * π), negPart (c + d * Real.cos t)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont_f.intervalIntegrable _ _) (hcont_f.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hcont_f.intervalIntegrable _ _) (hcont_f.intervalIntegrable _ _)]
  rw [hsplit]
  have hzero1 : ∫ t in (0 : ℝ)..θ₀, negPart (c + d * Real.cos t) = 0 := by
    rw [intervalIntegral.integral_of_le hθ₀_pos.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hcos_ge : Real.cos θ₀ ≤ Real.cos t :=
      Real.strictAntiOn_cos.antitoneOn ⟨ht.1.le, ht.2.trans hθ₀_lt_pi.le⟩
        ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩ ht.2
    have hnonneg : 0 ≤ c + d * Real.cos t := by
      have h1 : d * Real.cos θ₀ = -c := by rw [hcos_θ₀]; field_simp
      nlinarith
    rw [negPart_def, max_eq_right (by linarith)]
  have hzero2 : ∫ t in (2 * π - θ₀)..(2 * π), negPart (c + d * Real.cos t) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hcos_eq : Real.cos t = Real.cos (2 * π - t) := by
      rw [Real.cos_two_pi_sub]
    have hcos_ge : Real.cos θ₀ ≤ Real.cos (2 * π - t) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩ (by linarith [ht.1])
    have hnonneg : 0 ≤ c + d * Real.cos t := by
      rw [hcos_eq]
      have h1 : d * Real.cos θ₀ = -c := by rw [hcos_θ₀]; field_simp
      nlinarith
    rw [negPart_def, max_eq_right (by linarith)]
  have hmid : ∫ t in θ₀..(2 * π - θ₀), negPart (c + d * Real.cos t) =
      ∫ t in θ₀..(2 * π - θ₀), -(c + d * Real.cos t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith)] at ht
    have hcos_le : Real.cos t ≤ Real.cos θ₀ := by
      by_cases hle : t ≤ π
      · exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
          ⟨hθ₀_pos.le.trans ht.1, hle⟩ ht.1
      · rw [← Real.cos_two_pi_sub t]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
          ⟨by linarith [ht.2], by linarith⟩ (by linarith [ht.2])
    have hnonpos : c + d * Real.cos t ≤ 0 := by
      have h1 : d * Real.cos θ₀ = -c := by rw [hcos_θ₀]; field_simp
      nlinarith
    rw [negPart_def, max_eq_left (by linarith)]
  rw [hzero1, hzero2, zero_add, add_zero, hmid]
  have hftc : ∫ t in θ₀..(2 * π - θ₀), -(c + d * Real.cos t) =
      (-c * (2 * π - θ₀) - d * Real.sin (2 * π - θ₀)) - (-c * θ₀ - d * Real.sin θ₀) := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -c * s - d * Real.sin s)
        (-(c + d * Real.cos t)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      have h2 : HasDerivAt (fun s : ℝ ↦ d * Real.sin s) (d * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul d
      convert h1.sub h2 using 1
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((continuous_const.add (continuous_const.mul Real.continuous_cos)).neg.intervalIntegrable _ _)
  rw [hftc, Real.sin_two_pi_sub, hsin_θ₀]
  have harccos_eq : π - θ₀ = Real.arccos (c / d) := by
    dsimp [θ₀]
    rw [show -c / d = -(c / d) by ring, Real.arccos_neg]
    ring
  have hd_ne : d ≠ 0 := hd.ne'
  calc (-c * (2 * π - θ₀) - d * -(Real.sqrt (d ^ 2 - c ^ 2) / d)) -
          (-c * θ₀ - d * (Real.sqrt (d ^ 2 - c ^ 2) / d))
      = 2 * Real.sqrt (d ^ 2 - c ^ 2) - 2 * c * (π - θ₀) := by field_simp; ring
    _ = 2 * Real.sqrt (d ^ 2 - c ^ 2) - 2 * c * Real.arccos (c / d) := by rw [harccos_eq]

private lemma collisionIntegral_diag (l₁ l₂ : ℝ) :
    collisionIntegral (Matrix.diagonal ![l₁, l₂]) =
      ∫ θ in (0 : ℝ)..(2 * π),
        negPart ((l₁ + l₂) / 2 + (l₁ - l₂) / 2 * Real.cos (2 * θ)) := by
  unfold collisionIntegral
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1
  simp only [matQuadForm, Matrix.diagonal_apply, Fin.sum_univ_two, eTheta_apply_zero,
    eTheta_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
  have h1 : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
    rw [Real.cos_two_mul]; ring
  have h2 : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  calc Real.cos θ * l₁ * Real.cos θ + Real.sin θ * l₂ * Real.sin θ
      = l₁ * Real.cos θ ^ 2 + l₂ * Real.sin θ ^ 2 := by ring
    _ = l₁ * ((1 + Real.cos (2 * θ)) / 2) + l₂ * ((1 - Real.cos (2 * θ)) / 2) := by rw [h1, h2]
    _ = (l₁ + l₂) / 2 + (l₁ - l₂) / 2 * Real.cos (2 * θ) := by ring

/-- Any `2 × 2` orthogonal matrix maps `e(θ)` to `e(φ ± θ)` for some `φ : ℝ`. -/
private lemma orthogonal_two_apply_eTheta (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    ∃ (φ : ℝ) (s : ℝ), (s = 1 ∨ s = -1) ∧
      ∀ θ : ℝ, Q.1.mulVec (fun i ↦ eTheta θ i) = fun i ↦ eTheta (φ + s * θ) i := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Q.1
  have hQtQ : Mᵀ * M = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp Q.2
    simpa [M, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using this
  have hcol0 : M 0 0 ^ 2 + M 1 0 ^ 2 = 1 := by
    have := congrFun (congrFun hQtQ 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two] at this
    nlinarith
  have hcol1 : M 0 1 ^ 2 + M 1 1 ^ 2 = 1 := by
    have := congrFun (congrFun hQtQ 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two] at this
    nlinarith
  have horth : M 0 0 * M 0 1 + M 1 0 * M 1 1 = 0 := by
    have := congrFun (congrFun hQtQ 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at this
    simpa using this
  -- Choose `φ` such that `(cos φ, sin φ) = (M 0 0, M 1 0)`.
  let z : ℂ := ⟨M 0 0, M 1 0⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have : M 0 0 * M 0 0 + M 1 0 * M 1 0 = 1 := by nlinarith
    rw [this, Real.sqrt_one]
  let φ := z.arg
  have hcosφ : Real.cos φ = M 0 0 := by
    have := Complex.cos_arg (show z ≠ 0 by intro h; simp [h] at hz)
    simpa [φ, hz] using this
  have hsinφ : Real.sin φ = M 1 0 := by
    have := Complex.sin_arg z
    simpa [φ, hz] using this
  -- The second column is either `(-sin φ, cos φ)` (rotation) or `(sin φ, -cos φ)` (reflection).
  have hdet_sq : (M 0 0 * M 1 1 - M 1 0 * M 0 1) ^ 2 = 1 := by nlinarith
  rcases sq_eq_one_iff.mp hdet_sq with hrot | hrefl
  · refine ⟨φ, 1, Or.inl rfl, fun θ ↦ ?_⟩
    have h01 : M 0 1 = -M 1 0 := by
      have : M 0 1 = -(M 1 0) * (M 0 0 * M 1 1 - M 1 0 * M 0 1) := by nlinarith
      rw [hrot] at this; linarith
    have h11 : M 1 1 = M 0 0 := by
      have : M 1 1 = M 0 0 * (M 0 0 * M 1 1 - M 1 0 * M 0 1) := by nlinarith
      rw [hrot] at this; linarith
    funext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      change M 0 0 * eTheta θ 0 + M 0 1 * eTheta θ 1 = eTheta (φ + 1 * θ) 0
      simp only [eTheta_apply_zero, eTheta_apply_one, one_mul, Real.cos_add]
      rw [h01, ← hcosφ, ← hsinφ]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      change M 1 0 * eTheta θ 0 + M 1 1 * eTheta θ 1 = eTheta (φ + 1 * θ) 1
      simp only [eTheta_apply_zero, eTheta_apply_one, one_mul, Real.sin_add]
      rw [h11, ← hcosφ, ← hsinφ]
  · refine ⟨φ, -1, Or.inr rfl, fun θ ↦ ?_⟩
    have h01 : M 0 1 = M 1 0 := by
      have : M 0 1 = -(M 1 0) * (M 0 0 * M 1 1 - M 1 0 * M 0 1) := by nlinarith
      rw [hrefl] at this; linarith
    have h11 : M 1 1 = -M 0 0 := by
      have : M 1 1 = M 0 0 * (M 0 0 * M 1 1 - M 1 0 * M 0 1) := by nlinarith
      rw [hrefl] at this; linarith
    funext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      change M 0 0 * eTheta θ 0 + M 0 1 * eTheta θ 1 = eTheta (φ + -1 * θ) 0
      simp only [eTheta_apply_zero, eTheta_apply_one, neg_one_mul, ← sub_eq_add_neg, Real.cos_sub]
      rw [h01, ← hcosφ, ← hsinφ]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      change M 1 0 * eTheta θ 0 + M 1 1 * eTheta θ 1 = eTheta (φ + -1 * θ) 1
      simp only [eTheta_apply_zero, eTheta_apply_one, neg_one_mul, ← sub_eq_add_neg, Real.sin_sub]
      rw [h11, ← hcosφ, ← hsinφ]; ring

/-- **Orthogonal invariance of `I(A)`**: for any real symmetric `2 × 2` matrix `A`, `I(A)` equals
`I(diag(l₁, l₂))` for any ordered eigenvalues `l₁ ≥ l₂` of `A`. -/
theorem collisionIntegral_eq_diag_eigenvalues (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.IsSymm) (l₁ l₂ : ℝ) (_hge : l₂ ≤ l₁)
    (hspec : A.trace = l₁ + l₂ ∧ A.det = l₁ * l₂) :
    collisionIntegral A = collisionIntegral (Matrix.diagonal ![l₁, l₂]) := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  let Q := hH.eigenvectorUnitary
  let ev := hH.eigenvalues
  have hdiag : A = (Q : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ev *
      (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    have := hH.spectral_theorem
    simpa [Q, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using this
  -- Identify the unordered pair `{ev 0, ev 1}` with `{l₁, l₂}`.
  have hsum : ev 0 + ev 1 = l₁ + l₂ := by
    have htr : A.trace = ∑ i : Fin 2, ev i := by
      have := hH.trace_eq_sum_eigenvalues
      simpa [ev] using this
    rw [Fin.sum_univ_two] at htr
    linarith [hspec.1]
  have hprod : ev 0 * ev 1 = l₁ * l₂ := by
    have hdet : A.det = ∏ i : Fin 2, ev i := by
      have := hH.det_eq_prod_eigenvalues
      simpa [ev] using this
    rw [Fin.prod_univ_two] at hdet
    linarith [hspec.2]
  have hpair : (ev 0 = l₁ ∧ ev 1 = l₂) ∨ (ev 0 = l₂ ∧ ev 1 = l₁) := by
    have : (ev 0 - l₁) * (ev 0 - l₂) = 0 := by
      calc (ev 0 - l₁) * (ev 0 - l₂)
          = ev 0 ^ 2 - (l₁ + l₂) * ev 0 + l₁ * l₂ := by ring
        _ = ev 0 ^ 2 - (ev 0 + ev 1) * ev 0 + ev 0 * ev 1 := by rw [← hsum, ← hprod]
        _ = 0 := by ring
    rcases mul_eq_zero.mp this with h0 | h0
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  -- Show `I(A) = I(diag(ev 0, ev 1))` by orthogonal change of variable.
  let Qt : Matrix.orthogonalGroup (Fin 2) ℝ :=
    ⟨(Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ, by
      rw [Matrix.mem_orthogonalGroup_iff]
      have := Matrix.mem_unitaryGroup_iff'.mp Q.2
      simpa [Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using this⟩
  obtain ⟨φ, s, hs, hQθ⟩ := orthogonal_two_apply_eTheta Qt
  have hI_eq_ev : collisionIntegral A = collisionIntegral (Matrix.diagonal ev) := by
    unfold collisionIntegral
    have hpt : ∀ θ : ℝ, matQuadForm A (eTheta θ) =
        matQuadForm (Matrix.diagonal ev) (eTheta (φ + s * θ)) := by
      intro θ
      rw [matQuadForm_eq_dotProduct, matQuadForm_eq_dotProduct]
      conv_lhs => rw [hdiag]
      have hmul : ((Q : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ev *
            (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).mulVec (fun i ↦ eTheta θ i) =
          (Q : Matrix (Fin 2) (Fin 2) ℝ).mulVec
            ((Matrix.diagonal ev).mulVec (Qt.1.mulVec (fun i ↦ eTheta θ i))) := by
        rw [Matrix.mul_assoc]
        simp [Qt, Matrix.mulVec_mulVec]
      rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        show (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = Qt.1 from rfl, hQθ θ]
    simp_rw [hpt]
    let g : ℝ → ℝ := fun ϑ ↦ negPart (matQuadForm (Matrix.diagonal ev) (eTheta ϑ))
    have hper : Function.Periodic g (2 * π) := by
      intro ϑ
      simp [g, eTheta_add_two_pi]
    rcases hs with rfl | rfl
    · simp only [one_mul]
      have h1 := intervalIntegral.integral_comp_add_left g φ (a := (0 : ℝ)) (b := 2 * π)
      rw [h1, add_zero, hper.intervalIntegral_add_eq φ 0, zero_add]
    · simp only [neg_one_mul, ← sub_eq_add_neg]
      have h1 := intervalIntegral.integral_comp_sub_left g φ (a := (0 : ℝ)) (b := 2 * π)
      rw [h1, sub_zero]
      have h2 := hper.intervalIntegral_add_eq (φ - 2 * π) 0
      rw [show φ - 2 * π + 2 * π = φ by ring, zero_add] at h2
      exact h2
  rw [hI_eq_ev]
  rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have : ev = ![l₁, l₂] := by funext i; fin_cases i <;> assumption
    rw [this]
  · rw [show ev = ![l₂, l₁] by funext i; fin_cases i <;> assumption]
    rw [collisionIntegral_diag, collisionIntegral_diag]
    -- `cos(2(θ + π/2)) = -cos(2θ)` swaps the two eigenvalues.
    let g : ℝ → ℝ := fun θ ↦
      negPart ((l₁ + l₂) / 2 + (l₁ - l₂) / 2 * Real.cos (2 * θ))
    have hper : Function.Periodic g (2 * π) := by
      intro θ
      simp only [g]
      congr 3
      rw [show 2 * (θ + 2 * π) = 2 * θ + 2 * π + 2 * π by ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi]
    have hshift : ∀ θ : ℝ,
        (l₂ + l₁) / 2 + (l₂ - l₁) / 2 * Real.cos (2 * θ) =
        (l₁ + l₂) / 2 + (l₁ - l₂) / 2 * Real.cos (2 * (θ + π / 2)) := by
      intro θ
      rw [show 2 * (θ + π / 2) = 2 * θ + π by ring, Real.cos_add_pi]
      ring
    simp_rw [hshift]
    have h1 := intervalIntegral.integral_comp_add_right g (π / 2) (a := (0 : ℝ)) (b := 2 * π)
    rw [h1, zero_add, add_comm (2 * π) (π / 2), hper.intervalIntegral_add_eq (π / 2) 0, zero_add]

/-- **Proposition 3.2 (`prop:collision_integral`)**: Exact 3-case closed form of the collision
integral `I(A)` for a real symmetric `2 × 2` matrix `A` with eigenvalues `l₁ ≥ l₂`. -/
theorem proposition_3_2_collision_integral (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.IsSymm) (l₁ l₂ : ℝ) (hge : l₂ ≤ l₁)
    (hspec : A.trace = l₁ + l₂ ∧ A.det = l₁ * l₂) :
    collisionIntegral A =
      if 0 ≤ l₂ then 0
      else if l₁ ≤ 0 then -π * (l₁ + l₂)
      else 2 * Real.sqrt (-l₁ * l₂) -
        (l₁ + l₂) * Real.arccos ((l₁ + l₂) / (l₁ - l₂)) := by
  rw [collisionIntegral_eq_diag_eigenvalues A hA l₁ l₂ hge hspec, collisionIntegral_diag]
  set c := (l₁ + l₂) / 2
  set d := (l₁ - l₂) / 2
  split_ifs with h1 h2
  · rw [intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦ ?_
    have hcos : -1 ≤ Real.cos (2 * θ) := Real.neg_one_le_cos _
    have hd : 0 ≤ d := by dsimp [d]; linarith
    have hnonneg : 0 ≤ c + d * Real.cos (2 * θ) := by dsimp [c, d]; nlinarith
    rw [negPart_def, max_eq_right (by linarith)]
  · have hcos_le : ∀ θ : ℝ, Real.cos (2 * θ) ≤ 1 := fun θ ↦ Real.cos_le_one _
    have hnonpos : ∀ θ : ℝ, c + d * Real.cos (2 * θ) ≤ 0 := by
      intro θ
      have hd : 0 ≤ d := by dsimp [d]; linarith
      dsimp [c, d]
      nlinarith [hcos_le θ]
    have hcongr : ∫ θ in (0 : ℝ)..(2 * π), negPart (c + d * Real.cos (2 * θ)) =
        ∫ θ in (0 : ℝ)..(2 * π), (-c - d * Real.cos (2 * θ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [negPart_def, max_eq_left (by linarith [hnonpos θ])]
      ring
    rw [hcongr]
    have hftc : ∫ θ in (0 : ℝ)..(2 * π), (-c - d * Real.cos (2 * θ)) =
        (-c * (2 * π) - d / 2 * Real.sin (2 * (2 * π))) -
        (-c * 0 - d / 2 * Real.sin (2 * 0)) := by
      have hderiv : ∀ θ : ℝ, HasDerivAt (fun s : ℝ ↦ -c * s - d / 2 * Real.sin (2 * s))
          (-c - d * Real.cos (2 * θ)) θ := by
        intro θ
        have hd1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) θ := by
          simpa using (hasDerivAt_id θ).const_mul (-c)
        have hd2 : HasDerivAt (fun s : ℝ ↦ d / 2 * Real.sin (2 * s)) (d * Real.cos (2 * θ)) θ := by
          have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * θ) * 2) θ := by
            have h := (Real.hasDerivAt_sin (2 * θ)).comp θ
              (by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ))
            exact h
          have hs' := hs.const_mul (d / 2)
          convert hs' using 1
          ring
        exact hd1.sub hd2
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
        ((continuous_const.sub (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)
    rw [hftc, show (2 : ℝ) * (2 * π) = 2 * π + 2 * π by ring, Real.sin_add_two_pi,
      Real.sin_two_pi, mul_zero]
    simp only [c, mul_zero, Real.sin_zero]
    ring
  · push Not at h1 h2
    have hd_sq_sub : d ^ 2 - c ^ 2 = -l₁ * l₂ := by simp only [c, d]; ring
    have hc_lt_d : |c| < d := by
      have hd_pos : 0 < d := by simp only [d]; linarith
      have : c ^ 2 < d ^ 2 := by nlinarith
      nlinarith [sq_abs c, abs_nonneg c]
    rw [integral_negPart_cos_add c d hc_lt_d, hd_sq_sub]
    have hcd : c / d = (l₁ + l₂) / (l₁ - l₂) := by
      simp only [c, d]; field_simp
    have h2c : 2 * c = l₁ + l₂ := by simp only [c]; ring
    rw [hcd, h2c]

/-- **Remark 3.3 (`rem:traceless_collision_integral`)**: In the traceless case `tr A = 0`,
the collision integral simplifies to `I(A) = 2 √(-det A)`. -/
theorem remark_3_3_traceless_collision_integral (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.IsSymm) (htr : A.trace = 0) :
    collisionIntegral A = 2 * Real.sqrt (-A.det) := by
  have hdet_nonpos : A.det ≤ 0 := by
    have htr' : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    have hsym : A 1 0 = A 0 1 := by
      have := congrFun (congrFun hA 0) 1
      simpa [Matrix.transpose_apply] using this
    rw [Matrix.det_fin_two, hsym]
    have h11 : A 1 1 = -A 0 0 := by linarith
    rw [h11]
    nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1)]
  let l₁ := Real.sqrt (-A.det)
  have hl₁_nonneg : 0 ≤ l₁ := Real.sqrt_nonneg _
  have hspec : A.trace = l₁ + (-l₁) ∧ A.det = l₁ * (-l₁) := by
    refine ⟨by linarith, ?_⟩
    have : l₁ * l₁ = -A.det := Real.mul_self_sqrt (by linarith)
    linarith
  have := proposition_3_2_collision_integral A hA l₁ (-l₁) (by linarith) hspec
  rw [this]
  split_ifs with h1 h2
  · have hl0 : l₁ = 0 := le_antisymm (by linarith) hl₁_nonneg
    simp [l₁, hl0]
  · have hl0 : l₁ = 0 := le_antisymm h2 hl₁_nonneg
    simp [l₁, hl0]
  · simp only [add_neg_cancel, zero_mul, sub_zero, neg_mul, mul_neg, neg_neg,
      show l₁ * l₁ = -A.det from Real.mul_self_sqrt (by linarith)]

end Papers.arxiv_2611_07837
