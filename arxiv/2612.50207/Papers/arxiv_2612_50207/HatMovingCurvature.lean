/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatMovingKernels
public import Papers.arxiv_2612_50207.HatLimitCurvature
public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Tactic

/-! # Curvature at moving spectral levels and critical points -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

/-- At an interior solution, the second derivative of the limiting inverse
Stieltjes map equals minus the slope of the scalar equation divided by `u²`. -/
theorem hatLimitMap_curvature_eq (μ : Measure ℝ) [IsFiniteMeasure μ] {H t u γ : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) (hroot : hatLimitEquation μ t u = γ) :
    deriv (deriv (hatLimitMap μ γ t)) u = -deriv (hatLimitEquation μ t) u / u^2 := by
  obtain ⟨_, hd⟩ := hatLimitEquation_deriv_integral μ hμ ht hH hu
  have hnear : deriv (hatLimitMap μ γ t) =ᶠ[𝓝 u]
      (fun v ↦ (γ - hatLimitEquation μ t v)/v^2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (hatLimitMap_hasDerivAt μ γ hμ ht hH hv).deriv
  have hz := (hd.const_sub γ).fun_div ((hasDerivAt_id u).pow 2) (pow_ne_zero 2 hu.1.ne')
  rw [hnear.deriv_eq]
  change deriv (fun v ↦ (γ - hatLimitEquation μ t v) / (id ^ (2 : ℕ)) v) u = _
  rw [hz.deriv, hd.deriv, hroot]
  simp [id]
  field_simp [hu.1.ne']

/-- Curvature converges at moving levels and solutions of the finite scalar
equation. The finite target may vary with the spectrum. -/
theorem hatSpectral_moving_curvature {α : Type*} (l : Filter α) (N : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (T U Γ : α → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H t u γ : ℝ} (hT : Tendsto T l (𝓝 t)) (hU : Tendsto U l (𝓝 u))
    (ht : 0 < t) (hH : t^2 < H) (hu : u ∈ Ioo 0 (t/(H-t^2)))
    (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hnn : ∀ᶠ a in l, ∀ j, 0 ≤ h a j) (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H)
    (hw : HasWeakHatLimit l N h μ)
    (hroot : ∀ᶠ a in l, finiteEdgeEquation (finiteSchurWeights (h a) (T a)) (U a) = Γ a)
    (hrootLim : hatLimitEquation μ t u = γ) :
    Tendsto (fun a ↦ deriv (deriv (finiteEdgeMap (Γ a) (finiteSchurWeights (h a) (T a)))) (U a))
      l (𝓝 (deriv (deriv (hatLimitMap μ γ t)) u)) := by
  have hD := hatSpectral_moving_equation_deriv l N h T U μ hT hU ht hH hu hmax hnn hμ hw
  have hden : Tendsto (fun a ↦ 1+U a*(T a-(⨆ j,h a j)/T a)) l (𝓝 (1+u*(t-H/t))) :=
    tendsto_const_nhds.add (hU.mul (hT.sub (hmax.div hT ht.ne')))
  rw [hatLimitMap_curvature_eq μ hμ ht hH hu hrootLim]
  apply (hD.neg.div (hU.pow 2) (pow_ne_zero 2 hu.1.ne')).congr'
  filter_upwards [hroot,hT.eventually_const_lt ht,hU.eventually_const_lt hu.1,
    hden.eventually_const_lt (hatDen_pos ht hH hu (le_refl H))] with a ha hta hua hda
  apply (finiteEdgeMap_curvature_eq (Γ a) _ hua.ne' _ ha).symm
  intro j
  have hj := div_le_div_of_nonneg_right (le_ciSup (finite_range (h a)).bddAbove j) hta.le
  exact (hda.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hj (T a))
    hua.le) 1)).ne'

/-- Specialization to the selected finite Schur critical point. For a positive
aspect ratio the limiting curvature is strictly negative. -/
theorem hatSpectral_selected_curvature_tendsto {α : Type*} (l : Filter α) (N p : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (T : α → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H t u γ : ℝ} (hT : Tendsto T l (𝓝 t))
    (hU : Tendsto (fun a ↦ finiteSchurCriticalPoint (p a) (h a) (T a)) l (𝓝 u))
    (ht : 0 < t) (hH : t^2 < H) (hγ : 0 < γ) (hu : u ∈ Ioo 0 (t/(H-t^2)))
    (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hdim : ∀ᶠ a in l, 0 < N a ∧ 0 < p a) (hnn : ∀ᶠ a in l, ∀ j, 0 ≤ h a j)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (hw : HasWeakHatLimit l N h μ)
    (hrootLim : hatLimitEquation μ t u = γ) :
    let z := fun a ↦ finiteEdgeMap ((p a : ℝ)/N a) (finiteSchurWeights (h a) (T a))
    Tendsto (fun a ↦ deriv (deriv (z a)) (finiteSchurCriticalPoint (p a) (h a) (T a)))
      l (𝓝 (deriv (deriv (hatLimitMap μ γ t)) u)) ∧
      deriv (deriv (hatLimitMap μ γ t)) u < 0 := by
  intro z
  refine ⟨hatSpectral_moving_curvature l N h T _ _ μ hT hU ht hH hu hmax hnn hμ hw ?_ hrootLim,
    hatLimitMap_curvature_neg μ hμ ht hH hγ hu hrootLim⟩
  filter_upwards [hdim,hT.eventually_const_lt ht,(hT.pow 2).eventually_lt hmax hH]
    with a ha hta htop
  exact (finiteSchurCriticalPoint_spec ha.1 ha.2 (h a) hta ((Real.lt_sqrt hta.le).mpr htop)).2

end Papers.arxiv_2612_50207
