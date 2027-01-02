/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatLimitCurvature
public import Papers.arxiv_2612_50207.HatSpectralWeakTests
public import Papers.arxiv_2612_50207.HatLimitCrossing
public import Papers.arxiv_2612_50207.GramRidgeWeakTransfer
import Mathlib.Tactic

/-! # Spectral averages at moving Schur parameters -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

/-- Weak convergence of finite spectra also tests a moving kernel when it is jointly
continuous along a compact interval containing all the spectra eventually. -/
theorem hatSpectral_moving_test {α P : Type*} [TopologicalSpace P] {l : Filter α}
    {N : α → ℕ} {h : ∀ a, Fin (N a) → ℝ} {μ : Measure ℝ}
    {p : α → P} {p₀ : P} (hp : Tendsto p l (𝓝 p₀))
    {B : ℝ} (hB : 0 ≤ B) (hs : ∀ᶠ a in l, ∀ j, h a j ∈ Icc 0 B)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 B) (hw : HasWeakHatLimit l N h μ)
    (F : P × ℝ → ℝ) (hc : ∀ s ∈ Icc 0 B, ContinuousAt F (p₀,s)) :
    Tendsto (fun a ↦ (N a : ℝ)⁻¹ * ∑ j, F (p a,h a j)) l
      (𝓝 (∫ s, F (p₀,s) ∂μ)) := by
  have hf (s : ℝ) (hs : s ∈ Icc 0 B) : ContinuousAt (fun s ↦ F (p₀,s)) s :=
    (hc s hs).comp (continuousAt_const.prodMk continuousAt_id)
  have hfixed := hat_test_on_interval hw hB hs hμ
    (show ContinuousOn (fun s ↦ F (p₀,s)) (Icc 0 B) from
      fun s hmem ↦ (hf s hmem).continuousWithinAt)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear : ∀ᶠ x in 𝓝 p₀, ∀ s ∈ Icc 0 B, dist (F (x,s)) (F (p₀,s)) < ε/2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hmem
    have hcont := (hc s hmem).dist ((hf s hmem).comp continuousAt_snd)
    exact hcont.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [hp hnear,hs,Metric.tendsto_nhds.mp hfixed (ε/2) (half_pos hε)]
    with a hclose hsₐ hlim
  have hmean : dist ((N a : ℝ)⁻¹ * ∑ j, F (p a,h a j))
      ((N a : ℝ)⁻¹ * ∑ j, F (p₀,h a j)) ≤ ε/2 := by
    rcases Nat.eq_zero_or_pos (N a) with hz | hz
    · simp [hz,(half_pos hε).le]
    · exact dist_mean_le hz _ _ (fun j ↦ (hclose _ (hsₐ j)).le)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hmean hlim).trans_eq (add_halves ε))

theorem hatSpectral_test_before_pole {α : Type*} {l : Filter α} {N : α → ℕ}
    {h : ∀ a, Fin (N a) → ℝ} {T U : α → ℝ} {μ : Measure ℝ} {H t u : ℝ}
    (hT : Tendsto T l (𝓝 t)) (hU : Tendsto U l (𝓝 u)) (ht : 0<t) (hH : t^2<H)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hnn : ∀ᶠ a in l, ∀ j, 0≤h a j) (hμ : ∀ᵐ s ∂μ, s∈Icc 0 H)
    (hw : HasWeakHatLimit l N h μ) (F : (ℝ × ℝ) × ℝ → ℝ)
    (hc : ∀ s : ℝ, 0<1+u*(t-s/t) → ContinuousAt F ((t,u),s)) :
    Tendsto (fun a ↦ (N a : ℝ)⁻¹ * ∑ j, F ((T a,U a),h a j)) l
      (𝓝 (∫ s, F ((t,u),s) ∂μ)) := by
  have hvt := (lt_div_iff₀ (sub_pos.mpr hH)).mp hu.2
  have hbound : H < t^2+t/u := by
    have hh : H-t^2 < t/u := (lt_div_iff₀ hu.1).mpr (by linarith only [hvt])
    linarith
  obtain ⟨B,hHB,hB⟩ := exists_between hbound
  have huB : u ∈ Ioo 0 (t/(B-t^2)) := by
    refine ⟨hu.1,(lt_div_iff₀ (sub_pos.mpr (hH.trans hHB))).mpr ?_⟩
    have h := (lt_div_iff₀ hu.1).mp (show B-t^2<t/u by linarith only [hB])
    linarith only [h]
  apply hatSpectral_moving_test (hT.prodMk_nhds hU) ((sq_nonneg t).trans (hH.trans hHB).le)
    _ (hμ.mono fun _ hs ↦ ⟨hs.1,hs.2.trans hHB.le⟩) hw F
  · intro s hs
    exact hc s (hatDen_pos ht (hH.trans hHB) huB hs.2)
  · filter_upwards [hnn,hmax.eventually_lt_const hHB] with a ha hm j
    exact ⟨ha j, (le_ciSup (finite_range (h a)).bddAbove j).trans hm.le⟩

/-- The finite Schur critical equation converges when both the level and trial
point move, provided that the limiting point lies before the first pole. -/
theorem hatSpectral_moving_equation {α : Type*} (l : Filter α) (N : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (T U : α → ℝ) (μ : Measure ℝ)
    {H t u : ℝ} (hT : Tendsto T l (𝓝 t)) (hU : Tendsto U l (𝓝 u))
    (ht : 0<t) (hH : t^2<H) (hu : u ∈ Ioo 0 (t/(H-t^2)))
    (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H)) (hnn : ∀ᶠ a in l, ∀ j, 0≤h a j)
    (hμ : ∀ᵐ s ∂μ, s∈Icc 0 H) (hw : HasWeakHatLimit l N h μ) :
    Tendsto (fun a ↦ finiteEdgeEquation (finiteSchurWeights (h a) (T a)) (U a)) l
      (𝓝 (hatLimitEquation μ t u)) := by
  let F (z : (ℝ × ℝ) × ℝ) := (z.1.2*(z.1.1-z.2/z.1.1)/(1+z.1.2*(z.1.1-z.2/z.1.1)))^2
  apply hatSpectral_test_before_pole hT hU ht hH hu hmax hnn hμ hw F
  intro s hd
  dsimp [F]
  fun_prop (disch := first | exact ht.ne' | exact hd.ne')

/-- The derivative of the finite Schur equation also converges at moving
parameters. This derivative controls the curvature of the inverse Stieltjes map. -/
theorem hatSpectral_moving_equation_deriv {α : Type*} (l : Filter α) (N : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (T U : α → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H t u : ℝ} (hT : Tendsto T l (𝓝 t)) (hU : Tendsto U l (𝓝 u))
    (ht : 0<t) (hH : t^2<H) (hu : u ∈ Ioo 0 (t/(H-t^2)))
    (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H)) (hnn : ∀ᶠ a in l, ∀ j, 0≤h a j)
    (hμ : ∀ᵐ s ∂μ, s∈Icc 0 H) (hw : HasWeakHatLimit l N h μ) :
    Tendsto (fun a ↦ deriv (finiteEdgeEquation (finiteSchurWeights (h a) (T a))) (U a)) l
      (𝓝 (deriv (hatLimitEquation μ t) u)) := by
  let D (z : (ℝ × ℝ) × ℝ) := 2*z.1.2*(z.1.1-z.2/z.1.1)^2/(1+z.1.2*(z.1.1-z.2/z.1.1))^3
  have hD := hatSpectral_test_before_pole hT hU ht hH hu hmax hnn hμ hw D
    (fun s hd ↦ by
      dsimp [D]
      fun_prop (disch := first | exact ht.ne' | exact hd.ne' | exact pow_ne_zero 3 hd.ne'))
  have hden : Tendsto (fun a ↦ 1+U a*(T a-(⨆ j, h a j)/T a)) l (𝓝 (1+u*(t-H/t))) :=
    tendsto_const_nhds.add (hU.mul (hT.sub (hmax.div hT ht.ne')))
  rw [(hatLimitEquation_deriv_integral μ hμ ht hH hu).2.deriv]
  apply hD.congr'
  filter_upwards [hden.eventually_const_lt (hatDen_pos ht hH hu le_rfl),hT.eventually_const_lt ht,
    hU.eventually_const_lt hu.1] with a hd htₐ huₐ
  symm
  apply (finiteEdgeEquation_hasDerivAt _ _).deriv
  intro j
  have hm := le_ciSup (finite_range (h a)).bddAbove j
  exact (hd.trans_le (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right hm htₐ.le) _) huₐ.le))).ne'

end Papers.arxiv_2612_50207
