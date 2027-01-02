/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgeBranch
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! # Weak convergence of the finite Schur edge equation and map -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

/-- Weak convergence of the empirical spectrum, expressed using bounded continuous tests. -/
def HasWeakHatLimit {α : Type*} (l : Filter α) (N : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, Tendsto (fun a ↦ (N a : ℝ)⁻¹ * ∑ j, f (h a j)) l (𝓝 (∫ s, f s ∂μ))

/-- The population version of the finite Schur edge equation. -/
noncomputable def hatLimitEquation (μ : Measure ℝ) (t u : ℝ) : ℝ :=
  ∫ s, (u * (t - s/t) / (1 + u*(t - s/t)))^2 ∂μ

/-- The population version of the finite inverse Stieltjes map. -/
noncomputable def hatLimitMap (μ : Measure ℝ) (γ t u : ℝ) : ℝ :=
  -γ / u + ∫ s, (t - s/t) / (1 + u*(t - s/t)) ∂μ

theorem hat_test_on_interval {α : Type*} {l : Filter α} {N : α → ℕ}
    {h : ∀ a, Fin (N a) → ℝ} {μ : Measure ℝ} (hw : HasWeakHatLimit l N h μ)
    {B : ℝ} (hB : 0 ≤ B) (hnh : ∀ᶠ a in l, ∀ j, h a j ∈ Icc 0 B)
    (hm : ∀ᵐ s ∂μ, s ∈ Icc 0 B) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 B)) :
    Tendsto (fun a ↦ (N a : ℝ)⁻¹ * ∑ j, f (h a j)) l (𝓝 (∫ s, f s ∂μ)) := by
  let g : C(Icc 0 B, ℝ) := ⟨fun s ↦ f s, continuousOn_iff_continuous_domRestrict.mp hc⟩
  let F := (BoundedContinuousFunction.mkOfCompact g).compContinuous
    (⟨projIcc 0 B hB, continuous_projIcc⟩ : C(ℝ, Icc 0 B))
  have he {s : ℝ} (hs : s ∈ Icc 0 B) : F s = f s := by
    change f (projIcc 0 B hB s) = f s
    rw [projIcc_of_mem hB hs]
  have heq : ∫ s, F s ∂μ = ∫ s, f s ∂μ := integral_congr_ae (hm.mono fun _ hs ↦ he hs)
  rw [← heq]
  apply (hw F).congr'
  filter_upwards [hnh] with a ha
  exact congrArg ((N a : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ he (ha j))

/-- At a fixed point strictly before the limiting pole, weak convergence and convergence
of the largest eigenvalue imply convergence of both finite Schur formulas. -/
theorem hatSpectral_fixed_tests {α : Type*} (l : Filter α) (N : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (Γ : α → ℝ) (μ : Measure ℝ)
    {γ H t v : ℝ} (hΓ : Tendsto Γ l (𝓝 γ)) (ht : 0 < t) (hH : t^2 < H)
    (hv : 0 < v) (hp : v < t/(H-t^2)) (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hnn : ∀ᶠ a in l, ∀ j, 0 ≤ h a j) (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H)
    (hw : HasWeakHatLimit l N h μ) :
    Tendsto (fun a ↦ finiteEdgeEquation (finiteSchurWeights (h a) t) v) l
      (𝓝 (hatLimitEquation μ t v)) ∧
    Tendsto (fun a ↦ finiteEdgeMap (Γ a) (finiteSchurWeights (h a) t) v) l
      (𝓝 (hatLimitMap μ γ t v)) := by
  have hvt := (lt_div_iff₀ (sub_pos.mpr hH)).mp hp
  have hbound : H < t^2 + t/v := by
    have hk : H-t^2 < t/v := (lt_div_iff₀ hv).mpr (by linarith only [hvt])
    linarith
  obtain ⟨B,hHB,hBP⟩ := exists_between hbound
  have hB : 0 ≤ B := (sq_nonneg t).trans (hH.trans hHB).le
  have hnh : ∀ᶠ a in l, ∀ j, h a j ∈ Icc 0 B := by
    filter_upwards [hnn,hmax.eventually_lt_const hHB] with a ha hb j
    exact ⟨ha j, (le_ciSup (finite_range (h a)).bddAbove j).trans hb.le⟩
  have hm : ∀ᵐ s ∂μ, s ∈ Icc 0 B := hμ.mono fun _ hs ↦ ⟨hs.1, hs.2.trans hHB.le⟩
  let r (s : ℝ) := t - s / t
  have hr : Continuous r := continuous_const.sub (continuous_id.div_const t)
  have hd : ∀ s ∈ Icc 0 B, 1 + v*r s ≠ 0 := by
    intro s hs
    have hlt : s-t^2 < t/v := by linarith only [hs.2, hBP]
    have hh := (lt_div_iff₀ hv).mp hlt
    have hpos : 0 < (t-v*(s-t^2))/t := div_pos (by linarith only [hh]) ht
    have he : 1+v*r s = (t-v*(s-t^2))/t := by dsimp [r]; field_simp [ht.ne']; ring
    exact he ▸ hpos.ne'
  have hdcont : Continuous (fun s ↦ 1 + v*r s) := continuous_const.add (continuous_const.mul hr)
  have hvcont : Continuous (fun s ↦ v * r s) := continuous_const.mul hr
  have heq := hat_test_on_interval hw hB hnh hm
    ((hvcont.continuousOn.div hdcont.continuousOn hd).pow 2)
  have hmap := hat_test_on_interval hw hB hnh hm (hr.continuousOn.div hdcont.continuousOn hd)
  exact ⟨heq, (hΓ.neg.div_const v).add hmap⟩

end Papers.arxiv_2612_50207
