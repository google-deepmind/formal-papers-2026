/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteConditionalEdge
import Mathlib.Tactic

/-! # Stability of the finite critical point and shifted edge at a fixed trial level -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology

/-- Every denominator is positive between zero and the first pole. -/
theorem schurTrial_den_pos {n : ℕ} (h : Fin n → ℝ) {t v : ℝ}
    (ht : 0 < t) (hH : t^2 < ⨆ j, h j) (hv : v ∈ Ioo 0 (t / ((⨆ j, h j) - t^2)))
    (j : Fin n) : 0 < 1 + v * finiteSchurWeights h t j := by
  have h₁ := (lt_div_iff₀ (sub_pos.mpr hH)).mp hv.2
  have h₂ := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (le_ciSup (finite_range h).bddAbove j) (t^2)) hv.1.le
  calc
    0 < (t - v * (h j - t^2)) / t := div_pos (sub_pos.mpr (h₂.trans_lt h₁)) ht
    _ = 1 + v * finiteSchurWeights h t j := by
      unfold finiteSchurWeights
      field_simp [ht.ne']
      ring

theorem schurTrial_strictMono {n : ℕ} (hn : 0 < n) (h : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) (hH : t^2 < ⨆ j, h j) :
    StrictMonoOn (finiteEdgeEquation (finiteSchurWeights h t))
      (Ioo 0 (t / ((⨆ j, h j) - t^2))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · intro v hv
    exact (finiteEdgeEquation_hasDerivAt _ (fun j ↦
      (schurTrial_den_pos h ht hH hv j).ne')).continuousAt.continuousWithinAt
  · intro v hv
    have hmem := interior_subset hv
    exact finiteEdgeEquation_deriv_pos _ hmem.1 (schurTrial_den_pos h ht hH hmem)
      (finiteSchurWeights_exists_neg hn h ht ((Real.lt_sqrt ht.le).mpr hH))

/-- A trial point maximizes the edge map for its own equation value. Switching to
another aspect ratio therefore incurs at most a product of two scalar differences. -/
theorem finiteEdgeMap_trial_upper {n : ℕ} (r : Fin n → ℝ) (γ : ℝ) {u w : ℝ}
    (hw : 0 < w) (hdu : ∀ j, 0 < 1 + u * r j) (hdw : ∀ j, 0 < 1 + w * r j) :
    finiteEdgeMap γ r w - finiteEdgeMap γ r u ≤
      (finiteEdgeEquation r u - γ) * (w⁻¹ - u⁻¹) := by
  let δ := finiteEdgeEquation r u
  have hgap : 0 ≤ finiteEdgeMap δ r u - finiteEdgeMap δ r w := by
    rw [finiteEdgeMap_sub_eq_at_solution r hw.ne' (fun j ↦ (hdu j).ne')
      (fun j ↦ (hdw j).ne') rfl]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hw.le (sq_nonneg _)) (hdw j).le)
  change _ ≤ (δ - γ) * _
  calc
    _ = (finiteEdgeMap δ r w - finiteEdgeMap δ r u) + (δ - γ) * (w⁻¹ - u⁻¹) := by
      unfold finiteEdgeMap
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := by linarith only [hgap]

/-- With strict limiting crossings, convergence of fixed trial tests implies convergence
of the selected critical point and of the shifted edge evaluated there. The finite spectra
and their dimensions can both vary along the filter. -/
theorem finiteSchurCriticalPoint_shiftedEdge_tendsto {α : Type*} (l : Filter α)
    (N p : α → ℕ) (h : ∀ a, Fin (N a) → ℝ) (x : α → ℝ) {γ H t u x₀ Z : ℝ}
    (ht : 0 < t) (hH : t^2 < H) (hu : u ∈ Ioo 0 (t / (H - t^2)))
    (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hdim : ∀ᶠ a in l, 0 < N a ∧ 0 < p a)
    (hγ : Tendsto (fun a ↦ (p a : ℝ) / N a) l (𝓝 γ)) (hx : Tendsto x l (𝓝 x₀))
    (hlo : ∀ v ∈ Ioo 0 u, ∀ᶠ a in l,
      finiteEdgeEquation (finiteSchurWeights (h a) t) v < (p a : ℝ) / N a)
    (hhi : ∀ v ∈ Ioo u (t / (H - t^2)), ∀ᶠ a in l,
      (p a : ℝ) / N a < finiteEdgeEquation (finiteSchurWeights (h a) t) v)
    (hz : Tendsto (fun a ↦ finiteEdgeMap ((p a : ℝ) / N a) (finiteSchurWeights (h a) t) u)
      l (𝓝 Z)) (hF : Tendsto (fun a ↦ finiteEdgeEquation (finiteSchurWeights (h a) t) u)
      l (𝓝 γ)) :
    Tendsto (fun a ↦ finiteSchurCriticalPoint (p a) (h a) t) l (𝓝 u) ∧
      Tendsto (fun a ↦ finiteShiftedEdge (p a) (x a) (h a) t) l (𝓝 (t*x₀ + Z)) := by
  let w (a : α) := finiteSchurCriticalPoint (p a) (h a) t
  let z (a : α) := finiteEdgeMap ((p a : ℝ) / N a) (finiteSchurWeights (h a) t)
  have hpole : Tendsto (fun a ↦ t / ((⨆ j, h a j) - t^2)) l (𝓝 (t / (H - t^2))) :=
    tendsto_const_nhds.div (hmax.sub_const _) (sub_pos.mpr hH).ne'
  have htop := hmax.eventually_const_lt hH
  have hcritical : Tendsto w l (𝓝 u) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨v, hbv, hvu⟩ := exists_between (max_lt hu.1 hb)
      have hv₀ := (le_max_left _ _).trans_lt hbv
      have hvp := hvu.trans hu.2
      filter_upwards [hdim, htop, hpole.eventually_const_lt hvp, hlo v ⟨hv₀, hvu⟩]
        with a ha hma hva hFa
      have hs := finiteSchurCriticalPoint_spec ha.1 ha.2 (h a) ht ((Real.lt_sqrt ht.le).mpr hma)
      have hmono := schurTrial_strictMono ha.1 (h a) ht hma
      exact ((le_max_right _ _).trans_lt hbv).trans
        ((hmono.lt_iff_lt ⟨hv₀, hva⟩ hs.1).mp (hFa.trans_eq hs.2.symm))
    · intro b hb
      obtain ⟨v, huv, hvb⟩ := exists_between (lt_min hb hu.2)
      have hvp := hvb.trans_le (min_le_right _ _)
      have hv₀ := hu.1.trans huv
      filter_upwards [hdim, htop, hpole.eventually_const_lt hvp, hhi v ⟨huv, hvp⟩]
        with a ha hma hva hFa
      have hs := finiteSchurCriticalPoint_spec ha.1 ha.2 (h a) ht ((Real.lt_sqrt ht.le).mpr hma)
      have hmono := schurTrial_strictMono ha.1 (h a) ht hma
      exact ((hmono.lt_iff_lt hs.1 ⟨hv₀, hva⟩).mp (hs.2.trans_lt hFa)).trans
        (hvb.trans_le (min_le_left _ _))
  refine ⟨hcritical, ?_⟩
  have hupper := (hF.sub hγ).mul ((hcritical.inv₀ hu.1.ne').sub_const u⁻¹)
  have hzero : Tendsto (fun a ↦ z a (w a) - z a u) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hupper)
    · filter_upwards [hdim, htop, hpole.eventually_const_lt hu.2] with a ha hma hut
      apply sub_nonneg.mpr
      exact finiteEdgeMap_le_at_criticalPoint ha.1 ha.2 (h a) ht ((Real.lt_sqrt ht.le).mpr hma)
        ⟨hu.1, hut⟩
    · filter_upwards [hdim, htop, hpole.eventually_const_lt hu.2] with a ha hma hut
      have hta := (Real.lt_sqrt ht.le).mpr hma
      exact finiteEdgeMap_trial_upper _ _ (finiteSchurCriticalPoint_spec ha.1 ha.2 (h a) ht hta).1.1
        (schurTrial_den_pos (h a) ht hma ⟨hu.1, hut⟩)
        (finiteSchurCriticalPoint_denominator_pos ha.1 ha.2 (h a) ht hta)
  have hz' : Tendsto (fun a ↦ z a (w a)) l (𝓝 Z) := by
    change Tendsto (fun a ↦ z a u) l (𝓝 Z) at hz
    simpa only [sub_add_cancel, zero_add] using hzero.add hz
  exact (hx.const_mul t).add hz'

end Papers.arxiv_2612_50207
