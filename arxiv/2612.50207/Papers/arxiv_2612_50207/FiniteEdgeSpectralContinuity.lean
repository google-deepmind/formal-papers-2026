/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteConditionalEdge
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-! # Dependence of the finite Schur edge on the hat spectrum -/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Set Filter
open scoped Topology ContDiff

/-- The largest entry of a nonempty finite spectrum is continuous, including at ties. -/
theorem finiteSpectrumMax_continuous {n : ℕ} (hn : 0 < n) :
    Continuous (fun h : Fin n → ℝ ↦ ⨆ j, h j) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Finset.sup'_univ_eq_ciSup] using
    (Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
      (fun (j : Fin n) _ ↦ continuous_apply (A := fun _ : Fin n ↦ ℝ) j))

/-- At fixed interior spectral parameter, the selected critical point is real analytic
in the whole vector of hat eigenvalues. The entries of the vector need not be distinct. -/
theorem finiteSchurCriticalPoint_analyticAt_spectrum {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j)) :
    AnalyticAt ℝ (fun k : Fin n → ℝ ↦ finiteSchurCriticalPoint p k t) h := by
  let u := finiteSchurCriticalPoint p h t
  let F (z : (Fin n → ℝ) × ℝ) := finiteEdgeEquation (finiteSchurWeights z.1 t) z.2
  obtain ⟨hu, hroot⟩ := finiteSchurCriticalPoint_spec hn hp h ht htop
  have hd (j : Fin n) : 0 < 1 + u * finiteSchurWeights h t j :=
    finiteSchurCriticalPoint_denominator_pos hn hp h ht htop j
  have hf : ContDiffAt ℝ ω F (h, u) := by
    unfold F finiteEdgeEquation finiteSchurWeights
    fun_prop (disch := first | exact ht.ne' | exact (hd _).ne')
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let d := deriv (finiteEdgeEquation (finiteSchurWeights h t)) u
  have hdpos : 0 < d := finiteEdgeEquation_deriv_pos _ hu.1 hd
    (finiteSchurWeights_exists_neg hn h ht htop)
  have hslice : HasFDerivAt (fun a ↦ F (h, a))
      (fderiv ℝ F (h, u) ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ) u :=
    (hf.differentiableAt hω).hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) h u)
  have hdF : HasDerivAt (fun a ↦ F (h, a)) d u :=
    (differentiableAt_of_deriv_ne_zero hdpos.ne').hasDerivAt
  have hinv : (fderiv ℝ F (h, u) ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ).IsInvertible :=
    ⟨_, (hslice.unique (hdF.hasFDerivAt_equiv hdpos.ne')).symm⟩
  let ψ := hf.implicitFunction hω hinv
  have hψ : AnalyticAt ℝ ψ h := (hf.contDiffAt_implicitFunction hω hinv).analyticAt
  have hψu : ψ h = u := hf.implicitFunction_apply_self hω hinv
  have hm := (finiteSpectrumMax_continuous hn).continuousAt (x := h)
  have hd₀ : 0 < (⨆ j, h j) - t^2 := sub_pos.mpr ((Real.lt_sqrt ht.le).mp htop)
  have hb : ContinuousAt (fun k : Fin n → ℝ ↦ t / ((⨆ j, k j) - t^2)) h :=
    continuousAt_const.div (hm.sub continuousAt_const) hd₀.ne'
  have hdom : ∀ᶠ k in 𝓝 h, t < Real.sqrt (⨆ j, k j) :=
    (Real.continuous_sqrt.continuousAt.comp hm).eventually (lt_mem_nhds htop)
  have hpos : ∀ᶠ k in 𝓝 h, 0 < ψ k :=
    hψ.continuousAt.tendsto.eventually_const_lt (hψu ▸ hu.1)
  have hbefore : ∀ᶠ k in 𝓝 h, ψ k < t / ((⨆ j, k j) - t^2) :=
    hψ.continuousAt.eventually_lt hb (hψu ▸ hu.2)
  apply hψ.congr
  filter_upwards [hdom, hpos, hbefore, hf.eventually_apply_implicitFunction hω hinv]
    with k hk hk₀ hkb heq
  exact (finiteSchurEdge_unique_before_pole hn hp k ht hk).1.unique
    ⟨⟨hk₀, hkb⟩, heq.trans hroot⟩ (finiteSchurCriticalPoint_spec hn hp k ht hk)

/-- At fixed interior spectral parameter the finite conditional edge is continuous
as all the hat eigenvalues vary. -/
theorem finiteShiftedEdge_continuousAt_spectrum {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (x : ℝ) (h : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j)) :
    ContinuousAt (fun k : Fin n → ℝ ↦ finiteShiftedEdge p x k t) h := by
  have hu := (finiteSchurCriticalPoint_analyticAt_spectrum hn hp h ht htop).continuousAt
  have hs := (finiteSchurCriticalPoint_spec hn hp h ht htop).1.1
  have hd := finiteSchurCriticalPoint_denominator_pos hn hp h ht htop
  have hterm (j : Fin n) : ContinuousAt (fun k : Fin n → ℝ ↦
      finiteSchurWeights k t j / (1 + finiteSchurCriticalPoint p k t * finiteSchurWeights k t j)) h := by
    have hj : ContinuousAt (fun k : Fin n → ℝ ↦ k j) h := (continuous_apply j).continuousAt
    have hr : ContinuousAt (fun k : Fin n → ℝ ↦ finiteSchurWeights k t j) h :=
      continuousAt_const.sub (hj.div_const t)
    exact hr.div (continuousAt_const.add (hu.mul hr)) (hd j).ne'
  exact continuousAt_const.add ((continuousAt_const.div hu hs.ne').add
    (continuousAt_const.mul (tendsto_finsetSum Finset.univ (fun j _ ↦ (hterm j).tendsto))))

end Papers.arxiv_2612_50207
