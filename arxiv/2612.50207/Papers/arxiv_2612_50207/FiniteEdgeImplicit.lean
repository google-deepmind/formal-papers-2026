/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgeBranch
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic

/-! # Analytic dependence of the finite Schur critical point on the spectral parameter -/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Set Filter
open scoped Topology ContDiff

/-- The solution before the first pole is real analytic in the spectral parameter.
The maximum of the finite list of hat eigenvalues can have any multiplicity. -/
theorem finiteSchurCriticalPoint_analyticAt {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j)) :
    AnalyticAt ℝ (finiteSchurCriticalPoint p h) t := by
  let u := finiteSchurCriticalPoint p h t
  let m := ⨆ j, h j
  let F (z : ℝ × ℝ) := finiteEdgeEquation (finiteSchurWeights h z.1) z.2
  obtain ⟨hu, hroot⟩ := finiteSchurCriticalPoint_spec hn hp h ht htop
  have hd (j : Fin n) : 0 < 1 + u * finiteSchurWeights h t j :=
    finiteSchurCriticalPoint_denominator_pos hn hp h ht htop j
  have hm : t^2 < m := (Real.lt_sqrt ht.le).mp htop
  have hneg := finiteSchurWeights_exists_neg hn h ht htop
  have hf : ContDiffAt ℝ ω F (t, u) := by
    unfold F finiteEdgeEquation finiteSchurWeights
    fun_prop (disch := first | exact ht.ne' | exact (hd _).ne')
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let d := deriv (finiteEdgeEquation (finiteSchurWeights h t)) u
  have hdpos : 0 < d := finiteEdgeEquation_deriv_pos _ hu.1 hd hneg
  have hslice : HasFDerivAt (fun a ↦ F (t, a))
      (fderiv ℝ F (t, u) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) u :=
    (hf.differentiableAt hω).hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) t u)
  have hdF : HasDerivAt (fun a ↦ F (t, a)) d u :=
    (differentiableAt_of_deriv_ne_zero hdpos.ne').hasDerivAt
  have hinv : (fderiv ℝ F (t, u) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨_, (hslice.unique (hdF.hasFDerivAt_equiv hdpos.ne')).symm⟩
  let ψ := hf.implicitFunction hω hinv
  have hψ : AnalyticAt ℝ ψ t := (hf.contDiffAt_implicitFunction hω hinv).analyticAt
  have hψu : ψ t = u := hf.implicitFunction_apply_self hω hinv
  have hb : ContinuousAt (fun x : ℝ ↦ x / (m - x^2)) t := by
    fun_prop (disch := exact (sub_pos.mpr hm).ne')
  have hpos : ∀ᶠ x in 𝓝 t, 0 < ψ x :=
    hψ.continuousAt.tendsto.eventually_const_lt (hψu ▸ hu.1)
  have hbefore : ∀ᶠ x in 𝓝 t, ψ x < x / (m - x^2) :=
    hψ.continuousAt.eventually_lt hb (hψu ▸ hu.2)
  have hdom : Ioo (0 : ℝ) (Real.sqrt m) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht, htop⟩
  apply hψ.congr
  filter_upwards [hdom, hpos, hbefore, hf.eventually_apply_implicitFunction hω hinv]
    with x hx hx₀ hxb heq
  exact (finiteSchurEdge_unique_before_pole hn hp h hx.1 hx.2).1.unique
    ⟨⟨hx₀, hxb⟩, heq.trans hroot⟩ (finiteSchurCriticalPoint_spec hn hp h hx.1 hx.2)

/-- In particular the selected critical point is differentiable at every interior parameter. -/
theorem finiteSchurCriticalPoint_differentiableAt {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j)) :
    DifferentiableAt ℝ (finiteSchurCriticalPoint p h) t :=
  (finiteSchurCriticalPoint_analyticAt hn hp h ht htop).differentiableAt

end Papers.arxiv_2612_50207
