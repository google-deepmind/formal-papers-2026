module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.TreeFlowMark
import Mathlib.Tactic.Ring

/-!
# The law of a surviving planted message
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

/-- Undo the likelihood weighting on a marked field law. -/
@[expose] def freeValue (X : MarkedLaw) (f : Mark → ℝ) :=
  ∑' i, X.law.mass i * exp (X.law.value i) * f (X.law.value i, X.size i)

/-- The planted experiment and the analytic measure agree on all free
statistics after removing the tilt. Frozen vertices have zero free size. -/
structure Represents {A : Type} (P : Params) (p : A → ℝ) (v : A → Message)
    (X : MarkedLaw) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  prob : HasSum p 1
  measured : Measured P X
  window : ∀ i z, v i = some z → |z.1| ≤ P.T
  free : ∀ f, Probe f → ∑' i, p i * eval f (v i) = freeValue X f / P.S

variable {A : Type} {p : A → ℝ} {v : A → Message} {P : Params} {X : MarkedLaw}
  {f : Mark → ℝ}

theorem base_u {L : Law} (h : Regular L) : L.base = L.u := by
  obtain ⟨e, hm, hv⟩ := h.symm
  have he : (∑' i, L.mass i * exp (-L.value i)) = L.base := by
    rw [Law.base, ← e.tsum_eq (fun i ↦ L.mass i * exp (L.value i))]
    simp only [hm, hv]
  rw [Law.u]
  simp only [cosh_eq, ← mul_div_assoc, mul_add, tsum_div_const, h.plus.tsum_add h.minus, he]
  unfold Law.base
  ring

theorem freeValue_one (h : Measured P X) : freeValue X (fun _ ↦ 1) = X.law.u := by
  simpa only [freeValue, mul_one, Law.base] using base_u h.valid.reg

theorem probe_eval (hf : Probe f) : Probe (eval f) := by
  obtain ⟨C, hc⟩ := hf.bound
  refine ⟨eval_nonneg hf.nonneg, C, ?_⟩
  rintro (_ | z)
  · exact (hf.nonneg 0).trans (hc 0)
  · exact hc z

theorem Represents.statistic (h : Represents P p v X) (hf : Probe f) :
    HasSum (fun i ↦ p i * eval f (v i)) (freeValue X f / P.S) :=
  ((probe_eval hf).weighted_sum h.nonneg h.prob.summable v).hasSum_iff.mpr (h.free f hf)

theorem Represents.frozen (h : Represents P p v X) :
    HasSum (fun i ↦ if v i = none then p i else 0) (1 - X.law.u / P.S) := by
  have hs := h.statistic Probe.one
  rw [freeValue_one h.measured] at hs
  refine (h.prob.sub hs).congr_fun ?_
  intro i
  cases v i <;> simp [eval]

/-- Reflect the planted field while retaining the free size. -/
@[expose] def flip (z : Mark) : Mark := (-z.1, z.2)

theorem freeValue_flip (h : Measured P X) (f : Mark → ℝ) :
    freeValue X (fun z ↦ f (flip z)) =
      ∑' i, X.law.mass i * exp (-X.law.value i) * f (X.law.value i, X.size i) := by
  obtain ⟨e, hm, hv, hs⟩ := h.mirror
  rw [freeValue, ← e.tsum_eq]
  simp only [hm, hv, hs, flip, neg_neg]

theorem boundary_represents (P : Params) :
    Represents P (fun _ : Unit ↦ 1) (fun _ ↦ none) boundary := by
  refine ⟨fun _ ↦ zero_le_one, by simp, boundary_measured _, by simp, ?_⟩
  intro f _
  simp [eval, freeValue, boundary, SoftField.frozen]

end

end

end Papers.arxiv_2611_05981.TreeFlow
