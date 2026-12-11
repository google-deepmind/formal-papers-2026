module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/- This submission modified the file for the Formal Papers namespace and module system. -/


/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho

Common-filtration adaptation of MathFin/Foundations/ItoIntegralProcess.lean at
99b836298731c432a6242fdb6cb51c1c97f37902. The genuine truncated SimpleProcess
integrals and their probability proofs are retained; all filtration-dependent
objects refer to the specified common filtration, not scalar natural history.
-/
public import Papers.arxiv_2610_14975.LinearStochastic.CommonItoL2
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic
namespace CommonItoProcess

open MeasureTheory ProbabilityTheory
open scoped _root_.NNReal _root_.ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  [hFwd : CommonItoIsometry.ForwardIndependent B 𝓕 μ]

/-- **Process-level elementary Itô integral** of a simple `V` against Brownian
motion `B`, at finite time `t`. Degenne's `SimpleProcess.integral` against
multiplication, evaluated at the deterministic stopping time `t`.

Since the 2026-07-27 pin his integral is indexed by `ι` itself rather than
`WithTop ι`, so the time argument is `t : ℝ≥0` with no coercion; the semantics
are unchanged (the definition still truncates each increment at `t`). -/
@[expose] noncomputable def itoSimpleProcess (_hBmeas : ∀ t, Measurable (B t))
    (V : SimpleProcess ℝ (𝓕))
    (t : ℝ≥0) : Ω → ℝ :=
  SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V B t

/-- The deterministic stopped process at a constant time `u` collapses to
`B (· ∧ u)`: `stoppedProcess B (fun _ ↦ u) s = B (min s u)`. With the time index
no longer wrapped in `WithTop`, this is Mathlib's definition of
`stoppedProcess` unfolded — the `untopA` bookkeeping the old pin needed is
gone. -/
lemma stoppedProcess_const_coe (u s : ℝ≥0) (ω : Ω) :
    stoppedProcess B (fun _ : Ω ↦ u) s ω = B (min s u) ω := rfl

/-- **Explicit truncated increment-sum**:
`(V ● B)_t ω = ∑_p V(p)(ω)·(B_{p.2∧t}(ω) − B_{p.1∧t}(ω))`. -/
lemma itoSimpleProcess_apply (hBmeas : ∀ t, Measurable (B t))
    (V : SimpleProcess ℝ (𝓕))
    (t : ℝ≥0) (ω : Ω) :
    itoSimpleProcess hBmeas V t ω
      = V.value.sum fun p v ↦ v ω * (B (min p.2 t) ω - B (min p.1 t) ω) := by
  simp only [itoSimpleProcess, SimpleProcess.integral, ContinuousLinearMap.mul_apply']
  refine Finsupp.sum_congr fun p _ ↦ ?_
  rw [stoppedProcess_const_coe, stoppedProcess_const_coe]

/-- The elementary process Itô integral is **additive** in the simple process. -/
lemma itoSimpleProcess_add (hBmeas : ∀ t, Measurable (B t))
    (V W : SimpleProcess ℝ (𝓕))
    (t : ℝ≥0) :
    itoSimpleProcess hBmeas (V + W) t = itoSimpleProcess hBmeas V t
      + itoSimpleProcess hBmeas W t := by
  funext ω
  simp only [itoSimpleProcess, SimpleProcess.integral_add_left, Pi.add_apply]

/-- The elementary process Itô integral is **homogeneous** in the simple process. -/
lemma itoSimpleProcess_smul (hBmeas : ∀ t, Measurable (B t)) (c : ℝ)
    (V : SimpleProcess ℝ (𝓕)) (t : ℝ≥0) :
    itoSimpleProcess hBmeas (c • V) t = c • itoSimpleProcess hBmeas V t := by
  funext ω
  simp only [itoSimpleProcess, SimpleProcess.integral_smul_left, Pi.smul_apply]

/-- The elementary process Itô integral on `-V` flips sign. -/
lemma itoSimpleProcess_neg (hBmeas : ∀ t, Measurable (B t))
    (V : SimpleProcess ℝ (𝓕)) (t : ℝ≥0) :
    itoSimpleProcess hBmeas (-V) t = -itoSimpleProcess hBmeas V t := by
  funext ω
  simp only [itoSimpleProcess, SimpleProcess.integral_neg_left, Pi.neg_apply]

/-- **At `t = 0`**, the process is `0`: every increment `B_{p.i∧0} = B_0`
collapses, so each term `V(p)·(B_0 − B_0) = 0`. -/
@[simp] lemma itoSimpleProcess_zero_time (hBmeas : ∀ t, Measurable (B t))
    (V : SimpleProcess ℝ (𝓕)) :
    itoSimpleProcess hBmeas V 0 = 0 := by
  funext ω
  rw [itoSimpleProcess_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have e1 : min p.1 (0 : ℝ≥0) = 0 := min_eq_right zero_le
  have e2 : min p.2 (0 : ℝ≥0) = 0 := min_eq_right zero_le
  rw [e1, e2, sub_self, mul_zero]

/-- **Terminal agreement with the CLM base object.** At any `t` past all
interval right endpoints, the process equals the terminal Itô integral
`CommonItoL2.itoSimple V` (which the continuous Itô CLM extends). -/
lemma itoSimpleProcess_eq_itoSimple (hBmeas : ∀ t, Measurable (B t))
    (V : SimpleProcess ℝ (𝓕))
    {t : ℝ≥0} (ht : ∀ p ∈ V.value.support, p.2 ≤ t) :
    itoSimpleProcess hBmeas V t = CommonItoL2.itoSimple hBmeas V := by
  funext ω
  rw [itoSimpleProcess_apply, CommonItoL2.itoSimple_apply]
  refine Finsupp.sum_congr fun p hp ↦ ?_
  have h2 : min p.2 t = p.2 := min_eq_left (ht p hp)
  have h1 : min p.1 t = p.1 := min_eq_left ((V.le_of_mem_support_value p hp).trans (ht p hp))
  rw [h1, h2]

variable (hB : IsPreBrownianReal B μ)

include hB

omit hFwd in
/-- A simple process's value `V(p)` is in `L²(μ)`: it is `𝓕_{p.1}`-measurable and
bounded by `V.valueBound`, hence `L²` on the probability space. -/
theorem memLp_value
    [CommonItoIsometry.ForwardIndependent B 𝓕 μ] (_hBmeas : ∀ t, Measurable (B t))
    (V : SimpleProcess ℝ (𝓕))
    (p : ℝ≥0 × ℝ≥0) : MemLp (V.value p) 2 μ := by
  let D := fun ω => B (p.1 + 1) ω - B p.1 ω
  have ht : p.1 ≤ p.1 + 1 := by simp
  have hV := (V.measurable_value p).mono (𝓕.le p.1) le_rfl
  have hD : Measurable D := (_hBmeas _).sub (_hBmeas _)
  have hi := CommonItoIsometry.adapted_indepFun_increment hB _hBmeas ht (V.measurable_value p)
  have hi2 : IndepFun (fun ω => V.value p ω ^ 2) (fun ω => D ω ^ 2) μ :=
    hi.comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2) (by fun_prop) (by fun_prop)
  have hD2 : Integrable (fun ω => D ω ^ 2) μ :=
    hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two.integrable_sq
  have hw : Integrable (fun ω => V.value p ω ^ 2 * D ω ^ 2) μ :=
    hD2.bdd_mul (hV.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.mp (V.value_le_valueBound p ω)).1
          (abs_le.mp (V.value_le_valueBound p ω)).2)
  have hnonzero : ¬(fun ω => D ω ^ 2) =ᵐ[μ] 0 := by
    intro hz
    have hnorm := CommonItoIsometry.integral_increment_sq hB ht
    change ∫ ω, D ω ^ 2 ∂μ = _ at hnorm
    rw [integral_congr_ae hz] at hnorm
    simp at hnorm
  apply (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).mpr
  exact hi2.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero (by simp [eNorm_mul])
    hw (hV.pow_const 2).aestronglyMeasurable (hD.pow_const 2).aestronglyMeasurable hnonzero

/-- Each truncated summand `V(p)·(B_{p.2∧t} − B_{p.1∧t})` is in `L²`: for `p.1 ≤ t`
an adapted coefficient times the increment over `[p.1, p.2∧t]`; past `t` the zero
function. The per-term content of `memLp_itoSimpleProcess`. -/
theorem memLp_truncated_term (hBmeas : ∀ t, Measurable (B t))
    (V : SimpleProcess ℝ (𝓕))
    (t : ℝ≥0) {p : ℝ≥0 × ℝ≥0} (hp : p ∈ V.value.support) :
    MemLp (fun ω ↦ V.value p ω * (B (min p.2 t) ω - B (min p.1 t) ω)) 2 μ := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  by_cases ht : p.1 ≤ t
  · -- active interval: adapted coefficient × increment over `[p.1, p.2 ∧ t]`
    rw [min_eq_left ht]
    exact CommonItoIsometry.memLp_adapted_mul_increment hB hBmeas
      (le_min (V.le_of_mem_support_value p hp) ht)
      (CommonItoL2.adaptedAt_of_measurable_common hBmeas (V.measurable_value p))
      (memLp_value hB hBmeas V p)
  · -- interval entirely past `t`: both endpoints truncate to `t`, term is `0`
    push Not at ht
    have h1 : min p.1 t = t := min_eq_right ht.le
    have h2 : min p.2 t = t := min_eq_right (ht.le.trans (V.le_of_mem_support_value p hp))
    simp only [h1, h2, sub_self, mul_zero]
    exact memLp_const 0

/-- **`L²` membership at every time `t`** — the genuine analytic content. After
truncation each summand is `0` (interval past `t`) or an adapted coefficient times
a Brownian increment (`p.1 ≤ t`), so the finite sum is `L²(μ)`
(`memLp_truncated_term`). -/
theorem memLp_itoSimpleProcess (hBmeas : ∀ t, Measurable (B t))
    (V : SimpleProcess ℝ (𝓕))
    (t : ℝ≥0) :
    MemLp (itoSimpleProcess hBmeas V t) 2 μ := by
  rw [show itoSimpleProcess hBmeas V t
        = fun ω ↦ ∑ p ∈ V.value.support, V.value p ω * (B (min p.2 t) ω - B (min p.1 t) ω)
      from funext fun ω ↦ by rw [itoSimpleProcess_apply]; rfl]
  exact memLp_finsetSum _ fun p hp ↦ memLp_truncated_term hB hBmeas V t hp

/-- The process Itô integral at time `t` as an element of `Lp ℝ 2 μ`. -/
@[expose] noncomputable def itoSimpleProcessLp (hBmeas : ∀ t, Measurable (B t))
    (V : SimpleProcess ℝ (𝓕))
    (t : ℝ≥0) : Lp ℝ 2 μ :=
  (memLp_itoSimpleProcess hB hBmeas V t).toLp _

end CommonItoProcess
end LinearStochastic

end
end
end Papers.arxiv_2610_14975
