module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Control.BochnerProductL2
public import Papers.arxiv_2610_02983.Control.TimeCutoffPairing

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {α β V H : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure α} {ν : Measure β}

theorem bochnerL2ProductIsometry_cutoff [IsFiniteMeasure μ] [SFinite ν]
    (s : Set α) (hs : MeasurableSet s) (u : Lp (Lp ℝ 2 ν) 2 μ) :
    bochnerL2ProductIsometry ((BoundedMultiplier.cutoff s hs).map u)=
      (BoundedMultiplier.cutoff (Prod.fst ⁻¹' s) (hs.preimage measurable_fst)).map
        (bochnerL2ProductIsometry u) := by
  classical
  let W := BoundedMultiplier.cutoff (ν := μ) s hs
  let Q := BoundedMultiplier.cutoff (ν := μ.prod ν) (Prod.fst ⁻¹' s) (hs.preimage measurable_fst)
  let J := bochnerL2ProductIsometry (μ := μ) (ν := ν)
  change J (W.map u)=Q.map (J u)
  refine (simpleL2_bochnerLinear_dense (μ := μ) (ν := ν)).induction_on
    (p := fun v => J (W.map v)=Q.map (J v)) u
    (isClosed_eq (J.continuous.comp W.continuousLinearMap.continuous)
      (Q.continuousLinearMap.continuous.comp J.continuous)) ?_
  intro f
  let z := simpleL2BochnerLinear (μ := μ) f
  let f' := SimpleFunc.piecewise s hs f (SimpleFunc.const α 0)
  have hz : W.map z=simpleL2BochnerLinear (μ := μ) f' := by
    apply Lp.ext
    filter_upwards [W.map_ae z,(f.memLp_of_isFiniteMeasure 2 μ).coeFn_toLp,
      (f'.memLp_of_isFiniteMeasure 2 μ).coeFn_toLp] with t hw hf hf'
    change z t=f t at hf
    change simpleL2BochnerLinear f' t=f' t at hf'
    rw [hw,hf,hf']
    by_cases ht : t∈s <;> simp [W,f',BoundedMultiplier.cutoff,SimpleFunc.piecewise_apply,ht]
  change J (W.map z)=Q.map (J z)
  rw [hz]
  apply Lp.ext
  filter_upwards [bochnerL2ProductIsometry_simple_ae (μ := μ) f',
    bochnerL2ProductIsometry_simple_ae (μ := μ) f,Q.map_ae (J z),
    quasiMeasurePreserving_snd.ae (Lp.coeFn_zero ℝ 2 ν)] with x h1 h2 h3 hzero
  change J (simpleL2BochnerLinear f') x=_ at h1
  change J z x=_ at h2
  rw [h1,h3,h2]
  by_cases hx : x.1∈s
  · simp [Q,f',BoundedMultiplier.cutoff,SimpleFunc.piecewise_apply,hx]
  · simpa [Q,f',BoundedMultiplier.cutoff,SimpleFunc.piecewise_apply,hx] using hzero


end Papers.arxiv_2610_02983
