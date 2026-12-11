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

public import Papers.arxiv_2610_02983.Spatial.CoordinateReflectionH1

/-! Continuity of genuine reflection in the complete weak H1 graph topology. -/
public noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem coordinateReflectionLp_continuous (r : Fin d) (c : ℝ) :
    Continuous (coordinateReflectionLp r c) :=
  (AddMonoidHomClass.isometry_of_norm (coordinateReflectionLp r c)
    (coordinateReflectionLp_norm r c)).continuous

theorem WeakSobolevJet.reflectCoordinate_tendsto (r : Fin d) (c : ℝ)
    {u : ℕ → WeakSobolevJet d 1 volume univ} {v : WeakSobolevJet d 1 volume univ}
    (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => reflectCoordinate r c (u n)) atTop (𝓝 (reflectCoordinate r c v)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro k
  fin_cases k
  · change Tendsto (fun n => (OperatorMultiplier.const scalarZeroFiber).continuousLinearMap
      (coordinateReflectionLp r c (value (u n)))) atTop
      (𝓝 ((OperatorMultiplier.const scalarZeroFiber).continuousLinearMap (coordinateReflectionLp r c
          (value v))))
    exact ((OperatorMultiplier.const scalarZeroFiber).continuousLinearMap.continuous.tendsto _).comp
      (((coordinateReflectionLp_continuous r c).tendsto _).comp
          (valueCLM.continuous.tendsto v |>.comp hu))
  · change Tendsto (fun n => firstGradientAssembly (fun i => coordinateReflectionSign r i •
      coordinateReflectionLp r c (derivativeComponent (Sym.cons i Sym.nil) (field 1 (u n))))) atTop
      (𝓝 (firstGradientAssembly (fun i => coordinateReflectionSign r i •
        coordinateReflectionLp r c (derivativeComponent (Sym.cons i Sym.nil) (field 1 v)))))
    apply (firstGradientAssembly.continuous.tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro i
    exact (((coordinateReflectionLp_continuous r c).tendsto _).comp
      (((derivativeComponentCLM (Sym.cons i Sym.nil)).continuous.tendsto _).comp
        ((fieldCLM 1).continuous.tendsto v |>.comp hu))).const_smul _

end Papers.arxiv_2610_02983
