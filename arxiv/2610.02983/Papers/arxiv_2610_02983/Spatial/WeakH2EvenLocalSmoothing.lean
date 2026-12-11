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

public import Papers.arxiv_2610_02983.Spatial.EvenLocalMollification
public import Papers.arxiv_2610_02983.Spatial.MollifiedHessianEnergy

/-! Coordinate-even actual smooth approximations to every original weak H² jet on compact
interior subsets, simultaneously in value and every first/second derivative
component. No smooth representative of the input is assumed. -/
public noncomputable section

open MeasureTheory Filter Set
open scoped Topology Convolution ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S K : Set (SpatialCoordinates d)}

theorem WeakSobolevJet.local_even_mollification_strong_h2
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (u : WeakSobolevJet d 2 (volume.restrict S) S) :
    let U := fun n => zeroExtendLp hS.measurableSet (WeakSobolevJet.value u)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (evenSpatialMollifier d n).value
    (∀ n, ContDiff ℝ ∞ (U n)) ∧
    Tendsto (fun n => bochnerL2Norm (volume.restrict K) (fun x => U n x-WeakSobolevJet.value u x))
      atTop (𝓝 0) ∧
    (∀ i : Fin d, Tendsto (fun n => bochnerL2Norm (volume.restrict K) (fun x =>
      fderiv ℝ (U n) x (EuclideanSpace.basisFun (Fin d) ℝ i)-
        derivativeComponent (Sym.cons i Sym.nil) (WeakSobolevJet.field 1 u) x)) atTop (𝓝 0)) ∧
    (∀ i j : Fin d, Tendsto (fun n => bochnerL2Norm (volume.restrict K) (fun x =>
      iteratedFDeriv ℝ 2 (U n) x ![EuclideanSpace.basisFun (Fin d) ℝ i,EuclideanSpace.basisFun
          (Fin d) ℝ j]-
        derivativeComponent (Sym.cons j (Sym.cons i Sym.nil))
          (WeakSobolevJet.field 2 u) x)) atTop (𝓝 0)) := by
  intro U
  have hreplace (w : Lp ℝ 2 (volume.restrict S)) (F : ℕ → SpatialCoordinates d → ℝ)
      (ht : Tendsto (fun n => bochnerL2Norm (volume.restrict K)
        (fun x => F n x-zeroExtendLp hS.measurableSet w x)) atTop (𝓝 0)) :
      Tendsto (fun n => bochnerL2Norm (volume.restrict K) (fun x => F n x-w x)) atTop (𝓝 0) := by
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro n
    apply bochnerL2Norm_congr_ae
    filter_upwards [(zeroExtendLp_ae_restrict hS.measurableSet w).filter_mono
      (ae_mono (Measure.restrict_mono hKS le_rfl))] with x hx
    rw [hx]
  refine ⟨fun n => (evenSpatialMollifier d n).smooth_convolution _,?_,?_,?_⟩
  · exact hreplace (WeakSobolevJet.value u) U
      (evenSpatialMollifier_L2_error_restrict_tendsto (zeroExtendLp hS.measurableSet
          (WeakSobolevJet.value u)) K)
  · intro i
    exact hreplace (derivativeComponent (Sym.cons i Sym.nil) (WeakSobolevJet.field 1 u)) _
      (((WeakSobolevJet.field_weak_derivative u (0 : Fin 2) Sym.nil i).zeroExtend
          hS.measurableSet).local_even_mollification_strong_first hS hK hKS)
  · intro i j
    exact hreplace (derivativeComponent (Sym.cons j (Sym.cons i Sym.nil))
        (WeakSobolevJet.field 2 u)) _
      (((WeakSobolevJet.field_weak_derivative u (0 : Fin 2) Sym.nil i).zeroExtend
          hS.measurableSet).local_even_mollification_strong_second hS hK hKS
          ((WeakSobolevJet.field_weak_derivative u (1 : Fin 2)
            (Sym.cons i Sym.nil) j).zeroExtend hS.measurableSet))

end Papers.arxiv_2610_02983
