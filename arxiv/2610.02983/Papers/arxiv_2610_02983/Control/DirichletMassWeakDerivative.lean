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

public import Papers.arxiv_2610_02983.Control.DirichletTimeLoad
public import Papers.arxiv_2610_02983.Control.AllEnergyControlTests

/-! The original weak identity gives the actual energy-valued derivative of the pivot mass. -/
public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology BigOperators NNReal ContDiff
namespace Papers.arxiv_2610_02983

variable {d : ℕ} {S : Set (SpatialCoordinates d)}

attribute [local irreducible] timeTensor bochnerL2ProductIsometry
attribute [local irreducible] dirichletTimeMass dirichletTimeLoad

private theorem massLoad_balance (m a b c d e l : ℝ) (hm : m = a) (hl : l = e - b - c)
    (h : -a + b + c = d + e) : -m=d+l := by linarith only [hm,hl,h]

theorem FiniteDirichletControlIdentity.mass_test_identity
    {T : ℝ} (hTpos : 0 < T) (hS : IsOpen S)
    [IsFiniteMeasure (volume.restrict S)]
    {b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S))}
    {y0 : Lp ℝ 2 (volume.restrict S)}
    {Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T))}
    {U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T))}
    (hid : FiniteDirichletControlIdentity T S b y0 Y U)
    (η f : ℝ → ℝ) (hη : ContinuousOn η (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ t, t ∈ Icc 0 T → HasDerivWithinAt η (f t) (Icc 0 T) t)
    (w : DirichletEnergyState S) :
    -inner ℝ ((dirichletTimeMass S hS).compLpL 2 (volume.restrict (Ioc 0 T)) Y)
      (timeTensor T w ((continuous_time_memLp T f hf).toLp f))=
    inner ℝ y0 (η 0 • dirichletStateValue S w)+
      inner ℝ (dirichletTimeLoad T hS b Y U)
        (timeTensor T w ((continuous_time_memLp T η hη).toLp η)) := by
  exact massLoad_balance _ _ _ _ _ _ _ (dirichletTimeMass_pairing T hS Y w _)
    (dirichletTimeLoad_pairing T hS b Y U w _) (hid.all_energy_tests hTpos hS η f hη hf hd w)

theorem FiniteDirichletControlIdentity.mass_weak_time_derivative
    {T : ℝ} (hS : IsOpen S) [IsFiniteMeasure (volume.restrict S)]
    {b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S))}
    {y0 : Lp ℝ 2 (volume.restrict S)}
    {Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T))}
    {U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T))}
    (hid : FiniteDirichletControlIdentity T S b y0 Y U)
    (g : TimeGrid) (hT : g.period = T) :
    HasWeakTimeDerivative g
      ((dirichletTimeMass S hS).compLpL 2 (volume.restrict (Ioc 0 T)) Y)
      (dirichletTimeLoad T hS b Y U) := by
  let := dirichletEnergyState_complete hS
  intro φ hφ hc hs
  have hTpos : 0 < T := hT ▸ g.period_pos
  have hη : ContinuousOn φ (Icc 0 T) := hφ.continuous.continuousOn
  have hf : ContinuousOn (deriv φ) (Icc 0 T) := (hφ.continuous_deriv (by simp)).continuousOn
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt φ (deriv φ t) (Icc 0 T) t :=
    (hφ.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hzero : φ 0=0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl 0) (hs h).1)
  have hμ : g.timeMeasure=volume.restrict (Ioc 0 T) := by
    rw [TimeGrid.timeMeasure,hT,restrict_Ioo_eq_restrict_Ioc]
  rw [hμ]
  apply ext_inner_right ℝ
  intro w
  rw [inner_neg_left]
  have ht := hid.mass_test_identity hTpos hS φ (deriv φ) hη hf hd w
  simp only [hzero,zero_smul,inner_zero_right,zero_add] at ht
  rw [inner_timeTensor_integral,inner_timeTensor_integral] at ht
  have he₁ : (∫ t, ((continuous_time_memLp T (deriv φ) hf).toLp (deriv φ)) t •
      ((dirichletTimeMass S hS).compLpL 2 (volume.restrict (Ioc 0 T)) Y) t ∂(volume.restrict
          (Ioc 0 T)))=
      ∫ t, deriv φ t • ((dirichletTimeMass S hS).compLpL 2 (volume.restrict
          (Ioc 0 T)) Y) t ∂(volume.restrict (Ioc 0 T)) := by
    apply integral_congr_ae
    filter_upwards [(continuous_time_memLp T (deriv φ) hf).coeFn_toLp] with t ht
    rw [ht]
  have he₂ : (∫ t,
    ((continuous_time_memLp T φ hη).toLp φ) t • (dirichletTimeLoad T hS b Y U) t ∂(volume.restrict
        (Ioc 0 T)))=
      ∫ t, φ t • (dirichletTimeLoad T hS b Y U) t ∂(volume.restrict (Ioc 0 T)) := by
    apply integral_congr_ae
    filter_upwards [(continuous_time_memLp T φ hη).coeFn_toLp] with t ht
    rw [ht]
  rw [he₁,he₂] at ht
  linarith


end Papers.arxiv_2610_02983
