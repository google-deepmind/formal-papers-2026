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

/-
Copyright 2026 Yu Wang and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2610_14975.LinearStochastic.VectorH2Extension
public import Papers.arxiv_2610_14975.LinearStochastic.CommonSolutionPaste

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! Actual zero-initial SDE solutions can be placed after a zero time segment.
The predictable state and input are the real isometric window extensions, and
all path and stochastic integral identities are proved. -/
noncomputable section
namespace LinearStochastic.CommonSolutionZeroExtension
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.ENNReal _root_.BigOperators
open CommonItoMultichannel CommonVectorPicard CommonLocalSolution CommonSolutionData
open CommonHorizonRestriction CommonShiftH2 CommonShiftSimple CommonIntegralPaste CommonItoCLM
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {W : ι → ℝ≥0 → Ω → ℝ}
  [∀ i, CommonItoIsometry.ForwardIndependent (W i) 𝓕 μ]
  (hW : ∀ i, IsPreBrownianReal (W i) μ) (hWm : ∀ i t, Measurable (W i t))

/-- The actual integral equation with zero initial value, drift and diffusion
has the literal zero path. -/
theorem zero_equation (T : ℝ≥0) :
    IntegralEquation (𝓕:=𝓕) hW hWm T 0 0 (fun _ ↦ 0) 0 := by
  have ha : ((0 : H2 𝓕 μ T) : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod μ] (fun _ ↦ 0) :=
    ae_of_ae_trim (predictable_le_prod 𝓕) (Lp.coeFn_zero ℝ 2 (spacetimeMeasure 𝓕 μ T))
  have hp := CommonLocalCoefficients.primitive_congr_spacetime T (f:=fun t ω ↦ (0 : H2 𝓕 μ T) (t,ω))
    (g:=0) ha
  intro t ht
  have hi : ∀ᵐ ω ∂μ, ∀ i : ι,
      CommonItoProcessGeneral.itoProcessCLM (hW i) T t (hWm i) (0 : H2 𝓕 μ T) ω = 0 := by
    rw [ae_all_iff]
    intro i
    exact (congrArg (fun f : Lp ℝ 2 μ ↦ ∀ᵐ ω ∂μ, f ω = 0)
      (map_zero (CommonItoProcessGeneral.itoProcessCLM (𝓕 := 𝓕) (hW i) T t (hWm i)))).mpr
      (Lp.coeFn_zero ℝ 2 μ)
  filter_upwards [hp,hi] with ω hp hi
  have hd := hp t ht
  simp only [Pi.zero_apply,integral_zero] at hd
  simp only [Pi.zero_apply,hd,hi,zero_add,Finset.sum_const_zero]

local instance shiftedForwardFamily (a : ℝ≥0) :
    ∀ i, CommonItoIsometry.ForwardIndependent (CommonTimeShift.driver (W i) a)
      (CommonTimeShift.filtration 𝓕 a) μ :=
  fun _ ↦ CommonTimeShift.forwardIndependent a

/-- A genuine local zero-initial solution is translated onto [a,a+δ], retaining
its actual H² state as the exact zero extension and its terminal path. -/
@[expose]
def extend (i₀ : ι) (a δ : ℝ≥0)
    (A : Matrix κ κ ℝ) (B : Matrix κ ν ℝ) (C : ι → Matrix κ κ ℝ) (D : ι → Matrix κ ν ℝ)
    (u : ν → H2 (CommonTimeShift.filtration 𝓕 a) μ δ)
    (q : Solution (𝓕 := CommonTimeShift.filtration 𝓕 a)
      (fun i ↦ CommonTimeShift.preBrownian (hW i) a) (fun i ↦ shiftedMeas (hWm i) a) δ A B C D 0 u)
        :
    Solution hW hWm (a+δ) A B C D 0
      (fun j ↦ CommonH2Extension.extendShift (𝓕:=𝓕) (μ:=μ) (hWm i₀) a δ (a+δ) le_rfl (u j)) := by
  let ext := CommonH2Extension.extendShift (𝓕:=𝓕) (μ:=μ) (hWm i₀) a δ (a+δ) le_rfl
  let X := fun j ↦ ext (q.X j)
  let v := fun j ↦ ext (u j)
  let R := fun j ↦ CommonProcessPaste.paste a (0 : ℝ≥0 → Ω → ℝ) (q.path j)
  have hzero : IsProgressive 𝓕 (0 : ℝ≥0 → Ω → ℝ) := by
    apply IsStronglyProgressive.isProgressive
    intro t
    exact stronglyMeasurable_zero
  have hzcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ (0 : ℝ≥0 → Ω → ℝ) t ω) (Iic a) :=
    Filter.Eventually.of_forall (fun _ ↦ continuousOn_const)
  have hz2 : MemLp (ContinuousDoobL2.pathSup (0 : ℝ≥0 → Ω → ℝ) a) 2 μ := by
    have he : ContinuousDoobL2.pathSup (0 : ℝ≥0 → Ω → ℝ) a = (0 : Ω → ℝ) := by
      funext ω
      simp [ContinuousDoobL2.pathSup]
    rw [he]
    exact MemLp.zero
  have hrep (j : κ) : (X j : ℝ≥0 × Ω →
    ℝ) =ᵐ[(timeMeasureT (a+δ)).prod μ] Function.uncurry (R j) := by
    have hw := VectorH2Extension.window_ae (μ:=μ) a δ (a+δ) le_rfl
      (fun z ↦ q.X j z = q.path j z.1 z.2) (q.representative j)
    have htime : ∀ᵐ t ∂timeMeasureT (a+δ), t ≤ a+δ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htm using htm.2
    have ht : ∀ᵐ z ∂(timeMeasureT (a+δ)).prod μ, z.1 ≤ a+δ :=
      Measure.quasiMeasurePreserving_fst.ae htime
    filter_upwards [CommonH2Extension.extendShift_ae (hWm i₀) a δ (a+δ) le_rfl (q.X j),hw,ht]
      with z he hw ht
    change ext (q.X j) z = CommonProcessPaste.paste a 0 (q.path j) z.1 z.2
    rw [show ext (q.X j) z = _ from he]
    unfold CommonProcessPaste.paste
    by_cases hh : z.1 ≤ a
    · simp [hh,not_lt_of_ge hh]
    · have hw' : a < z.1 ∧ z.1 ≤ a+δ := ⟨lt_of_not_ge hh,ht⟩
      rw [ite_eq_left hw',ite_eq_right hh]
      exact hw hw'
  have hpre (M : Matrix κ κ ℝ) (N : Matrix κ ν ℝ) (j : κ) :
      restriction (hWm i₀) (show a ≤ a+δ from le_add_right le_rfl) (driftInput (a+δ) M N v X j) =
        0 := by
    have hx (k : κ) : restriction (hWm i₀) (show a ≤ a+δ from le_add_right le_rfl) (X k) = 0 :=
      CommonH2Extension.restriction_extendShift_zero (hWm i₀) a δ (a+δ) a le_rfl le_rfl (q.X k)
    have hu (l : ν) : restriction (hWm i₀) (show a ≤ a+δ from le_add_right le_rfl) (v l) = 0 :=
      CommonH2Extension.restriction_extendShift_zero (hWm i₀) a δ (a+δ) a le_rfl le_rfl (u l)
    have he := CommonPastedClasses.map_linearInput a (a+δ)
      (show H2 𝓕 μ (a+δ) →L[ℝ] H2 𝓕 μ a from restriction (hWm i₀) (le_add_right le_rfl))
      M N X v j
    refine he.trans ((congrArg₂ (fun u' Y ↦ driftInput a M N u' Y j)
      (funext hu) (funext hx)).trans ?_)
    change (matrixAction a M (0 : κ → H2 𝓕 μ a)) j + (matrixAction a N (0 : ν → H2 𝓕 μ a)) j = 0
    simp only [map_zero, Pi.zero_apply, add_zero]
  have hshift (M : Matrix κ κ ℝ) (N : Matrix κ ν ℝ) (j : κ) :
      shiftCLM a δ (a+δ) le_rfl (driftInput (a+δ) M N v X j) = driftInput δ M N u q.X j := by
    have hx (k : κ) : shiftCLM a δ (a+δ) le_rfl (X k) = q.X k :=
      CommonH2Extension.shift_extendShift (hWm i₀) a δ (a+δ) le_rfl (q.X k)
    have hu (l : ν) : shiftCLM a δ (a+δ) le_rfl (v l) = u l :=
      CommonH2Extension.shift_extendShift (hWm i₀) a δ (a+δ) le_rfl (u l)
    have he := CommonPastedClasses.map_linearInput δ (a+δ)
      (show H2 𝓕 μ (a+δ) →L[ℝ] H2 (CommonTimeShift.filtration 𝓕 a) μ δ from
        shiftCLM a δ (a+δ) le_rfl) M N X v j
    exact he.trans (congrArg₂ (fun u' Y ↦ driftInput δ M N u' Y j) (funext hu) (funext hx))
  refine ⟨X,R,fun j ↦ CommonProcessPaste.progressive a hzero (q.progressive j),?_,?_,hrep,?_,?_⟩
  · intro j
    filter_upwards [q.continuous j,q.initial j] with ω hc hi
    exact CommonProcessPaste.continuousOn a δ _ _ continuousOn_const hc hi.symm
  · intro j
    exact CommonProcessPaste.paste_S2 μ a δ hzero (q.progressive j) hzcont (q.continuous j)
      (q.initial j).symm hz2 (q.squareSup j)
  · intro j
    change CommonProcessPaste.paste a 0 (q.path j) 0 =ᵐ[μ] 0
    rw [CommonProcessPaste.paste_zero]
    exact Filter.EventuallyEq.rfl
  · intro j
    apply CommonIntegralPaste.paste_equation hW hWm i₀ a δ 0
      (driftInput (a+δ) A B v X j) (fun i ↦ noiseInput (a+δ) C D v X i j) 0 (q.path j)
    · have hn (i : ι) : restriction (hWm i₀) (show a ≤ a+δ from le_add_right le_rfl)
          (noiseInput (a+δ) C D v X i j) = 0 := hpre (C i) (D i) j
      exact (congrArg₂ (fun d n ↦ IntegralEquation (𝓕 := 𝓕) hW hWm a 0 d n 0)
        (hpre A B j) (funext hn)).mpr (zero_equation (𝓕 := 𝓕) hW hWm a)
    · have hn (i : ι) : shiftCLM a δ (a+δ) le_rfl (noiseInput (a+δ) C D v X i j) =
          noiseInput δ C D u q.X i j := hshift (C i) (D i) j
      simpa only [Pi.zero_apply,hshift,hn] using q.equation j

/-- Coordinate state norms are preserved exactly by the actual extension. -/
theorem extend_state_norm (i₀ : ι) (a δ : ℝ≥0)
    (A : Matrix κ κ ℝ) (B : Matrix κ ν ℝ) (C : ι → Matrix κ κ ℝ) (D : ι → Matrix κ ν ℝ)
    (u : ν → H2 (CommonTimeShift.filtration 𝓕 a) μ δ)
    (q : Solution (𝓕 := CommonTimeShift.filtration 𝓕 a)
      (fun i ↦ CommonTimeShift.preBrownian (hW i) a) (fun i ↦ shiftedMeas (hWm i) a) δ A B C D 0 u)
        :
    ‖(extend hW hWm i₀ a δ A B C D u q).X‖ = ‖q.X‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    change ‖CommonH2Extension.extendShift (𝓕:=𝓕) (μ:=μ) (hWm i₀) a δ (a+δ) le_rfl (q.X j)‖ ≤ _
    rw [(CommonH2Extension.extendShift (𝓕:=𝓕) (μ:=μ) (hWm i₀) a δ (a+δ) le_rfl).norm_map]
    exact norm_le_pi_norm q.X j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    have hh := norm_le_pi_norm (extend hW hWm i₀ a δ A B C D u q).X j
    simpa only [extend,(CommonH2Extension.extendShift (𝓕:=𝓕) (μ:=μ) (hWm i₀) a δ
        (a+δ) le_rfl).norm_map] using hh
end LinearStochastic.CommonSolutionZeroExtension

end
end
end Papers.arxiv_2610_14975
