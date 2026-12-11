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


public import Papers.arxiv_2610_14975.LinearStochastic.HilbertGlobalSolution
public import Papers.arxiv_2610_14975.LinearStochastic.InvariantSolutionLift
public import Papers.arxiv_2610_14975.LinearStochastic.ZeroObservationSeparation

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

/-! Genuinely constructed invariant obstructions on every prescribed finite
horizon, using the actual globally pasted forward SDE solution. -/
noncomputable section
namespace LinearStochastic.GlobalInvariantObstruction
open MeasureTheory ProbabilityTheory
open scoped _root_.NNReal _root_.InnerProductSpace _root_.BigOperators
open CommonItoMultichannel SectionLinearDuality InvariantAdjointDynamics
open ZeroObservationFlag HilbertLocalSolution
open HilbertGlobalSolution

variable {Ω E U κ ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [Fintype κ] [Fintype ι] (b : OrthonormalBasis κ ℝ E)
  {W : ι → ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete μ]
  [∀ i, CommonItoIsometry.ForwardIndependent (W i) 𝓕 μ]
  (hW : ∀ i, IsPreBrownianReal (W i) μ) (hWm : ∀ i t, Measurable (W i t))
  (hWc : ∀ i ω, Continuous fun t ↦ W i t ω)

include hWc in
/-- At every prescribed horizon the actual nonzero zero-observation solution
is constructed by the proved global SDE theorem, with no existence premise. -/
theorem exists_zero_observation (i₀ : ι) (T : ℝ≥0)
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (C : ι → E →L[ℝ] E) (D : ι → U →L[ℝ] E)
    (hflag : (coefficients A B C D).flag (Module.finrank ℝ E) ≠ ⊥) :
    ∃ (v : E), v ≠ 0 ∧ ∃ (YT : Ω → E), MemLp YT 2 μ ∧
      ∃ (Y : Lp E 2 (spacetimeMeasure 𝓕 μ T)) (Z : ι → Lp E 2 (spacetimeMeasure 𝓕 μ T)),
        SectionIntegralSolution b hW hWm T (fun _ => v)
          (-(A.adjoint.compLp Y + ∑ i, (C i).adjoint.compLp (Z i))) Z Y YT ∧
        B.adjoint.compLp Y + ∑ i, (D i).adjoint.compLp (Z i) = 0 := by
  let s := coefficients A B C D
  let V := s.flag (Module.finrank ℝ E)
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hflag
  let v₀ : V := ⟨v,hv⟩
  obtain ⟨d⟩ := exists_terminal_dynamics s
  let bV := stdOrthonormalBasis ℝ V
  let c := stdOrthonormalBasis ℝ ℝ
  obtain ⟨Q,QT,hQ,hQT,_⟩ :=
    HilbertGlobalSolution.exists_section_solution bV c hW hWm hWc i₀ T d.drift
    (0 : ℝ →L[ℝ] V) d.diffusion (fun _ => (0 : ℝ →L[ℝ] V))
    (fun _ => v₀) stronglyMeasurable_const (memLp_const v₀)
    (0 : Lp ℝ 2 (spacetimeMeasure 𝓕 μ T))
  have hz : (0 : ℝ →L[ℝ] V).compLp (0 : Lp ℝ 2 (spacetimeMeasure 𝓕 μ T)) = 0 :=
    map_zero ((0 : ℝ →L[ℝ] V).compLpₗ 2 _)
  simp only [hz,add_zero] at hQ
  have hback := InvariantSolutionLift.backward_solution A B C D V d bV b hW hWm T
    (fun _ => v₀) QT Q hQ
  refine ⟨v,hv0,(fun ω => (QT ω : E)),V.subtypeL.comp_memLp' hQT,
    V.subtypeL.compLp Q,InvariantSolutionLift.liftedNoise (mΛ :=
      𝓕.predictable) A B C D V d Q,hback,?_⟩
  exact InvariantSolutionLift.observation_zero (mΛ := 𝓕.predictable) A B C D V d Q

include hWc in
/-- An actual nonzero terminal flag gives strict positive L² separation at
every prescribed finite horizon for an actual nonzero initial state. -/
theorem positive_horizon_separation (i₀ : ι) (T : ℝ≥0)
    (hpair : ∀ i j, CommonItoCross.PairForwardIndependent (W i) (W j) 𝓕 μ)
    (hchannels : ∀ i j, i ≠ j → IndepFun (fun ω t ↦ W i t ω) (fun ω t ↦ W j t ω) μ)
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (C : ι → E →L[ℝ] E) (D : ι → U →L[ℝ] E)
    (hflag : (coefficients A B C D).flag (Module.finrank ℝ E) ≠ ⊥) :
    ∃ (v : E), v ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (u : Lp U 2 (spacetimeMeasure 𝓕 μ T)) (X : Lp E 2 (spacetimeMeasure 𝓕 μ T))
        (XT : Ω → E) (hXT : MemLp XT 2 μ),
        SectionIntegralSolution b hW hWm T (fun _ => v) (A.compLp X + B.compLp u)
          (fun i => (C i).compLp X + (D i).compLp u) X XT → ε ≤ ‖hXT.toLp XT‖ := by
  obtain ⟨v,hv,YT,hYT,Y,Z,hY,hobs⟩ := exists_zero_observation (𝓕 := 𝓕)
    b hW hWm hWc i₀ T A B C D hflag
  obtain ⟨ε,hε,hsep⟩ := ZeroObservationSeparation.positive_terminal_distance b hW hWm
    hpair hchannels T A B C D v hv YT hYT Y Z hY hobs
  exact ⟨v,hv,ε,hε,hsep⟩

include hWc in
/-- For every original control a real forward solution exists on the same
prescribed horizon, and every such solution obeys the strict separation bound. -/
theorem nonempty_separated_forward_family {τ : Type*} [Fintype τ]
    (c : OrthonormalBasis τ ℝ U) (i₀ : ι) (T : ℝ≥0)
    (hpair : ∀ i j, CommonItoCross.PairForwardIndependent (W i) (W j) 𝓕 μ)
    (hchannels : ∀ i j, i ≠ j → IndepFun (fun ω t ↦ W i t ω) (fun ω t ↦ W j t ω) μ)
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (C : ι → E →L[ℝ] E) (D : ι → U →L[ℝ] E)
    (hflag : (coefficients A B C D).flag (Module.finrank ℝ E) ≠ ⊥) :
    ∃ (v : E), v ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧
      (∀ (u : Lp U 2 (spacetimeMeasure 𝓕 μ T)),
        ∃ (X : Lp E 2 (spacetimeMeasure 𝓕 μ T)) (XT : Ω → E), MemLp XT 2 μ ∧
          SectionIntegralSolution b hW hWm T (fun _ => v) (A.compLp X+B.compLp u)
            (fun i => (C i).compLp X+(D i).compLp u) X XT) ∧
      (∀ (u : Lp U 2 (spacetimeMeasure 𝓕 μ T)) (X : Lp E 2 (spacetimeMeasure 𝓕 μ T))
        (XT : Ω → E) (hXT : MemLp XT 2 μ),
        SectionIntegralSolution b hW hWm T (fun _ => v) (A.compLp X+B.compLp u)
          (fun i => (C i).compLp X+(D i).compLp u) X XT → ε ≤ ‖hXT.toLp XT‖) := by
  obtain ⟨v,hv,ε,hε,hsep⟩ := positive_horizon_separation (𝓕:=𝓕) b hW hWm hWc i₀ T
    hpair hchannels A B C D hflag
  refine ⟨v,hv,ε,hε,?_,hsep⟩
  intro u
  obtain ⟨X,XT,hX,hXT,_⟩ := HilbertGlobalSolution.exists_section_solution b c hW hWm hWc i₀ T
    A B C D (fun _ => v) stronglyMeasurable_const (memLp_const v) u
  exact ⟨X,XT,hXT,hX⟩

end LinearStochastic.GlobalInvariantObstruction

end
end
end Papers.arxiv_2610_14975
