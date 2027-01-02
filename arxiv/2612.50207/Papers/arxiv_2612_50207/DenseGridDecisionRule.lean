/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DenseGridOracleUpper
public import Papers.arxiv_2612_50207.DenseGridScoreSelection
public import Papers.arxiv_2612_50207.CompactScoreCorrelation
public import Papers.arxiv_2612_50207.PooledCovariance
public import Papers.arxiv_2612_50207.Population
public import Papers.arxiv_2612_50207.OracleScoreIdentity
public import Papers.arxiv_2612_50207.SphericalOracleUnitAction
import Mathlib.Tactic

/-! # The decision rule obtained by maximizing the smoothed squared correlation -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix MeasureTheory Set WithLp NormedSpace
open scoped RealInnerProductSpace
open scoped Topology

variable (n p q : ℕ)
local notation "D" => SphericalSample n p q
local notation "I" => Fin (p+1) ⊕ Fin (q+1)
local notation "M" => Matrix I I ℝ
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

theorem gridRootDimension : 2 ≤ Fintype.card I := by simp; omega

local notation "dim" => gridRootDimension p q

/-- Smoothed squared correlation on the analysis rows, with trace divisor ν. -/
noncomputable def gridReportedScore (ν : ℕ) (η : ℝ) (d : D) (z : ℝ × ℝ) : ℝ :=
  smoothedTraceCorrSqWithDivisor ν dim z.1 z.2 η (fun i ↦ (d i).ofLp)

/-- Select the first maximizer in the supplied ordering. -/
noncomputable def gridFirstPenalty (ν : ℕ) (η : ℝ) (L : List (ℝ × ℝ)) (d : D) : ℝ × ℝ :=
  firstGridMaximizer L (gridReportedScore n p q ν η d)

/-- Leading generalized eigenvector on the analysis rows. -/
noncomputable def gridRidgeDirection (z : ℝ × ℝ) (d : D) : I → ℝ :=
  selectedRidgeDirection z.1 z.2 ((0 : Fin 2).castLE dim) (empiricalGram (fun i ↦ (d i).ofLp))

/-- Normalize each coefficient block to a unit vector, completing a zero block by the
same fixed unit vector as for the oracle decision rule. -/
noncomputable def gridRidgeAction (z : ℝ × ℝ) (d : D) : SphericalParameters p q := by
  exact fixedAction n p q z d

/-- Completing a zero block cannot lower utility. The inequality applies to any realized
penalty, including one selected from the data. -/
theorem gridRidge_score_le_utility (ρ : ℝ) (z : ℝ × ℝ) (d : D) (θ : SphericalParameters p q) :
    let w := gridRidgeDirection n p q z d
    scoreCorrSq 1 (ρ • vecMulVec θ.1.val.ofLp θ.2.val.ofLp) 1 (w ∘ Sum.inl) (w ∘ Sum.inr) ≤
      ρ^2 * sphericalAlignmentUtility (gridRidgeAction n p q z d) θ :=
  score_le_completed n p q ρ z d θ

/-- For either centering the score equals squared signal strength times utility almost
surely, simultaneously at every positive penalty pair. This includes data-dependent penalties. -/
theorem gridRidge_score_eq_utility_ae (ρ : ℝ) (hρ : |ρ| < 1) (hn : 2 ≤ n)
    (θ : SphericalParameters p q) (c : Bool) :
    ∀ᵐ d ∂sphericalSamplingKernel n p q ρ θ, ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 →
      let d' := sphericalAnalysisSample c d
      let w := gridRidgeDirection n p q z d'
      scoreCorrSq 1 (ρ • vecMulVec θ.1.val.ofLp θ.2.val.ofLp) 1 (w ∘ Sum.inl) (w ∘ Sum.inr) =
        ρ^2 * sphericalAlignmentUtility (gridRidgeAction n p q z d') θ := by
  filter_upwards [sphericalSamplingKernel_ae_leadingRidgeRoot_pos n p q ρ hρ hn θ c] with d hd
  intro z hx hy d' w
  let S := empiricalGram (fun i ↦ (d' i).ofLp)
  let k : Fin (Fintype.card I) := ⟨0,by simp⟩
  obtain ⟨F,hr,hv⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef _) hx hy
  have ht : 0 < F.root k := (hr k).symm ▸ hd _ _ hx hy
  have hu := hasUnitBlocks_of_ridge_eigenvector S F.metric_pos ht.ne' (F.basis k)
    (F.basis.ne_zero k) (F.eigen k)
  have hw : F.basis k = w := hv k
  rw [hw] at hu
  let x := toLp 2 (w ∘ Sum.inl)
  let y := toLp 2 (w ∘ Sum.inr)
  change ‖normalize x‖ = 1 ∧ ‖normalize y‖ = 1 at hu
  have hbx : x ≠ 0 := by intro h; simpa [h] using hu.1
  have hby : y ≠ 0 := by intro h; simpa [h] using hu.2
  rw [spherical_scoreCorrSq]
  change ρ^2 * _ * _ = ρ^2 * (⟪unitBlock x,θ.1.val⟫^2 * ⟪unitBlock y,θ.2.val⟫^2)
  simp only [unitBlock,ite_eq_right hbx,ite_eq_right hby,← mul_assoc]
  rw [← sq_dot_div_eq_normalized_inner_sq, ← sq_dot_div_eq_normalized_inner_sq]
  rfl

private theorem measurable_grid_resolvent_entry (η : ℝ) (z : ℝ × ℝ) (a b : I) :
    Measurable (fun S : M ↦ smoothedReducedRidgeInverse dim z.1 z.2 η S a b) := by
  let k := (0 : Fin 2).castLE dim
  let t := fun j (S : M) ↦ selectedRidgeRoot z.1 z.2 j S
  let V := fun j (S : M) ↦ selectedRidgeDirection z.1 z.2 j S
  have ht j : Measurable (t j) := measurable_selectedRidgeRoot _ _ _
  have hv j i : Measurable (fun S ↦ V j S i) :=
    (measurable_pi_apply i).comp (measurable_selectedRidgeDirection _ _ _)
  simp only [smoothedReducedRidgeInverse_entry,smoothedInverseWeight]
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  have hu := (ht j).sub (ht k)
  exact ((hu.div ((hu.pow_const 2).add measurable_const)).mul (hv j a)).mul (hv j b)

private theorem measurable_grid_block_trace {A B : Type*} [Fintype A] [Fintype B]
    (η : ℝ) (z : ℝ × ℝ) (f : A → I) (g : B → I) :
    Measurable (fun S : M ↦ ∑ i, ∑ j,
      smoothedReducedRidgeInverse dim z.1 z.2 η S (f i) (g j) * S (g j) (f i)) := by
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_grid_resolvent_entry p q η z _ _).mul
      ((measurable_pi_apply (f i)).comp (measurable_pi_apply (g j)))

private theorem measurable_grid_trace_entry (ν : ℕ) (η : ℝ) (z : ℝ × ℝ) (a b : Fin 2) :
    Measurable (fun S : M ↦ smoothedRidgeTraceMatrix ν S dim z.1 z.2 η a b) := by
  fin_cases a <;> fin_cases b
  · exact measurable_const.mul (measurable_grid_block_trace p q η z Sum.inl Sum.inl)
  · exact measurable_const.mul (measurable_grid_block_trace p q η z Sum.inl Sum.inr)
  · exact measurable_const.mul (measurable_grid_block_trace p q η z Sum.inr Sum.inl)
  · exact measurable_const.mul (measurable_grid_block_trace p q η z Sum.inr Sum.inr)

private theorem measurable_grid_factor (ν : ℕ) (η : ℝ) (z : ℝ × ℝ) :
    Measurable (fun S : M ↦ smoothedRidgeTraceFactor ν S dim z.1 z.2 η) := by
  let t := selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim)
  have ht : Measurable t := measurable_selectedRidgeRoot _ _ _
  have hE (a b : Fin 2) : Measurable (fun S : M ↦ deletionScoreMatrix (t S) a b) :=
    (ht.mul_const _).sub_const _
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  change Measurable (fun S : M ↦ (1 : Two) a b +
    ∑ j, smoothedRidgeTraceMatrix ν S dim z.1 z.2 η a j * deletionScoreMatrix (t S) j b)
  exact measurable_const.add (Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_grid_trace_entry p q ν η z a j).mul (hE j b))

private theorem measurable_grid_inverse (ν : ℕ) (η : ℝ) (z : ℝ × ℝ) :
    Measurable (fun S : M ↦ (smoothedRidgeTraceFactor ν S dim z.1 z.2 η)⁻¹) := by
  have hi : Measurable (fun A : Two ↦ A⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  exact hi.comp (measurable_grid_factor p q ν η z)

open scoped Matrix.Norms.L2Operator in
/-- At a fixed penalty the reported score is Borel measurable, also at a tie or a singular
trace factor. -/
theorem measurable_gridReportedScore (ν : ℕ) (η : ℝ) (z : ℝ × ℝ) :
    Measurable (fun d : D ↦ gridReportedScore n p q ν η d z) := by
  let S := fun d : D ↦ empiricalGram (fun i ↦ (d i).ofLp)
  have hS : Continuous S := by
    apply continuous_matrix
    intro a b
    change Continuous (fun d : D ↦ (n : ℝ)⁻¹ * ∑ i, d i a * d i b)
    fun_prop
  let H := fun d : D ↦ smoothedTraceCovarianceWithDivisor ν dim z.1 z.2 η (fun i ↦ (d i).ofLp)
  have hs := (measurable_selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim)).comp hS.measurable
  have hA := (measurable_grid_inverse p q ν η z).comp hS.measurable
  have hV : Measurable (fun d : D ↦ trainingScoreCovariance dim z.1 z.2
      (viewData (observationColumns d) id)) := by
    simp_rw [← sum_fullLeadingScore_outer_eq_trainingScoreCovariance]
    exact measurable_moment _ (fun i ↦ (measurable_fitted_scores dim z.1 z.2 i).1)
  have hH : Measurable H := (hA.mul hV).mul (continuous_id.matrix_transpose.measurable.comp hA)
  have hm (a b : Fin 2) : Measurable (fun d ↦ H d a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hH)
  apply Measurable.ite ((measurableSet_lt measurable_const hs).inter
    ((measurableSet_lt measurable_const (hm 0 0)).inter (measurableSet_lt measurable_const (hm 1 1))))
    _ measurable_const
  exact ((hm 0 1).pow_const 2).div ((hm 0 0).mul (hm 1 1))

private theorem first_cons {Z : Type*} [Inhabited Z] (a : Z) (L : List Z) (h : L ≠ []) (f : Z → ℝ) :
    firstGridMaximizer (a :: L) f =
      if f a < f (firstGridMaximizer L f) then firstGridMaximizer L f else a := by
  unfold firstGridMaximizer
  rw [List.argmax_cons]
  cases h' : L.argmax f with
  | none => exact (h (List.argmax_eq_none.mp h')).elim
  | some z =>
    simp only [Option.getD_some]
    split <;> rfl

private theorem measurable_first_grid {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [Inhabited Z] (F : Ω → Z → ℝ) (hF : ∀ z, Measurable (fun d ↦ F d z)) (L : List Z) :
    Measurable (fun d ↦ firstGridMaximizer L (F d)) ∧
    Measurable (fun d ↦ F d (firstGridMaximizer L (F d))) := by
  induction L with
  | nil => exact ⟨measurable_const,hF default⟩
  | cons a L ih =>
    by_cases h : L = []
    · subst L
      exact ⟨measurable_const,hF a⟩
    · have he := measurableSet_lt (hF a) ih.2
      constructor
      · simp_rw [first_cons a L h]
        exact Measurable.ite he ih.1 measurable_const
      · simp_rw [first_cons a L h,apply_ite]
        exact Measurable.ite he ih.2 (hF a)

/-- Measurability of the first maximizing penalty with a deterministic tie order. -/
theorem measurable_gridFirstPenalty (ν : ℕ) (η : ℝ) (L : List (ℝ × ℝ)) :
    Measurable (gridFirstPenalty n p q ν η L) :=
  (measurable_first_grid _ (measurable_gridReportedScore n p q ν η) L).1

/-- A measurable choice from a finite grid gives a measurable pair of unit directions. -/
theorem measurable_gridRidgeAction_of_mem (L : List (ℝ × ℝ)) (chosen : D → ℝ × ℝ)
    (hm : Measurable chosen) (hmem : ∀ d, chosen d ∈ L) :
    Measurable (fun d ↦ gridRidgeAction n p q (chosen d) d) := by
  classical
  let pick (d : D) : (L.toFinset : Set (ℝ × ℝ)) := ⟨chosen d,List.mem_toFinset.mpr (hmem d)⟩
  have hpick : Measurable pick := hm.subtype_mk
  have hf : Measurable (fun t : D × (L.toFinset : Set (ℝ × ℝ)) ↦
      fixedAction n p q t.2.val t.1) := by
    apply measurable_from_prod_countable_left
    intro z
    exact measurable_fixedAction n p q z.val
  unfold gridRidgeAction
  simpa only [Function.comp_def, id_eq, pick] using hf.comp (measurable_id.prodMk hpick)

end Papers.arxiv_2612_50207.SphericalDesign
