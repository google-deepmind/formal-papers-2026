/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactSchurExpansion
public import Papers.arxiv_2612_50207.InformativeVariancePositive
public import Papers.arxiv_2612_50207.Population
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic

/-! # The edge coefficient of the squared correlation in Proposition C.4 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Asymptotics Filter Matrix Set
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private theorem ratio_of_quadratic_remainder {ι : Type*} {l : Filter ι}
    {h : ι → ℝ} (ht : Tendsto h l (𝓝 0)) {M : ι → Two} {D L : Two}
    (hxy : D 0 1 = 0) (hx : 0 < D 0 0) (hy : 0 < D 1 1)
    (hR : (fun i ↦ M i - (D - h i • L)) =O[l] (fun i ↦ h i ^ 2)) :
    (fun i ↦ covarianceCorrSq (M i) - h i ^ 2 * L 0 1 ^ 2 / (D 0 0 * D 1 1))
      =O[l] (fun i ↦ h i ^ 3) := by
  let R := fun i ↦ M i - (D - h i • L)
  have hh := isBigO_refl h l
  have hsquare : (fun i ↦ h i ^ 2) =O[l] h := by
    simpa only [sq,mul_one] using hh.mul (ht.isBigO_one ℝ)
  have hlinear : (fun i ↦ h i • L) =O[l] h := by
    apply IsBigO.of_bound ‖L‖
    exact .of_forall fun _ ↦ (norm_smul ..).trans_le (mul_comm ..).le
  have hdist : (fun i ↦ M i - D) =O[l] h := ((hR.trans hsquare).sub hlinear).congr
    (fun _ ↦ by abel) (fun _ ↦ rfl)
  have hM : Tendsto M l (𝓝 D) := tendsto_sub_nhds_zero_iff.mp (hdist.trans_tendsto ht)
  let invVar := fun A : Two ↦ (A 0 0 * A 1 1)⁻¹
  have dentry (i j : Fin 2) : DifferentiableAt ℝ (fun A : Two ↦ A i j) D :=
    (entryLinearMap ℝ ℝ i j).toContinuousLinearMap.differentiableAt
  have dinv : DifferentiableAt ℝ invVar D :=
    ((dentry 0 0).mul (dentry 1 1)).inv (mul_ne_zero hx.ne' hy.ne')
  have hinv := (dinv.isBigO_sub.comp_tendsto hM).trans hdist
  have boundInv := (dinv.continuousAt.tendsto.comp hM).isBigO_one ℝ
  let ev := (entryLinearMap ℝ ℝ (0 : Fin 2) (1 : Fin 2)).toContinuousLinearMap
  have hoff : (fun i ↦ M i 0 1 + h i * L 0 1) =O[l] (fun i ↦ h i ^ 2) := by
    have hb : (fun i ↦ ev (R i)) =O[l] R :=
      IsBigO.of_bound ‖ev‖ (.of_forall fun _ ↦ ev.le_opNorm _)
    apply (hb.trans hR).congr _ (fun _ ↦ rfl)
    intro i
    change (M i 0 1 - (D 0 1 - h i * L 0 1)) = _
    rw [hxy]
    ring
  have hsum : (fun i ↦ M i 0 1 - h i * L 0 1) =O[l] h :=
    ((hoff.trans hsquare).sub (hh.const_mul_left (2 * L 0 1))).congr
      (fun _ ↦ by ring) (fun _ ↦ rfl)
  have hnum : (fun i ↦ M i 0 1 ^ 2 - h i ^ 2 * L 0 1 ^ 2) =O[l] (fun i ↦ h i ^ 3) :=
    (hoff.mul hsum).congr (fun _ ↦ by ring) (fun _ ↦ by ring)
  have first := hnum.mul boundInv
  have second := ((isBigO_refl (fun i ↦ h i ^ 2) l).const_mul_left (L 0 1 ^ 2)).mul hinv
  have a : (fun i ↦ (M i 0 1 ^ 2 - h i ^ 2 * L 0 1 ^ 2) * invVar (M i))
      =O[l] (fun i ↦ h i ^ 3) := first.congr (fun _ ↦ rfl) (fun _ ↦ mul_one _)
  have b : (fun i ↦ L 0 1 ^ 2 * h i ^ 2 * (invVar (M i) - invVar D))
      =O[l] (fun i ↦ h i ^ 3) :=
    second.congr (fun _ ↦ rfl) (fun _ ↦ by ring)
  apply (a.add b).congr _ (fun _ ↦ rfl)
  intro i
  simp only [covarianceCorrSq,invVar,div_eq_mul_inv]
  ring

/-- The covariance expansion at the edge gives the squared-correlation expansion, with
a strictly positive coefficient for every admissible correlation, including independence. -/
theorem fixedBandwidth_edge_squaredCorrelation_of_covariance {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hρ : |ρ| < 1)
    (M : ℝ → Two) :
    let ax := explicitScoreVariance false g k ρ z
    let ay := explicitScoreVariance true g k ρ z
    let cx := signedTraceSlope g k g z.1 z
    let cy := signedTraceSlope g k k z.2 z
    let F := boundaryTraceMatrix g k z
    let D : Two := diagonal ![ax,ay]
    let C : Two := diagonal ![cx,cy]
    let L := C * F * D + D * F * C
    let b := F 0 1 ^ 2 * (cx * ay + cy * ax)^2 / (2 * ax * ay)
    (0 < b) ∧
      (((fun η ↦ M η - (D - Real.sqrt (η/2) • L)) =O[𝓝[>] 0] (fun η : ℝ ↦ η)) →
      (fun η ↦ covarianceCorrSq (M η) - η*b) =O[𝓝[>] 0] (fun η : ℝ ↦ η ^ (3/2:ℝ))) := by
  intro ax ay cx cy F D C L b
  let h := fun η : ℝ ↦ Real.sqrt (η/2)
  have ht : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    simpa only [h, Function.comp_def, Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp
      (show Tendsto (fun η : ℝ ↦ η/2) (𝓝[>] 0) (𝓝 0) by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Ioi (0:ℝ)) ((continuous_id.div_const 2).tendsto 0))))
  have hax : 0 < ax := explicitScoreVariance_pos false hg hk hx hy hρ
  have hay : 0 < ay := explicitScoreVariance_pos true hg hk hx hy hρ
  obtain ⟨_,_,_,_,_,hcx,hcy,_⟩ := exists_joint_signed_traces hg hk hx hy
  let E := candidateEdgeValues g k z
  have hδ : dysonDenom E.1 E.2.1 E.2.2 ≠ 0 := by
    intro bad
    have he := (candidateEdgeValues_spec hg hk hx hy).2.2.2.2
    change dysonParameter E.1 E.2.1 E.2.2 = stationaryPoint g k z at he
    rw [dysonParameter,bad,div_zero] at he
    exact (stationaryPoint_spec hg hk hx hy).1.ne' he.symm
  have hf : F 0 1 ≠ 0 := by
    dsimp only [F,boundaryTraceMatrix]
    rw [dysonTraceMatrix_entries hδ]
    exact div_ne_zero (by norm_num) hδ
  have hl : L 0 1 = F 0 1 * (cx * ay + cy * ax) := by
    simp [L,C,D,Matrix.mul_apply,diagonal_apply]
    ring
  refine ⟨div_pos (mul_pos (sq_pos_of_ne_zero hf)
    (sq_pos_of_pos (add_pos (mul_pos hcx hay) (mul_pos hcy hax)))) (by positivity), ?_⟩
  intro hcov
  have sqh (η : ℝ) (hη : 0 < η) : h η ^ 2 = η/2 := Real.sq_sqrt (by positivity)
  have hs : (fun η : ℝ ↦ η) =O[𝓝[>] 0] (fun η ↦ h η ^ 2) := by
    apply IsBigO.of_bound 2
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [sqh η hη,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hη,abs_of_pos (half_pos hη)]
    linarith
  have result := ratio_of_quadratic_remainder ht (D := D) (L := L)
    (by simp [D]) (by simpa [D] using hax) (by simpa [D] using hay) (hcov.trans hs)
  have scale : (fun η ↦ h η ^ 3) =O[𝓝[>] 0] (fun η : ℝ ↦ η ^ (3/2:ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hr : η^(3/2:ℝ) = η * Real.sqrt η := by
      rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hη,Real.rpow_one,Real.sqrt_eq_rpow]
    have hle : h η ≤ Real.sqrt η := Real.sqrt_le_sqrt (half_le_self hη.le)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,hr,abs_of_nonneg (by positivity : 0 ≤ η * Real.sqrt η),
      abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _),one_mul,pow_succ,sqh η hη]
    exact mul_le_mul (half_le_self hη.le) hle (Real.sqrt_nonneg _) hη.le
  apply (result.trans scale).congr' _ .rfl
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [sqh η hη,hl]
  simp [D,b,div_eq_mul_inv]
  ring

end Papers.arxiv_2612_50207.SphericalDesign
