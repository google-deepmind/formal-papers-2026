/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedBandwidthBoundary
public import Papers.arxiv_2612_50207.FixedBandwidthEdgeRatio
import Mathlib.Tactic

/-! # Propagating the square-root trace term through the covariance correction -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Asymptotics Filter Matrix Set
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private abbrev Expansion {ι : Type*} (l : Filter ι) (h : ι → ℝ) (f : ι → Two) (a b : Two) :=
  (fun i ↦ f i - (a + h i • b)) =O[l] (fun i ↦ h i ^ 2)

private theorem expansion_linear {ι : Type*} {l : Filter ι} {h : ι → ℝ} {f : ι → Two}
    {a b : Two} (ht : Tendsto h l (𝓝 0)) (hf : Expansion l h f a b) :
    (fun i ↦ f i - a) =O[l] h := by
  have hs : (fun i ↦ h i ^ 2) =O[l] h := by
    simpa only [sq,mul_one] using (isBigO_refl h l).mul (ht.isBigO_one ℝ)
  have hb : (fun i ↦ h i • b) =O[l] h :=
    IsBigO.of_bound ‖b‖ (.of_forall fun i ↦ (norm_smul ..).trans_le (mul_comm ..).le)
  exact ((hf.trans hs).add hb).congr (fun _ ↦ by abel) (fun _ ↦ rfl)

private theorem expansion_mul {ι : Type*} {l : Filter ι} {h : ι → ℝ} {f g : ι → Two}
    {a b c d : Two} (ht : Tendsto h l (𝓝 0))
    (hf : Expansion l h f a b) (hg : Expansion l h g c d) :
    Expansion l h (fun i ↦ f i * g i) (a*c) (b*c+a*d) := by
  have hc : (fun _ : ι ↦ c) =O[l] (fun _ ↦ (1 : ℝ)) := tendsto_const_nhds.isBigO_one ℝ
  have lft := (hf.mul hc).congr (fun _ ↦ rfl) (fun i ↦ mul_one (h i ^ 2))
  have both := ((expansion_linear ht hf).mul (expansion_linear ht hg)).congr
    (fun _ ↦ rfl) (fun _ ↦ (sq _).symm)
  apply ((lft.add (hg.const_mul_left a)).add both).congr _ (fun _ ↦ rfl)
  intro i
  simp only [sub_mul,add_mul,mul_sub,mul_add,mul_smul_comm,smul_mul_assoc,smul_add]
  abel

private theorem expansion_transpose {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    {f : ι → Two} {a b : Two} (hf : Expansion l h f a b) :
    Expansion l h (fun i ↦ (f i)ᵀ) aᵀ bᵀ := by
  refine (IsBigO.of_bound 1 ?_).trans hf
  refine .of_forall fun i ↦ ?_
  rw [one_mul,← transpose_smul,← transpose_add,← transpose_sub,
    ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private theorem expansion_inverse {ι : Type*} {l : Filter ι} {h : ι → ℝ} {f : ι → Two}
    {a b : Two} (ht : Tendsto h l (𝓝 0)) (hf : Expansion l h f a b) (hu : IsUnit a) :
    Expansion l h (fun i ↦ (f i)⁻¹) a⁻¹ (-(a⁻¹*b*a⁻¹)) := by
  let c := -(a⁻¹*b*a⁻¹)
  let v := fun i ↦ a⁻¹ + h i • c
  have hv : Expansion l h v a⁻¹ c := by simp [Expansion,v,isBigO_zero]
  have H := expansion_mul ht hf hv
  have ha := a.isUnit_iff_isUnit_det.mp hu
  have slope : b*a⁻¹+a*c = 0 := by
    simp only [c,mul_neg,← Matrix.mul_assoc,Matrix.mul_nonsing_inv a ha,one_mul,add_neg_cancel]
  have eq := a.mul_nonsing_inv ha
  have defect : (fun i ↦ 1-f i*v i) =O[l] (fun i ↦ h i ^ 2) := by
    simpa only [Expansion,eq,slope,smul_zero,add_zero,neg_sub] using H.neg_left
  have ht' := tendsto_sub_nhds_zero_iff.mp ((expansion_linear ht hf).trans_tendsto ht)
  have hc : ContinuousAt (Inv.inv : Two → Two) a := by
    obtain ⟨u,rfl⟩ := hu
    rw [show (Inv.inv : Two → Two) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse]
    exact NormedRing.inverse_continuousAt u
  have inv := (hc.tendsto.comp ht').isBigO_one ℝ
  have M := inv.mul defect
  apply M.congr' _ (.of_forall fun i ↦ one_mul _)
  filter_upwards [ht'.eventually (Units.isOpen.mem_nhds hu)] with i hi
  change (f i)⁻¹ * (1-f i*v i) = (f i)⁻¹-v i
  rw [mul_sub,mul_one,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((f i).isUnit_iff_isUnit_det.mp hi),one_mul]

/-- The first-order change in the trace at the edge gives the first-order change in
the corrected score covariance. The quadratic error is measured in operator norm. -/
theorem fixedBandwidth_edge_covariance_of_trace {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hρ : |ρ| < 1)
    (hs : fullRootLimit g k ρ z = (candidateEdgeValues g k z).1) (G : ℝ → Two) :
    let e := (candidateEdgeValues g k z).1
    let E := dysonCoefficient e
    let F := boundaryTraceMatrix g k z
    let C : Two := diagonal ![signedTraceSlope g k g z.1 z, signedTraceSlope g k k z.2 z]
    let B := E⁻¹ * F * C * F * E⁻¹
    let G₀ := fittedSchurTraceLimit g k ρ z
    let V := limitingTrainingScoreCovariance g k ρ z
    let D : Two := diagonal ![explicitScoreVariance false g k ρ z, explicitScoreVariance true g k ρ z]
    let M := fun η ↦ (1 + G η * E)⁻¹ * V * ((1 + G η * E)⁻¹)ᵀ
    ((fun η ↦ G η - (G₀ + Real.sqrt (η/2) • B)) =O[𝓝[>] 0] (fun η : ℝ ↦ η)) →
      (fun η ↦ M η - (D - Real.sqrt (η/2) • (C*F*D + D*F*C))) =O[𝓝[>] 0] (fun η : ℝ ↦ η) := by
  intro e E F C B G₀ V D M hG
  let l := 𝓝[>] (0:ℝ)
  let h := fun η : ℝ ↦ Real.sqrt (η/2)
  have ht : Tendsto h l (𝓝 0) := by
    simpa only [h, Function.comp_def, Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp
      (show Tendsto (fun η : ℝ ↦ η/2) l (𝓝 0) by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Ioi (0:ℝ)) ((continuous_id.div_const 2).tendsto 0))))
  have hsquare : (fun η : ℝ ↦ h η ^ 2) =ᶠ[l] (fun η ↦ η/2) := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η) using Real.sq_sqrt (by positivity)
  have hscale : (fun η : ℝ ↦ η) =O[l] (fun η ↦ h η ^ 2) := by
    apply IsBigO.of_bound 2
    filter_upwards [hsquare] with η heq
    rw [heq,norm_div]
    norm_num
    linarith
  have hsmall : (fun η ↦ h η ^ 2) =O[l] (fun η : ℝ ↦ η) := by
    apply IsBigO.of_bound (1/2:ℝ)
    filter_upwards [hsquare] with η heq
    rw [heq,norm_div]
    norm_num
    linarith
  let H := 1+G₀*E
  let f := fun η ↦ 1+G η*E
  have heqF : schurTraceMatrixAt g k z e = F := ite_eq_left rfl
  have unitA := fittedSchurCorrection_inverse (z := z) hg hk hx hy hρ
  have unitF := fittedSchurTraceFactorization (z := z) hg hk hx hy hρ
  dsimp only at unitA unitF
  rw [hs,heqF] at unitA unitF
  have hF : F = E*H := unitF.2
  have hE : IsUnit E.det := by
    have he := (candidateEdgeValues_spec hg hk hx hy).1
    change e ∈ Ioo 0 1 at he
    have hsq : e^2 ≠ 1 := by nlinarith [mul_pos (sub_pos.mpr he.2) (by linarith only [he.1] : 0 < 1+e)]
    rw [isUnit_iff_ne_zero]
    simpa [E,dysonCoefficient,det_fin_two,sq,sub_ne_zero] using hsq
  have bE : B * E = H*(C*F) := by
    dsimp only [B]
    rw [Matrix.mul_assoc _ E⁻¹ E,Matrix.nonsing_inv_mul E hE,mul_one,
      show E⁻¹*F = H by rw [hF,← Matrix.mul_assoc,Matrix.nonsing_inv_mul E hE,one_mul],
      Matrix.mul_assoc]
  have fexp : Expansion l h f H (B*E) := by
    have hconst : (fun _ : ℝ ↦ E) =O[l] (fun _ ↦ (1:ℝ)) := tendsto_const_nhds.isBigO_one ℝ
    apply ((hG.trans hscale).mul hconst).congr _ (fun _ ↦ mul_one _)
    intro i
    dsimp only [f,H,h]
    rw [sub_mul,add_mul,smul_mul_assoc]
    abel
  have iexp := expansion_inverse ht fexp unitA.1
  have hslope : -(H⁻¹*(B*E)*H⁻¹) = -(C*F)*H⁻¹ := by
    rw [bE, ← Matrix.mul_assoc H⁻¹ H, Matrix.nonsing_inv_mul H (H.isUnit_iff_isUnit_det.mp unitA.1),
      one_mul,neg_mul]
  rw [hslope] at iexp
  have vexp : Expansion l h (fun _ ↦ V) V 0 := by simp [Expansion,isBigO_zero]
  have cov := expansion_mul ht (expansion_mul ht iexp vexp) (expansion_transpose iexp)
  have base : H⁻¹*V*(H⁻¹)ᵀ = D := by
    rw [show H⁻¹ = F⁻¹*E from unitA.2.1]
    have h₀ := limitingCorrectedScoreCovariance_eq_diagonal_of_edge hg hk hx hy hs
    unfold limitingCorrectedScoreCovariance at h₀
    dsimp only at h₀
    rw [hs,heqF] at h₀
    exact h₀
  have symF : Fᵀ = F := by
    let edge := candidateEdgeValues g k z
    have hd : dysonDenom edge.1 edge.2.1 edge.2.2 ≠ 0 := by
      intro bad
      have hw := (candidateEdgeValues_spec hg hk hx hy).2.2.2.2
      change edge.2.1 * edge.2.2 / dysonDenom edge.1 edge.2.1 edge.2.2 = stationaryPoint g k z at hw
      rw [bad,div_zero] at hw
      exact (stationaryPoint_spec hg hk hx hy).1.ne' hw.symm
    change (dysonTraceMatrix edge.1 edge.2.1 edge.2.2)ᵀ = dysonTraceMatrix edge.1 edge.2.1 edge.2.2
    rw [dysonTraceMatrix_entries hd]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have symC : Cᵀ = C := by simp [C]
  have slope : (-(C*F)*H⁻¹*V + H⁻¹*0)*(H⁻¹)ᵀ + H⁻¹*V*(-(C*F)*H⁻¹)ᵀ =
      -(C*F*D + D*F*C) := by
    rw [← base]
    simp only [transpose_mul,transpose_neg,symF,symC,mul_zero,add_zero,neg_mul,mul_neg,
      Matrix.mul_assoc]
    abel
  apply (cov.trans hsmall).congr _ (fun _ ↦ rfl)
  intro η
  change M η - (_ + h η • _) = _
  rw [base,slope,smul_neg,← sub_eq_add_neg]

end Papers.arxiv_2612_50207.SphericalDesign
