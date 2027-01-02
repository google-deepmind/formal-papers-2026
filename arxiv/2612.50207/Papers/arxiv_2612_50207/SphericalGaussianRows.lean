/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianTransformedDeletion
public import Papers.arxiv_2612_50207.GaussianCenteringContrast
public import Papers.arxiv_2612_50207.GaussianSchurMoments
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-! # Gaussian bulk coordinates and the two signal innovations -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp MeasureTheory ProbabilityTheory
variable {p q r : ℕ}
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)
local notation "I" => X ⊕ Y
local notation "K" => Fin p ⊕ Fin q

/-- Population covariance with identity marginals and a single canonical pair. -/
def covariance (ρ : ℝ) (u : X → ℝ) (v : Y → ℝ) : Matrix I I ℝ :=
  fromBlocks 1 (ρ • vecMulVec u v) (ρ • vecMulVec v u) 1

/-- Mixing matrix on the right of standard row data. Only the first Y column changes. -/
noncomputable def mixing (p q : ℕ) (ρ : ℝ) :
    Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ :=
  fromBlocks 1 (ρ • single 0 0 1) 0
    (diagonal (fun j ↦ if j=0 then Real.sqrt (1-ρ^2) else 1))

theorem mixing_gram (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    (mixing p q ρ)ᵀ * mixing p q ρ =
      covariance ρ (Pi.single (0 : X) 1) (Pi.single (0 : Y) 1) := by
  have h := Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).2 hρ))
  simp [mixing, covariance, fromBlocks_transpose, fromBlocks_multiply, diagonal_mul_diagonal]
  refine ⟨?_,?_,?_⟩ <;> ext i j
  all_goals by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp_all [single, vecMulVec_apply, Matrix.one_apply, diagonal_apply, smul_eq_mul, ← sq] <;> grind

theorem mixing_isUnit (ρ : ℝ) (hρ : |ρ| < 1) : IsUnit (mixing p q ρ) := by
  have hs : 0 < Real.sqrt (1-ρ^2) :=
    Real.sqrt_pos.2 (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 hρ))
  rw [Matrix.isUnit_iff_isUnit_det, mixing, det_fromBlocks_zero₂₁, det_one, one_mul, det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by split_ifs <;> simp [hs.ne']))

theorem covariance_rotated (u : X → ℝ) (v : Y → ℝ) (ρ : ℝ)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (hu : Aᵀ *ᵥ u = Pi.single 0 1) (hv : Bᵀ *ᵥ v = Pi.single 0 1) :
    let U := fromBlocks A 0 0 B
    Uᵀ * covariance ρ u v * U = covariance ρ (Pi.single 0 1) (Pi.single 0 1) := by
  intro U
  simp [U, covariance, fromBlocks_transpose, fromBlocks_multiply, Matrix.smul_mul,
    Matrix.mul_smul, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hu, hv, hA, hB]

/-- Whiten the signal pair after the two within-view rotations. For |ρ|<1 this recovers
standard normal innovations on the observations' own probability space. -/
theorem whitened_rows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : Fin r → Ω → EuclideanSpace ℝ I) (u : X → ℝ) (v : Y → ℝ) (ρ : ℝ) (hρ : |ρ| < 1)
    (hS : (covariance ρ u v).PosSemidef)
    (hi : iIndepFun R P) (hl : ∀ i, HasLaw (R i) (multivariateGaussian 0 (covariance ρ u v)) P)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (hu : Aᵀ *ᵥ u = Pi.single 0 1) (hv : Bᵀ *ᵥ v = Pi.single 0 1) :
    let U := fromBlocks A 0 0 B
    let M := mixing p q ρ
    let W := fun ω ↦ rowData R ω * U * M⁻¹
    HasLaw (fun ω i ↦ toLp 2 (W ω i)) (Measure.pi fun _ : Fin r ↦ stdGaussian _) P ∧
      ∀ ω, W ω * M = rowData R ω * U := by
  intro U M W
  have hm : IsUnit M := mixing_isUnit ρ hρ
  have hmi := Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hm)
  have hmi' := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hm)
  have hgram : Uᵀ*covariance ρ u v*U = Mᵀ*M :=
    (covariance_rotated u v ρ A B hA hB hu hv).trans (mixing_gram ρ hρ.le).symm
  have hc : (U*M⁻¹)ᵀ * covariance ρ u v * (U*M⁻¹) = 1 := by
    calc
      _ = M⁻¹ᵀ * (Uᵀ * covariance ρ u v * U) * M⁻¹ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = (M*M⁻¹)ᵀ*(M*M⁻¹) := by rw [hgram, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmi', transpose_one, one_mul]
  let L := toEuclideanCLM (𝕜 := ℝ) (U*M⁻¹)ᵀ
  have hL : MeasurePreserving L (multivariateGaussian 0 (covariance ρ u v)) (stdGaussian _) := by
    simpa only [map_zero, hc, multivariateGaussian_zero_one, L] using
      measurePreserving_gaussian_transpose (U*M⁻¹) 0 _ hS
  have hw (ω) : rowData (fun i ω ↦ L (R i ω)) ω = W ω := by
    rw [rowData_transpose, ← Matrix.mul_assoc]
  constructor
  · have hj := (hi.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)).hasLaw_pi
      (fun i ↦ hL.fun_comp_hasLaw (hl i))
    convert hj using 1
    funext ω i
    exact congrArg (fun D : Matrix (Fin r) I ℝ ↦ toLp 2 (D i)) (hw ω).symm
  · intro ω
    change rowData R ω*U*M⁻¹*M = _
    rw [Matrix.mul_assoc _ M⁻¹, hmi, Matrix.mul_one]

/-- Reshape scalar entries so the two first columns form one Gaussian vector
and all remaining entries form the bulk. -/
private def splitIndex (r p q : ℕ) :
    (Fin r ⊕ Fin r) ⊕ (Fin r × (Fin p ⊕ Fin q)) ≃ Fin r × (Fin (p+1) ⊕ Fin (q+1)) where
  toFun := Sum.elim (Sum.elim (fun i ↦ (i,.inl 0)) (fun i ↦ (i,.inr 0)))
    (fun a ↦ (a.1,Sum.map Fin.succ Fin.succ a.2))
  invFun := fun (i,j) ↦ j.elim
    (Fin.cases (.inl (.inl i)) (fun k ↦ .inr (i,.inl k)))
    (Fin.cases (.inl (.inr i)) (fun k ↦ .inr (i,.inr k)))
  left_inv := by rintro ((i|i)|⟨i,(k|k)⟩) <;> rfl
  right_inv := by rintro ⟨i,(j|j)⟩ <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl

/-- The two columns of Gaussian innovations in the signal coordinates. -/
def innovation (W : Matrix (Fin r) I ℝ) : EuclideanSpace ℝ (Fin r ⊕ Fin r) :=
  toLp 2 (Sum.elim (fun i ↦ W i (.inl 0)) (fun i ↦ W i (.inr 0)))

/-- Noise columns remaining after removal of the two signal coordinates. -/
def bulkRows (W : Matrix (Fin r) I ℝ) : Matrix (Fin r) K ℝ :=
  W.submatrix id (Sum.map Fin.succ Fin.succ)

theorem standard_signal_bulk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Ω → Matrix (Fin r) I ℝ)
    (hW : HasLaw (fun ω i ↦ toLp 2 (W ω i)) (Measure.pi fun _ : Fin r ↦ stdGaussian _) P) :
    HasLaw (fun ω ↦ innovation (W ω)) (stdGaussian _) P ∧
      HasLaw (fun ω (a : Fin r × K) ↦ bulkRows (W ω) a.1 a.2)
        (Measure.pi fun _ ↦ gaussianReal 0 1) P ∧
      IndepFun (fun ω ↦ bulkRows (W ω)) (fun ω ↦ innovation (W ω)) P := by
  let γ := gaussianReal 0 1
  have hcoords : MeasurePreserving (ofLp : EuclideanSpace ℝ I → I → ℝ) (stdGaussian _)
      (Measure.pi fun _ ↦ γ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hflat : MeasurePreserving (MeasurableEquiv.curry (Fin r) I ℝ).symm
      (Measure.pi fun _ : Fin r ↦ Measure.pi fun _ : I ↦ γ)
      (Measure.pi fun _ : Fin r × I ↦ γ) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).symm.measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry_symm
      (fun _ : Fin r ↦ fun _ : I ↦ γ)
  let e := splitIndex r p q
  have h1 := (measurePreserving_pi _ _ (fun _ : Fin r ↦ hcoords)).fun_comp_hasLaw hW
  have h2 := hflat.fun_comp_hasLaw h1
  have h3 := (measurePreserving_piCongrLeft
    (fun _ : (Fin r ⊕ Fin r) ⊕ (Fin r × K) ↦ γ) e.symm).fun_comp_hasLaw h2
  let z := fun ω (a : Fin r ⊕ Fin r) ↦ ofLp (innovation (W ω)) a
  let b := fun ω (a : Fin r × K) ↦ bulkRows (W ω) a.1 a.2
  let νz := Measure.pi fun _ : Fin r ⊕ Fin r ↦ γ
  let νb := Measure.pi fun _ : Fin r × K ↦ γ
  have hj : HasLaw (fun ω ↦ (z ω, b ω)) (νz.prod νb) P := by
    convert (measurePreserving_sumPiEquivProdPi
      (fun _ : (Fin r ⊕ Fin r) ⊕ (Fin r × K) ↦ γ)).fun_comp_hasLaw h3 using 1
    funext ω
    apply Prod.ext
    · funext a
      cases a <;> rfl
    · funext a
      rcases a with ⟨i,(j|j)⟩ <;> rfl
  have hz := (measurePreserving_fst (μ := νz) (ν := νb)).fun_comp_hasLaw hj
  have hb := (measurePreserving_snd (μ := νz) (ν := νb)).fun_comp_hasLaw hj
  have hind : IndepFun z b P := (indepFun_iff_hasLaw_prodMk_prod hz hb).2 hj
  have hLp : MeasurePreserving (toLp 2 : (Fin r ⊕ Fin r → ℝ) → _) νz (stdGaussian _) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact ⟨hLp.fun_comp_hasLaw hz, hb, hind.symm.comp
    (show Measurable (fun a : Fin r × K → ℝ ↦ Matrix.of (fun i j ↦ a (i,j))) from
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i,j))
    hLp.measurable⟩

end Papers.arxiv_2612_50207.SphericalDesign
