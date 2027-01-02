/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.UnitScoreEntries
public import Papers.arxiv_2612_50207.PooledCovariance
import Mathlib.Tactic

/-! # Restoring the two coefficient block lengths in pooled score moments -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp NormedSpace
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I
local notation "X" => EuclideanSpace ℝ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "N" => Fintype.card I
local notation "design" r => viewData (observationColumns r) id
local notation "lead" dim => Fin.castLE dim (0 : Fin 2)

/-- Euclidean length of coefficient block k, the corresponding diagonal entry of D. -/
noncomputable def blockScale (w : I → ℝ) (k : Fin 2) : ℝ :=
  ![‖toLp 2 (w ∘ Sum.inl)‖, ‖toLp 2 (w ∘ Sum.inr)‖] k

theorem blockScale_nonneg (w : I → ℝ) (k : Fin 2) : 0 ≤ blockScale w k := by
  fin_cases k <;> exact norm_nonneg _

/-- Population covariance of the full pencil eigenvector with its fitted block lengths. -/
noncomputable def fittedScorePopulation (S : Matrix I I ℝ) (dim : 2 ≤ N)
    (x y : ℝ) (r : Fin n → E) : Matrix (Fin 2) (Fin 2) ℝ :=
  let w := selectedRidgeDirection x y (lead dim) (empiricalGram (design r))
  scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)

private theorem block_recover {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    ‖a‖ • ofLp (if a = 0 then 0 else normalize a) = ofLp a := by
  by_cases h : a = 0
  · simp [h]
  · rw [ite_eq_right h, ← ofLp_smul, norm_smul_normalize]

private theorem scoreMap_restore (w : I → ℝ) (k : Fin 2) :
    let u := blockScoreDirection 0 w
    scoreMap (w ∘ Sum.inl) (w ∘ Sum.inr) k =
      blockScale w k • scoreMap (ofLp u.1) (ofLp u.2) k := by
  intro u
  have h₁ := block_recover (toLp 2 (w ∘ Sum.inl))
  have h₂ := block_recover (toLp 2 (w ∘ Sum.inr))
  ext j
  fin_cases k <;> cases j with
  | inl j => first | exact (congrFun h₁ j).symm | simp [scoreMap]
  | inr j => first | exact (congrFun h₂ j).symm | simp [scoreMap]

private theorem scaled_score (w : I → ℝ) (z : E) (k : Fin 2) :
    (scoreMap (w ∘ Sum.inl) (w ∘ Sum.inr) *ᵥ ofLp z) k =
      blockScale w k * (scoreMap (ofLp (blockScoreDirection 0 w).1)
        (ofLp (blockScoreDirection 0 w).2) *ᵥ ofLp z) k := by
  change scoreMap (w ∘ Sum.inl) (w ∘ Sum.inr) k ⬝ᵥ ofLp z = _
  rw [scoreMap_restore w k, smul_dotProduct, smul_eq_mul]
  rfl

private theorem scale_smul (c : ℝ) (w : I → ℝ) (k : Fin 2) :
    blockScale (c • w) k = |c| * blockScale w k := by
  fin_cases k <;> change ‖c • toLp 2 _‖ = _ <;> rw [norm_smul] <;> rfl

private theorem rowScore_scaled (w : I → ℝ) (c : ℝ) (r : Fin n → E) (i : Fin n) (k : Fin 2) :
    (rowScore ((design r).submatrix id Sum.inl) ((design r).submatrix id Sum.inr) (c • w) i) k =
      (Real.sqrt n)⁻¹*c * (scoreMap (w ∘ Sum.inl) (w ∘ Sum.inr) *ᵥ ofLp (r i)) k := by
  rw [rowScore_eq]
  fin_cases k <;>
    simp [scoreMap, mulVec, Function.comp_def, submatrix, viewData, observationColumns,
      ← Finset.mul_sum, dotProduct, mul_left_comm, mul_assoc] <;>
    exact Or.inl (Or.inl (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))

private theorem deleted_product (dim : 2 ≤ N) (x y : ℝ) (r : Fin n → E)
    (i : Fin n) (k l : Fin 2) :
    let v := rescaledDeletedDirection dim x y (design r) i
    let a := oneDeletedScoreDirection dim x y 0 r i
    let s := rescaledDeletedScore dim x y (design r) i
    s k * s l = (n:ℝ)⁻¹ * (blockScale v k * blockScale v l *
      scoreMomentEntry a.1 a.2 k l (r i)) := by
  intro v a s
  let w := selectedRidgeDirection x y (lead dim) (leaveOneOutGram (design r) i)
  let c := (deletedLeadingCoefficient dim x y (design r) i)⁻¹
  let h := scoreMap (ofLp a.1) (ofLp a.2) *ᵥ ofLp (r i)
  have hs t : s t = (Real.sqrt n)⁻¹*c * (blockScale w t * h t) :=
    (rowScore_scaled w c r i t).trans (congrArg (fun z ↦ (Real.sqrt n)⁻¹*c*z)
      (scaled_score w (r i) t))
  have hv t : blockScale v t = |c| * blockScale w t := scale_smul c w t
  have hn : (Real.sqrt n)⁻¹^2 = (n:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hs,hs,hv,hv]
  change _ = (n:ℝ)⁻¹ * (_ * _ * (h k*h l))
  calc
    _ = (Real.sqrt n)⁻¹^2*c^2*((blockScale w k * blockScale w l)*(h k*h l)) := by ring
    _ = _ := by rw [hn, ← sq_abs c]; ring

theorem measurable_fittedScorePopulation (S : Matrix I I ℝ) (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (fittedScorePopulation (n := n) S dim x y) := by
  have hGram : Measurable (fun r : Fin n → E ↦ empiricalGram (design r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns
    fun_prop
  have hw := (measurable_selectedRidgeDirection x y (lead dim)).comp hGram
  apply Measurable.of_eval
  intro k
  apply Measurable.of_eval
  intro l
  fin_cases k <;> fin_cases l <;> simp [fittedScorePopulation, scoreCovariance, dotProduct,
    mulVec] <;> fun_prop

/-- The rowwise scaled-product formula for the held-out covariance, with divisor n.
Squaring removes the common sign from the full-metric rescaling. -/
theorem pooledScoreMoment_eq_scaled_sum (dim : 2 ≤ N) (x y : ℝ) (r : Fin n → E) (k l : Fin 2) :
    let Z := design r
    let v := rescaledDeletedDirection dim x y Z
    let a := oneDeletedScoreDirection dim x y 0 r
    pooledScoreMoment (rescaledDeletedScore dim x y Z) k l = (n:ℝ)⁻¹ * ∑ i,
      blockScale (v i) k * blockScale (v i) l * scoreMomentEntry (a i).1 (a i).2 k l (r i) := by
  intro Z v a
  simp only [pooledScoreMoment, Matrix.sum_apply, vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ deleted_product dim x y r i k l)

/-- Restoring the block lengths on the full fit restores its population score covariance. -/
theorem fittedScorePopulation_eq_scaled (S : Matrix I I ℝ) (dim : 2 ≤ N) (x y : ℝ)
    (r : Fin n → E) (k l : Fin 2) :
    let w := selectedRidgeDirection x y (lead dim) (empiricalGram (design r))
    fittedScorePopulation S dim x y r k l =
      (blockScale w k * blockScale w l) * fullUnitEntry S dim x y r k l := by
  intro w
  let T := fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₁₂ᵀ S.toBlocks₂₂
  let U := scoreMap (ofLp (blockScoreDirection 0 w).1) (ofLp (blockScoreDirection 0 w).2)
  simp only [fittedScorePopulation, fullUnitEntry, scoreCovariance_eq_congruence, Matrix.mul_assoc]
  change (scoreMap (w ∘ Sum.inl) (w ∘ Sum.inr) k) ⬝ᵥ
    (T *ᵥ scoreMap (w ∘ Sum.inl) (w ∘ Sum.inr) l) = _ * (U k ⬝ᵥ (T *ᵥ U l))
  rw [scoreMap_restore w k, scoreMap_restore w l, mulVec_smul, smul_dotProduct, dotProduct_smul]
  change blockScale w k * (blockScale w l * _) = _ * _
  ring

private theorem abs_scoreMoment_le_energy (a : X) (b : Y) (k l : Fin 2) (z : E) :
    |scoreMomentEntry a b k l z| ≤ scoreMomentEntry a b 0 0 z + scoreMomentEntry a b 1 1 z := by
  let s := scoreMap (ofLp a) (ofLp b) *ᵥ ofLp z
  change |s k*s l| ≤ s 0*s 0 + s 1*s 1
  have h (u v : ℝ) : |u*v| ≤ u*u + v*v := by
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg (u-v),sq_nonneg (u+v),sq_nonneg u,sq_nonneg v]
  fin_cases k <;> fin_cases l
  · exact (abs_of_nonneg (mul_self_nonneg _)).le.trans (le_add_of_nonneg_right (mul_self_nonneg _))
  · exact h (s 0) (s 1)
  · change |s 1*s 0| ≤ s 0*s 0 + s 1*s 1
    rw [mul_comm (s 1) (s 0)]
    exact h (s 0) (s 1)
  · exact (abs_of_nonneg (mul_self_nonneg _)).le.trans (le_add_of_nonneg_left (mul_self_nonneg _))

/-- Entrywise pooled covariance error after restoring the two coefficient scales.
The diagonal unit-score entries control the total energy in the held-out scores. -/
theorem pooledScore_scaleTransfer_le (S : Matrix I I ℝ) (dim : 2 ≤ N) (x y : ℝ) (r : Fin n → E)
    (k l : Fin 2) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hfull : ∀ t, blockScale (selectedRidgeDirection x y (lead dim)
      (empiricalGram (design r))) t ≤ B)
    (hclose : ∀ i t, |blockScale (rescaledDeletedDirection dim x y (design r) i) t -
      blockScale (selectedRidgeDirection x y (lead dim) (empiricalGram (design r))) t| ≤ ε) :
    |pooledScoreMoment (rescaledDeletedScore dim x y (design r)) k l -
        fittedScorePopulation S dim x y r k l| ≤
      ε*(2*B+ε)*(pooledUnitEntry dim x y r 0 0 + pooledUnitEntry dim x y r 1 1) +
        B^2*|pooledUnitEntry dim x y r k l - fullUnitEntry S dim x y r k l| := by
  let w := selectedRidgeDirection x y (lead dim) (empiricalGram (design r))
  let d := blockScale w
  let v (i : Fin n) := blockScale (rescaledDeletedDirection dim x y (design r) i)
  let a := oneDeletedScoreDirection dim x y 0 r
  let f (j m : Fin 2) (i : Fin n) := scoreMomentEntry (a i).1 (a i).2 j m (r i)
  let θ := fullUnitEntry S dim x y r k l
  let A := ε*(2*B+ε)
  let L := fun i ↦ (v i k*v i l-d k*d l)*f k l i
  have hA : 0 ≤ A := mul_nonneg hε (by positivity)
  have hd t : 0 ≤ d t := blockScale_nonneg _ _
  have hv i t : 0 ≤ v i t := blockScale_nonneg _ _
  have hdle t : d t ≤ B := hfull t
  have hup i t : v i t ≤ B+ε := by
    have h₁ := (abs_le.mp (hclose i t)).2
    change v i t - d t ≤ ε at h₁
    linarith only [h₁,hdle t]
  have hprod (i : Fin n) : |v i k*v i l - d k*d l| ≤ A := calc
    |v i k*v i l - d k*d l| = |(v i k-d k)*v i l + d k*(v i l-d l)| :=
      congrArg abs (by ring)
    _ ≤ |(v i k-d k)*v i l| + |d k*(v i l-d l)| := abs_add_le _ _
    _ = |v i k-d k| * v i l + d k * |v i l-d l| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hv i l),abs_of_nonneg (hd k)]
    _ ≤ ε*(B+ε) + B*ε := add_le_add
      (mul_le_mul (hclose i k) (hup i l) (hv i l) hε)
      (mul_le_mul (hfull k) (hclose i l) (abs_nonneg _) hB)
    _ = _ := by dsimp [A]; ring
  have hL (i : Fin n) : |L i| ≤ A*(f 0 0 i + f 1 1 i) := by
    change |(v i k*v i l-d k*d l)*f k l i| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hprod i) (abs_scoreMoment_le_energy _ _ _ _ _) (abs_nonneg _) hA
  have hmean : |(n:ℝ)⁻¹ * ∑ i, L i| ≤
      A*((n:ℝ)⁻¹*(∑ i, f 0 0 i) + (n:ℝ)⁻¹*(∑ i, f 1 1 i)) := calc
    _ = (n:ℝ)⁻¹ * |∑ i, L i| := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    _ ≤ (n:ℝ)⁻¹ * ∑ i, A*(f 0 0 i + f 1 1 i) := mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hL i)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
  rw [pooledScoreMoment_eq_scaled_sum,fittedScorePopulation_eq_scaled]
  change |(n:ℝ)⁻¹ * (∑ i, v i k * v i l * f k l i) - (d k*d l)*θ| ≤ _
  have heq : (n:ℝ)⁻¹ * (∑ i, v i k * v i l * f k l i) - (d k*d l)*θ =
      (n:ℝ)⁻¹ * (∑ i, L i) + (d k*d l)*((n:ℝ)⁻¹ * (∑ i, f k l i) - θ) := by
    simp only [L,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add hmean ?_)
  rw [abs_mul,abs_of_nonneg (mul_nonneg (hd _) (hd _))]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul (hfull k) (hfull l) (hd _) hB).trans_eq (sq B).symm) (abs_nonneg _)

end Papers.arxiv_2612_50207
