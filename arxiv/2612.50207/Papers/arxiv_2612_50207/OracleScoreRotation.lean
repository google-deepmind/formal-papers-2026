/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleScoreRotationPencil
public import Papers.arxiv_2612_50207.OracleScoreIdentity
public import Papers.arxiv_2612_50207.OracleRidgeScaling
public import Papers.arxiv_2612_50207.SphericalPosteriorRotation
import Mathlib.Tactic

/-! # Within-view rotations of the oracle gap and population squared correlation -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp SphericalDesign

variable {n p q : ℕ}
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)
local notation "I" => X ⊕ Y
local notation "D" => SphericalSample n p q
local notation "pen[" a "," n "," ρ "]" => oracleRidgePenalty (((a+1 : ℕ) : ℝ)/(n : ℕ)) ρ
local notation "G[" d "]" => empiricalGram (fun i ↦ WithLp.ofLp (d i))
local notation "rot[" A "," B "]" => toEuclideanCLM (𝕜 := ℝ) (frame A B)ᵀ

theorem analyzed_gram_rotate (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (d : D) (c : Bool) :
    G[sphericalAnalysisSample c (fun i ↦ rot[A,B] (d i))] =
      (frame A B)ᵀ * G[sphericalAnalysisSample c d] * frame A B := by
  let U := frame A B
  let L := rot[A,B]
  let Z : Matrix (Fin n) I ℝ := fun i ↦ (sphericalAnalysisSample c d i).ofLp
  let V : Matrix (Fin n) I ℝ := fun i ↦ (sphericalAnalysisSample c (fun i ↦ L (d i)) i).ofLp
  have hV : V = Z * U := by
    cases c with
    | false =>
      simp only [V, Z, sphericalAnalysisSample_false]
      ext i j
      exact congrFun (mulVec_transpose U (d i).ofLp) j
    | true =>
      change sampleCenter n * rowData (fun i (z : D) ↦ L (z i)) d =
        (sampleCenter n * rowData (fun i (z : D) ↦ z i) d) * U
      rw [rowData_transpose U (fun i (z : D) ↦ z i) d, Matrix.mul_assoc]
  change empiricalGram V = Uᵀ * empiricalGram Z * U
  rw [hV]
  simp only [empiricalGram, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Separate orthogonal changes of coordinates preserve the two leading oracle roots' gap
for the analyzed sample, under either convention for the mean. -/
theorem sphericalOracleFitGap_rotate (ρ : ℝ) (A : Matrix X X ℝ) (B : Matrix Y Y ℝ)
    (hA : Aᵀ*A = 1) (hB : Bᵀ*B = 1) (d : D) (c : Bool)
    (hx : 0 < pen[p,n,ρ]) (hy : 0 < pen[q,n,ρ]) :
    sphericalOracleFitGap n p q ρ (sphericalAnalysisSample c (fun i ↦ rot[A,B] (d i))) =
      sphericalOracleFitGap n p q ρ (sphericalAnalysisSample c d) := by
  let dim : 2 ≤ Fintype.card I := by simp; omega
  have h := (ridge_roots_direction_orthogonal G[sphericalAnalysisSample c d]
    (empiricalGram_posSemidef _) A B hA hB dim hx hy).1
  unfold sphericalOracleFitGap leadingRidgeGap
  rw [analyzed_gram_rotate]
  exact congrArg₂ (· - ·) (h _) (h _)

theorem two_score_dots {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : Aᵀ*A = 1)
    (a b u v : Fin k → ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) (hu : Aᵀ *ᵥ u = v)
    (ha : A *ᵥ b = s • a) :
    b ⬝ᵥ v = s * (a ⬝ᵥ u) ∧ b ⬝ᵥ b = a ⬝ᵥ a := by
  constructor
  · rw [← hu,dotProduct_transpose_mulVec,ha,dotProduct_smul,smul_eq_mul,dotProduct_comm u a]
  · have hn := dotProduct_transpose_mulVec A b (A *ᵥ b)
    rw [mulVec_mulVec,hA,one_mulVec,ha] at hn
    rcases hs with rfl | rfl <;> simpa using hn

theorem spherical_score_ratio {j k : ℕ} (ρ : ℝ) (a u : Fin j → ℝ) (b v : Fin k → ℝ) :
    scoreCorrSq 1 (ρ • vecMulVec u v) 1 a b =
      (ρ * ((a ⬝ᵥ u) * (b ⬝ᵥ v)))^2 / ((a ⬝ᵥ a)*(b ⬝ᵥ b)) := by
  rw [dotProduct_comm b v]
  simp only [scoreCorrSq,one_mulVec,smul_mulVec,vecMulVec_mulVec,dotProduct_smul]
  rfl

/-- At a simple leading root the selected ridge fit has the same fresh-score squared
correlation after rotating the data and the true directions in the same coordinates. -/
theorem sphericalOracleFreshScoreSquaredCorrelation_rotate (ρ : ℝ) (A : Matrix X X ℝ)
    (B : Matrix Y Y ℝ) (hA : Aᵀ*A = 1) (hB : Bᵀ*B = 1) (d : D) (c : Bool)
    (θ θ' : SphericalParameters p q) (hu : Aᵀ *ᵥ θ.1.val.ofLp = θ'.1.val.ofLp)
    (hv : Bᵀ *ᵥ θ.2.val.ofLp = θ'.2.val.ofLp)
    (hx : 0 < pen[p,n,ρ]) (hy : 0 < pen[q,n,ρ])
    (hg : 0 < sphericalOracleFitGap n p q ρ (sphericalAnalysisSample c d)) :
    sphericalOracleFreshScoreSquaredCorrelation n p q ρ
      (sphericalAnalysisSample c (fun i ↦ rot[A,B] (d i))) θ' =
      sphericalOracleFreshScoreSquaredCorrelation n p q ρ (sphericalAnalysisSample c d) θ := by
  let z := sphericalAnalysisSample c d
  let z' := sphericalAnalysisSample c (fun i ↦ rot[A,B] (d i))
  let w := sphericalOracleDirection n p q ρ z
  let w' := sphericalOracleDirection n p q ρ z'
  let dim : 2 ≤ Fintype.card I := by simp; omega
  obtain ⟨s,hs,hw⟩ := (ridge_roots_direction_orthogonal G[z] (empiricalGram_posSemidef _)
    A B hA hB dim hx hy).2 hg
  have he : frame A B *ᵥ w' = s • w := by
    change frame A B *ᵥ selectedRidgeDirection _ _ _ G[z'] = _
    rw [show G[z'] = (frame A B)ᵀ * G[z] * frame A B from analyzed_gram_rotate _ _ _ _]
    exact hw
  simp only [frame,fromBlocks_mulVec,zero_mulVec,zero_add,add_zero] at he
  have hX : A *ᵥ (w' ∘ Sum.inl) = s • (w ∘ Sum.inl) :=
    funext (fun i ↦ congrFun he (Sum.inl i))
  have hY : B *ᵥ (w' ∘ Sum.inr) = s • (w ∘ Sum.inr) :=
    funext (fun i ↦ congrFun he (Sum.inr i))
  obtain ⟨hxu,hxx⟩ := two_score_dots A hA _ _ _ _ s hs hu hX
  obtain ⟨hyv,hyy⟩ := two_score_dots B hB _ _ _ _ s hs hv hY
  change scoreCorrSq 1 (ρ • vecMulVec _ _) 1 (w' ∘ Sum.inl) (w' ∘ Sum.inr) =
    scoreCorrSq 1 (ρ • vecMulVec _ _) 1 (w ∘ Sum.inl) (w ∘ Sum.inr)
  simp only [spherical_score_ratio,hxu,hyv,hxx,hyy]
  rcases hs with rfl | rfl <;> simp

end Papers.arxiv_2612_50207
