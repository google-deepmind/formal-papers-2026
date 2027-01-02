/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorCoordinateScore
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # Tangential derivatives of the quadratic log posterior in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ ι
local notation "G" => EuclideanSpace ℝ κ
local notation "A" => Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ

/-- The log density relative to the sphere priors, up to its normalizing constant. -/
noncomputable def posteriorLogTilt (S : A) (ρ : ℝ) (n : ℕ) (z : E × G) : ℝ :=
  let w := posteriorJoined z.1 z.2
  (n : ℝ) / 2 * (w ⬝ᵥ (posteriorInteractionMatrix S ρ *ᵥ w))

theorem posteriorJoined_coordinate_contDiff (j : ι ⊕ κ) :
    ContDiff ℝ 1 (fun z : E × G ↦ posteriorJoined z.1 z.2 j) := by
  cases j with
  | inl i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  | inr i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd

theorem posteriorLogTilt_contDiff (S : A) (ρ : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (posteriorLogTilt S ρ n) := by
  unfold posteriorLogTilt dotProduct Matrix.mulVec
  dsimp only
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply (posteriorJoined_coordinate_contDiff i).mul
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (posteriorJoined_coordinate_contDiff j)

private theorem quadratic_fderiv {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype I] (B : Matrix I I ℝ) (hB : B.IsHermitian) (c : ℝ)
    (W : H → I → ℝ) (x d : H) (a : I → ℝ)
    (hW : ∀ t : ℝ, W (x + t • d) = W x + t • a)
    (hd : DifferentiableAt ℝ (fun z ↦ c/2 * (W z ⬝ᵥ (B *ᵥ W z))) x) :
    fderiv ℝ (fun z ↦ c/2 * (W z ⬝ᵥ (B *ᵥ W z))) x d = c * (a ⬝ᵥ (B *ᵥ W x)) := by
  let w := W x
  have ht : Bᵀ = B := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hB
  have hsym : w ⬝ᵥ (B *ᵥ a) = a ⬝ᵥ (B *ᵥ w) := by
    simpa only [ht] using B.dotProduct_transpose_mulVec w a
  apply (hd.hasFDerivAt.hasLineDerivAt d).unique
  change HasDerivAt (fun t : ℝ ↦ c/2 * (W (x+t•d) ⬝ᵥ (B *ᵥ W (x+t•d)))) _ 0
  have hpoly : (fun t : ℝ ↦ c/2 * (W (x+t•d) ⬝ᵥ (B *ᵥ W (x+t•d)))) =
      fun t : ℝ ↦ c/2 * (w ⬝ᵥ (B *ᵥ w)) + (c * (a ⬝ᵥ (B *ᵥ w))) * t +
        (c/2 * (a ⬝ᵥ (B *ᵥ a))) * (t*t) := by
    funext t
    rw [hW]
    change c/2 * ((w + t • a) ⬝ᵥ (B *ᵥ (w + t • a))) = _
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsym]
    ring
  rw [hpoly]
  convert ((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id' (0 : ℝ)).const_mul
    (c * (a ⬝ᵥ (B *ᵥ w))))).add (((hasDerivAt_id' (0 : ℝ)).mul
      (hasDerivAt_id' (0 : ℝ))).const_mul (c/2 * (a ⬝ᵥ (B *ᵥ a)))) using 1
  simp [w]

private theorem interaction_radial_left (S : A) (ρ : ℝ) (u : E) (v : G) :
    u.ofLp ⬝ᵥ ((posteriorInteractionMatrix S ρ *ᵥ posteriorJoined u v) ∘ Sum.inl) =
      posteriorRadialX S ρ u v := by
  unfold posteriorInteractionMatrix posteriorJoined posteriorRadialX
  rw [smul_mulVec, fromBlocks_mulVec]
  change u.ofLp ⬝ᵥ ((1-ρ^2)⁻¹ • (((-(ρ^2)) • S.toBlocks₁₁) *ᵥ u.ofLp +
    (ρ • S.toBlocks₁₂) *ᵥ v.ofLp)) = _
  simp only [smul_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem interaction_radial_right (S : A) (ρ : ℝ) (u : E) (v : G) :
    v.ofLp ⬝ᵥ ((posteriorInteractionMatrix S ρ *ᵥ posteriorJoined u v) ∘ Sum.inr) =
      posteriorRadialY S ρ u v := by
  unfold posteriorInteractionMatrix posteriorJoined posteriorRadialY
  rw [smul_mulVec, fromBlocks_mulVec]
  change v.ofLp ⬝ᵥ ((1-ρ^2)⁻¹ • ((ρ • S.toBlocks₂₁) *ᵥ u.ofLp +
    ((-(ρ^2)) • S.toBlocks₂₂) *ᵥ v.ofLp)) = _
  simp only [smul_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem tangent_dot {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℝ I) (i : I) (b : I → ℝ) :
    (EuclideanSpace.single i 1 - x i • x).ofLp ⬝ᵥ b = b i - x i * (x.ofLp ⬝ᵥ b) := by
  change (Pi.single i 1 - x i • x.ofLp) ⬝ᵥ b = _
  simp [sub_dotProduct, smul_dotProduct]

/-- Projecting the derivative onto the first sphere subtracts the radial term uᵢ hₓ. -/
theorem posteriorLogTilt_tangent_left [DecidableEq ι] (S : A) (hS : S.IsHermitian) (ρ : ℝ) (n : ℕ)
    (u : E) (v : G) (i : ι) :
    fderiv ℝ (fun x ↦ posteriorLogTilt S ρ n (x,v)) u (EuclideanSpace.single i 1 - u i • u) =
      (n : ℝ) * ((posteriorInteractionMatrix S ρ *ᵥ posteriorJoined u v) (.inl i) -
        posteriorRadialX S ρ u v * u i) := by
  let d := EuclideanSpace.single i 1 - u i • u
  have hd : DifferentiableAt ℝ (fun x ↦ posteriorLogTilt S ρ n (x,v)) u :=
    ((posteriorLogTilt_contDiff S ρ n).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by decide) u
  rw [show fderiv ℝ (fun x ↦ posteriorLogTilt S ρ n (x,v)) u d = _ from
    quadratic_fderiv _ (posteriorInteractionMatrix_isHermitian S hS ρ) n
      (fun x ↦ posteriorJoined x v) u d (posteriorJoined d (0 : G))
      (fun t ↦ by ext (i|j) <;> simp [posteriorJoined]) hd]
  congr 1
  rw [dotProduct_block]
  change d.ofLp ⬝ᵥ _ + (0 : κ → ℝ) ⬝ᵥ _ = _
  rw [zero_dotProduct, add_zero, tangent_dot, interaction_radial_left, mul_comm]
  rfl

/-- The second sphere gives the same tangential score with vᵢ hᵧ. -/
theorem posteriorLogTilt_tangent_right [DecidableEq κ] (S : A) (hS : S.IsHermitian) (ρ : ℝ) (n : ℕ)
    (u : E) (v : G) (i : κ) :
    fderiv ℝ (fun y ↦ posteriorLogTilt S ρ n (u,y)) v (EuclideanSpace.single i 1 - v i • v) =
      (n : ℝ) * ((posteriorInteractionMatrix S ρ *ᵥ posteriorJoined u v) (.inr i) -
        posteriorRadialY S ρ u v * v i) := by
  let d := EuclideanSpace.single i 1 - v i • v
  have hd : DifferentiableAt ℝ (fun y ↦ posteriorLogTilt S ρ n (u,y)) v :=
    ((posteriorLogTilt_contDiff S ρ n).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by decide) v
  rw [show fderiv ℝ (fun y ↦ posteriorLogTilt S ρ n (u,y)) v d = _ from
    quadratic_fderiv _ (posteriorInteractionMatrix_isHermitian S hS ρ) n
      (fun y ↦ posteriorJoined u y) v d (posteriorJoined (0 : E) d)
      (fun t ↦ by ext (i|j) <;> simp [posteriorJoined]) hd]
  congr 1
  rw [dotProduct_block]
  change (0 : ι → ℝ) ⬝ᵥ _ + d.ofLp ⬝ᵥ _ = _
  rw [zero_dotProduct, zero_add, tangent_dot, interaction_radial_right, mul_comm]
  rfl

end Papers.arxiv_2612_50207
