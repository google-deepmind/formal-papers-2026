/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgePencilScaling
import Mathlib.Tactic

/-! # Separating a repeated leading root by scaling one coordinate -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "B(" S "," x "," y ")" => ridgeMatrix (Matrix.toBlocks₁₁ S) (Matrix.toBlocks₂₂ S) x y

/-- Multiply the selected coordinate by a scalar, fixing the other coordinates. -/
noncomputable def oracleCoordinateScale {ι : Type*} [DecidableEq ι]
    (j : ι) (s : ℝ) : Matrix ι ι ℝ := diagonal (fun i ↦ if i = j then s else 1)

/-- A positive repeated leading root at which the selected direction uses coordinate j. -/
def OracleCoordinateTie (S : M) (x y : ℝ) (j : I) (dim : 2 ≤ Fintype.card I) : Prop :=
  let k := (0 : Fin 2).castLE dim
  0 < selectedRidgeRoot x y k S ∧
    selectedRidgeRoot x y ((1 : Fin 2).castLE dim) S = selectedRidgeRoot x y k S ∧
    selectedRidgeDirection x y k S j ≠ 0

private theorem top_bounds {C B : M} (F : OrderedPencilBasis C B)
    (dim : 2 ≤ Fintype.card I) (v : I → ℝ) :
    v ⬝ᵥ (C *ᵥ v) ≤ F.root ((0 : Fin 2).castLE dim) * (v ⬝ᵥ (B *ᵥ v)) := by
  classical
  let c := F.basis.repr v
  let w := ∑ j, c j • F.basis j
  have hw : w = v := F.basis.sum_repr v
  rw [← hw]
  have hB : w ⬝ᵥ (B *ᵥ w) = ∑ j, (c j)^2 := by
    simp [w, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, F.orth, mul_ite, sq]
  have hC : w ⬝ᵥ (C *ᵥ w) = ∑ j, F.root j * (c j)^2 := by
    simp [w, mulVec_sum, mulVec_smul, F.eigen, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, F.orth, sq, mul_comm, mul_left_comm]
  rw [hB, hC, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (F.decreasing (show (0 : Fin 2).castLE dim ≤ j from Nat.zero_le _)) (sq_nonneg _)

private theorem zero_coordinate_top {C B : M} (F : OrderedPencilBasis C B)
    (dim : 2 ≤ Fintype.card I) (j : I)
    (he : F.root ((1 : Fin 2).castLE dim) = F.root ((0 : Fin 2).castLE dim))
    (ha : F.basis ((0 : Fin 2).castLE dim) j ≠ 0) :
    ∃ w : I → ℝ, w ≠ 0 ∧ w j = 0 ∧ C *ᵥ w = F.root ((0 : Fin 2).castLE dim) • (B *ᵥ w) := by
  let i := (0 : Fin 2).castLE dim
  let k := (1 : Fin 2).castLE dim
  let a := F.basis i
  let b := F.basis k
  let w := a j • b - b j • a
  have hik : i ≠ k := by intro h; have := congrArg Fin.val h; simp [i,k] at this
  have haw : a j ≠ 0 := ha
  refine ⟨w, ?_, by simp [w, Pi.sub_apply, Pi.smul_apply, mul_comm], ?_⟩
  · intro hz
    have hb : b ⬝ᵥ (B *ᵥ w) = a j := by
      simp [w, a, b, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, F.orth, hik.symm]
    rw [hz, mulVec_zero, dotProduct_zero] at hb
    exact haw hb.symm
  · change C *ᵥ (a j • F.basis k - b j • F.basis i) = F.root i • _
    dsimp only [w]
    rw [mulVec_sub, mulVec_smul, mulVec_smul, F.eigen, F.eigen, he,
      mulVec_sub, mulVec_smul, mulVec_smul, smul_sub]
    funext h
    simp only [a,b,i,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring

private theorem scaled_forms (S : M) (j : I) (r x y : ℝ) (v : I → ℝ) :
    let D := oracleCoordinateScale j r
    let T := Dᵀ * S * D
    let w := D *ᵥ v
    v ⬝ᵥ (ridgeCrossMatrix T *ᵥ v) = w ⬝ᵥ (ridgeCrossMatrix S *ᵥ w) ∧
      v ⬝ᵥ (B(T,x,y) *ᵥ v) = w ⬝ᵥ (B(S,x,y) *ᵥ w) +
        (Sum.elim (fun _ ↦ x) (fun _ ↦ y) j) * (1-r^2) * (v j)^2 := by
  intro D T w
  let l := Sum.elim (fun _ : Fin p ↦ x) (fun _ : Fin q ↦ y)
  let P : M := diagonal l
  have bform (A : M) : B(A,x,y) = A - ridgeCrossMatrix A + P := by
    ext (i|i) (k|k) <;>
      simp [ridgeMatrix, ridgeCrossMatrix, toBlocks₁₁,toBlocks₂₂,toBlocks₁₂,toBlocks₂₁,
        P,l, Matrix.one_apply, diagonal_apply, smul_eq_mul, mul_ite]
  have hc : ridgeCrossMatrix T = Dᵀ * ridgeCrossMatrix S * D := by
    ext (i|i) (k|k) <;>
      simp [T,D,ridgeCrossMatrix,oracleCoordinateScale,diagonal_mul,mul_diagonal,toBlocks₁₂,toBlocks₂₁]
  have ht (A : M) : v ⬝ᵥ ((Dᵀ * A * D) *ᵥ v) = w ⬝ᵥ (A *ᵥ w) := by
    simp only [w,mulVec_mulVec,Matrix.mul_assoc]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  have hp : P - Dᵀ * P * D = diagonal (Pi.single j (l j * (1-r^2))) := by
    ext i k
    by_cases h : i = k
    · subst k
      by_cases hi : i = j
      · subst i
        simp [P,D,oracleCoordinateScale]
        ring
      · simp [P,D,oracleCoordinateScale,hi]
    · simp [P,D,oracleCoordinateScale,h]
  have hb : B(T,x,y) = Dᵀ * B(S,x,y) * D + diagonal (Pi.single j (l j * (1-r^2))) := by
    rw [bform,bform,hc,← hp]
    dsimp only [T]
    noncomm_ring
  have hi : diagonal (Pi.single j (l j * (1-r^2))) *ᵥ v =
      Pi.single j (l j * (1-r^2) * v j) := by
    funext i
    by_cases h : i = j <;> simp [mulVec_diagonal,h]
  refine ⟨hc ▸ ht _, ?_⟩
  rw [hb, add_mulVec, dotProduct_add,ht,hi,dotProduct_single]
  dsimp only [l]
  ring

/-- Distinct positive scalings of the same feature cannot both give a positive tied leading
root whose selected coefficient in that feature is nonzero. -/
theorem oracleCoordinateTie_incompatible (S : M) (hS : S.PosSemidef) {x y s t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hst : s < t) (j : I)
    (dim : 2 ≤ Fintype.card I) :
    ¬ (OracleCoordinateTie ((oracleCoordinateScale j s)ᵀ * S * oracleCoordinateScale j s)
        x y j dim ∧
      OracleCoordinateTie ((oracleCoordinateScale j t)ᵀ * S * oracleCoordinateScale j t)
        x y j dim) := by
  let G (a : ℝ) := (oracleCoordinateScale j a)ᵀ * S * oracleCoordinateScale j a
  let r := s / t
  let D := oracleCoordinateScale j r
  let k := (0 : Fin 2).castLE dim
  let k' := (1 : Fin 2).castLE dim
  let root (a : ℝ) := selectedRidgeRoot x y k (G a)
  have ht := hs.trans hst
  have hr : 0 < r := div_pos hs ht
  have hr₁ : r < 1 := (div_lt_one ht).mpr hst
  let b := Sum.elim (fun _ : Fin p ↦ x) (fun _ : Fin q ↦ y) j * (1-r^2)
  have hb : 0 < b := by
    have h : 0 < Sum.elim (fun _ : Fin p ↦ x) (fun _ : Fin q ↦ y) j := by
      cases j <;> assumption
    exact mul_pos h (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr ((abs_of_pos hr).trans_lt hr₁)))
  have hG (a : ℝ) : (G a).PosSemidef := by
    simpa only [G, conjTranspose_eq_transpose_of_trivial] using
      hS.conjTranspose_mul_mul_same (oracleCoordinateScale j a)
  obtain ⟨F,hF,vF⟩ := selectedRidgeBasis_spec (G s) (hG s) hx hy
  obtain ⟨H,hH,vH⟩ := selectedRidgeBasis_spec (G t) (hG t) hx hy
  rintro ⟨⟨hsr,_,hsj⟩,⟨_,htt,htj⟩⟩
  change 0 < root s at hsr
  have hrs : F.root k = root s := hF k
  have hrt : H.root k = root t := hH k
  have hprod : oracleCoordinateScale j t * D = oracleCoordinateScale j s := by
    ext i h
    by_cases hih : i = h
    · subst h
      by_cases hij : i = j
      · subst i
        simp [D,oracleCoordinateScale,r]
        exact (mul_comm _ _).trans (div_mul_cancel₀ s ht.ne')
      · simp [D,oracleCoordinateScale,hij]
    · simp [D,oracleCoordinateScale,hih]
  have hg : Dᵀ * G t * D = G s := by
    dsimp only [G]
    rw [← hprod]
    simp only [transpose_mul,Matrix.mul_assoc]
  have hforms (v : I → ℝ) := scaled_forms (G t) j r x y v
  change ∀ v, v ⬝ᵥ (ridgeCrossMatrix (Dᵀ * G t * D) *ᵥ v) =
      (D *ᵥ v) ⬝ᵥ (ridgeCrossMatrix (G t) *ᵥ (D *ᵥ v)) ∧
    v ⬝ᵥ (B(Dᵀ * G t * D,x,y) *ᵥ v) =
      (D *ᵥ v) ⬝ᵥ (B(G t,x,y) *ᵥ (D *ᵥ v)) + b*(v j)^2 at hforms
  rw [hg] at hforms
  let v := F.basis k
  have hv : v j ≠ 0 := by simpa only [v, vF] using hsj
  have hpos := mul_pos hb (sq_pos_of_ne_zero hv)
  have htgt := top_bounds H dim (D *ᵥ v)
  rw [← (hforms v).1] at htgt
  have he : v ⬝ᵥ (ridgeCrossMatrix (G s) *ᵥ v) = root s * (v ⬝ᵥ (B(G s,x,y) *ᵥ v)) := by
    rw [show ridgeCrossMatrix (G s) *ᵥ v = root s • (B(G s,x,y) *ᵥ v) by
      simpa only [hrs,v] using F.eigen k, dotProduct_smul,smul_eq_mul]
  rw [he, (hforms v).2, hrt] at htgt
  have hB : 0 ≤ (D *ᵥ v) ⬝ᵥ (B(G t,x,y) *ᵥ (D *ᵥ v)) := by
    simpa only [star_trivial] using H.metric_pos.posSemidef.dotProduct_mulVec_nonneg (D *ᵥ v)
  have hlt : root s < root t := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h hB
    nlinarith only [htgt,this,mul_pos hsr hpos]
  have hrep : H.root k' = H.root k := by simpa only [hH,k',k] using htt
  have hact : H.basis k j ≠ 0 := by simpa only [vH,k] using htj
  obtain ⟨u,hu,huj,heig⟩ := zero_coordinate_top H dim j hrep hact
  have hDu : D *ᵥ u = u := by
    funext i
    by_cases hi : i = j <;> simp [D,oracleCoordinateScale,mulVec_diagonal,hi,huj]
  have hf := hforms u
  rw [hDu,huj] at hf
  have hle := top_bounds F dim u
  rw [hf.1,hf.2,heig,dotProduct_smul,smul_eq_mul, zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    hrs,hrt] at hle
  have hbu : 0 < u ⬝ᵥ (B(G t,x,y) *ᵥ u) := by
    simpa only [star_trivial] using H.metric_pos.dotProduct_mulVec_pos hu
  exact hlt.not_ge ((mul_le_mul_iff_left₀ hbu).mp hle)

end Papers.arxiv_2612_50207
