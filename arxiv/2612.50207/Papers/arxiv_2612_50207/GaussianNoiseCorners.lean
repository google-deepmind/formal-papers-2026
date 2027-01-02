/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianBulkTraceConvergence
public import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic

/-! # Embedding the independent noise views in one real Gaussian orthogonal ensemble

Two disjoint off-diagonal corners of the same symmetric Gaussian matrix give
the independent rectangular arrays in the bulk pencil. The dimension used to
normalize that matrix differs from the divisor of the data Gram matrix.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix MeasureTheory ProbabilityTheory

variable {m p q : ℕ}
local notation "K" => Fin p ⊕ Fin q
local notation "S" => Fin m ⊕ Fin m
local notation "I" => S ⊕ K

/-- GOE normalization from independent standard normal entries indexed by unordered pairs.
The off-diagonal entries have variance 1/N and the diagonal entries variance 2/N. -/
noncomputable def normalizedGaussianSymmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : Sym2 ι → ℝ) : Matrix ι ι ℝ := fun i j ↦
  (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * (if i = j then Real.sqrt 2 else 1) * z s(i,j)

/-- Index of the observation block corresponding to a feature in either view. -/
def sampleCorner (i : Fin m) : K → S
  | .inl _ => .inl i
  | .inr _ => .inr i

private def noiseCornerIndex (k : Fin m × K) : Sym2 I :=
  s(Sum.inl (sampleCorner k.1 k.2), Sum.inr k.2)

private theorem noiseCornerIndex_injective :
    Function.Injective (noiseCornerIndex (m := m) (p := p) (q := q)) := by
  rintro ⟨i, a | a⟩ ⟨j, b | b⟩ heq <;>
    simp_all [noiseCornerIndex, sampleCorner]

/-- Read the two rectangular corners, undoing the GOE variance normalization. -/
noncomputable def noiseFromCorners (G : Matrix I I ℝ) : Matrix (Fin m) K ℝ :=
  fun i a ↦ Real.sqrt (Fintype.card I : ℝ) * G (.inl (sampleCorner i a)) (.inr a)

/-- Both corners, taken jointly from one normalized GOE matrix, have precisely
the independent standard Gaussian entry law used in the bulk trace theorems. -/
theorem normalizedGaussianSymmetric_noise_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Z : Sym2 I → Ω → ℝ)
    (hi : iIndepFun Z P) (hl : ∀ z, HasLaw (Z z) (gaussianReal 0 1) P) :
    HasLaw (fun ω (k : Fin m × K) ↦
      noiseFromCorners (normalizedGaussianSymmetric (fun z ↦ Z z ω)) k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P := by
  have h := (hi.precomp noiseCornerIndex_injective).hasLaw_pi
    (fun k ↦ hl (noiseCornerIndex k))
  convert h using 1
  funext ω k
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨Sum.inr k.2⟩
  have hs : Real.sqrt (Fintype.card I : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hcard : Real.sqrt ((m:ℝ)+m+(p+q)) ≠ 0 := by simpa using hs
  simp [normalizedGaussianSymmetric, noiseFromCorners, noiseCornerIndex, hcard]

/-- On the canonical product space of independent Gaussian entries indexed by
unordered pairs, the two GOE corners have the product Gaussian noise law. -/
theorem canonicalGOE_noise_law :
    HasLaw (fun (z : Sym2 I → ℝ) (k : Fin m × K) ↦
      noiseFromCorners (normalizedGaussianSymmetric z) k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  apply normalizedGaussianSymmetric_noise_law (m := m) (p := p) (q := q)
    (P := Measure.pi fun _ : Sym2 I ↦ gaussianReal 0 1) (fun a (z : Sym2 I → ℝ) ↦ z a)
  · exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  · intro a
    exact (measurePreserving_eval (fun _ : Sym2 I ↦ gaussianReal 0 1) a).hasLaw

/-- The scaled view design is the pair of GOE corners multiplied by √N/√n.
This identity permits the original divisor n to differ from the row count m. -/
theorem viewDesign_noiseFromCorners (n : ℕ) (G : Matrix I I ℝ) :
    viewDesign n (noiseFromCorners G) =
      ((Real.sqrt (Fintype.card I : ℝ)) / Real.sqrt n) •
        fromBlocks (G.submatrix (fun i : Fin m ↦ Sum.inl (.inl i))
          (fun a : Fin p ↦ Sum.inr (.inl a))) 0 0
          (G.submatrix (fun i : Fin m ↦ Sum.inl (.inr i)) (fun b : Fin q ↦ Sum.inr (.inr b))) := by
  ext (i|i) (a|b) <;>
    simp [viewDesign, noiseFromCorners, sampleCorner, Matrix.toCols₁, Matrix.toCols₂,
      submatrix, fromBlocks, smul_eq_mul, div_eq_mul_inv] <;> ring

/-- Coordinate projections onto the sample and feature blocks for one view. -/
def noiseSampleProjection (useY : Bool) : Matrix I I ℝ := diagonal fun z ↦
  match z with
  | .inl (.inl _) => if useY then 0 else 1
  | .inl (.inr _) => if useY then 1 else 0
  | .inr _ => 0

/-- Projection onto the feature coordinates of the selected view. -/
def noiseFeatureProjection (useY : Bool) : Matrix I I ℝ := diagonal fun z ↦
  match z with
  | .inl _ => 0
  | .inr (.inl _) => if useY then 0 else 1
  | .inr (.inr _) => if useY then 1 else 0

/-- Both rectangular view blocks, written in the common square matrix algebra. -/
def gaussianCornerPolynomial (G : Matrix I I ℝ) : Matrix I I ℝ :=
  noiseSampleProjection false * G * noiseFeatureProjection false +
  noiseSampleProjection true * G * noiseFeatureProjection true

theorem paddedDesign_noiseFromCorners (n : ℕ) (G : Matrix I I ℝ) :
    (fromBlocks 0 (viewDesign n (noiseFromCorners G)) 0 0 : Matrix I I ℝ) =
      (Real.sqrt (Fintype.card I : ℝ) / Real.sqrt n) • gaussianCornerPolynomial G := by
  rw [viewDesign_noiseFromCorners]
  ext i j
  rcases i with (i|i)|(a|a) <;> rcases j with (j|j)|(b|b) <;>
    simp [gaussianCornerPolynomial, noiseSampleProjection, noiseFeatureProjection,
      diagonal_mul, mul_diagonal, submatrix, fromBlocks]

/-- The shifted noise pencil padded by zero is a degree-two polynomial in
the GOE matrix, the four coordinate projections and fixed block matrices. -/
theorem paddedShiftedPencil_noiseFromCorners (n : ℕ) (G : Matrix I I ℝ) (x y t : ℝ) :
    let D := (Real.sqrt (Fintype.card I : ℝ) / Real.sqrt n) • gaussianCornerPolynomial G
    (fromBlocks 0 0 0 (bulkShiftedPencil n (noiseFromCorners G) x y t) : Matrix I I ℝ) =
      t • fromBlocks 0 0 0 (penalty p q x y) + Dᵀ * fromBlocks (observationForm m t) 0 0 0 * D := by
  intro D
  dsimp only [D]
  have hpen : bulkShiftedPencil n (noiseFromCorners G) x y t =
      t • penalty p q x y + (viewDesign n (noiseFromCorners G))ᵀ *
        observationForm m t * viewDesign n (noiseFromCorners G) :=
    pencil_design n (noiseFromCorners G) x y t
  rw [← paddedDesign_noiseFromCorners, hpen]
  simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, zero_mul, mul_zero,
    zero_add, add_zero]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [fromBlocks]

end Papers.arxiv_2612_50207.SphericalDesign
