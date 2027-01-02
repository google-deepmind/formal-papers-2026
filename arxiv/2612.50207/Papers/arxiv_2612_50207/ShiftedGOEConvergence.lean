/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GOEPolynomialConvergence
public import Papers.arxiv_2612_50207.GaussianShiftedPolynomial
public import Papers.arxiv_2612_50207.GaussianPolynomialMomentTransfer
import Mathlib.Tactic

/-! # Strong convergence of the seven deterministic blocks and their GOE matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

private theorem complexNoiseBlock_selfAdjoint {a : NoiseBlock ℝ} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (complexNoiseBlock a) := by
  obtain ⟨B, u, v⟩ := a
  have hB : star B = B := congrArg Prod.fst ha.star_eq
  change star (complexNoiseBlock (B, u, v)) = _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i j
    simpa [complexNoiseBlock, Matrix.star_apply] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ ((M i j : ℝ) : ℂ)) hB
  · simp [complexNoiseBlock]
  · simp [complexNoiseBlock]

/-- For fixed aspect ratios, penalties, and shift, the normalized traces and
operator norms of every real polynomial in the shifted deterministic tuple
and its GOE matrix converge to those of one common tracial model. -/
theorem FanSunWangGOEPolynomialConvergence.shiftedTuple
    (h : FanSunWangGOEPolynomialConvergence) {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (p q : ℕ → ℕ) (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (x y s : ℝ) :
    ∃ T : GOETracialModel ShiftedBlockLetter, ∀ P : FreeAlgebra ℝ (Option ShiftedBlockLetter),
      let μ (n : ℕ) := goeNoiseMeasure n (p n) (q n)
      let A (n : ℕ) (z : GOENoiseCoordinates n (p n) (q n)) :=
        FreeAlgebra.lift ℝ (shiftedGOETuple n (normalizedGaussianSymmetric z) x y s) P
      let B := FreeAlgebra.lift ℝ T.letter P
      TendsToZeroInProbability μ (fun n z ↦ (A n z).trace /
        (Fintype.card (NoiseBlockIndex n (p n) (q n)) : ℝ) - (T.trace B).re) ∧
      TendsToZeroInProbability μ (fun n z ↦ ‖A n z‖ - ‖B‖) := by
  let I (n : ℕ) := NoiseBlockIndex n (p n) (q n)
  let r (n : ℕ) := Real.sqrt (Fintype.card (I n) : ℝ) / Real.sqrt n
  let a (n : ℕ) := shiftedBlockCoefficient x y s (r n)
  let b (i : ShiftedBlockLetter) := complexNoiseBlock (shiftedBlockCoefficient x y s
    (Real.sqrt (2+g+k)) i)
  let D (n : ℕ) (i : ShiftedBlockLetter) := noiseBlockMatrix n (p n) (q n) (a n i)
  have hI : Tendsto (fun n ↦ Fintype.card (I n)) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro n
    simp only [I, NoiseBlockIndex, Fintype.card_sum, Fintype.card_fin, id_eq]
    omega
  have hr : Tendsto r atTop (𝓝 (Real.sqrt (2+g+k))) := by
    simpa only [r, I, NoiseBlockIndex, Fintype.card_sum, Fintype.card_fin, Nat.cast_add,
      show bulkRowCount false = id from rfl, id_eq] using noiseCornerScale_tendsto p q hp hq false
  have ha (i : ShiftedBlockLetter) :
      Tendsto (fun n ↦ complexNoiseBlock (a n i)) atTop (𝓝 (b i)) :=
    complexNoiseBlock_continuous.continuousAt.tendsto.comp (shiftedBlockCoefficient_tendsto x y s hr i)
  have hD (n : ℕ) (i : ShiftedBlockLetter) : (D n i).IsHermitian := by
    change star (noiseBlockMatrix n (p n) (q n) (a n i)) = _
    rw [← noiseBlockMatrix_star, (shiftedBlockCoefficient_selfAdjoint x y s (r n) i).star_eq]
  have hb (i : ShiftedBlockLetter) : IsSelfAdjoint (b i) :=
    complexNoiseBlock_selfAdjoint (shiftedBlockCoefficient_selfAdjoint x y s _ i)
  obtain ⟨T, hT⟩ := h ShiftedBlockLetter I hI D b g k hg hk hD hb (by
    intro P
    have hc : Tendsto (fun n ↦ FreeAlgebra.lift ℂ (fun i ↦ complexNoiseBlock (a n i)) P)
        atTop (𝓝 (FreeAlgebra.lift ℂ b P)) := by
      induction P using FreeAlgebra.induction with
      | grade0 r => simp
      | grade1 i => simpa using ha i
      | mul u v hu hv => simpa only [map_mul] using hu.mul hv
      | add u v hu hv => simpa only [map_add] using hu.add hv
    have hm : Tendsto (fun n : ℕ ↦ (n : ℝ)/n) atTop (𝓝 1) :=
      bulkRowCount_div_tendsto_one false
    simpa only [D, complexNoiseBlock_matrix, noiseBlockMatrix_polynomial, I, NoiseBlockIndex,
      Fintype.card_sum, Fintype.card_fin, Nat.cast_add, id_eq] using
      noiseBlockMatrix_strong_convergence id p q hg hk hm hp hq hc)
  refine ⟨T, fun P ↦ ?_⟩
  have htuple (n : ℕ) (z : GOENoiseCoordinates n (p n) (q n)) :
      jointGOEGenerator (D n) z = shiftedGOETuple n (normalizedGaussianSymmetric z) x y s := by
    funext i
    cases i <;> rfl
  simpa only [htuple] using hT P

end Papers.arxiv_2612_50207.SphericalDesign
