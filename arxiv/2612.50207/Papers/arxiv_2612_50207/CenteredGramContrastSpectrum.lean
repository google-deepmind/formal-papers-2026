/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteringContrast
public import Papers.arxiv_2612_50207.RidgeHatSpectrumMap
public import Papers.arxiv_2612_50207.HermitianEigenvalueIncrement
import Mathlib.Tactic

/-! # Gram eigenvalues after sample centering -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Polynomial

/-- With a common divisor on both sides, the centered row Gram matrix has the eigenvalues
of the contrast row Gram matrix together with one more zero. This includes all multiplicities. -/
theorem centeredRowGramSpectrum_multiset {m q : ℕ} (n : ℕ)
    (O : Matrix (Fin (m+1)) (Fin m) ℝ) (hO : IsCenteringContrast O)
    (Y : Matrix (Fin (m+1)) (Fin q) ℝ) :
    Finset.univ.val.map (rowGramSpectrum n (sampleCenter (m+1) * Y)) =
      0 ::ₘ Finset.univ.val.map (rowGramSpectrum n (Oᵀ * Y)) := by
  classical
  let Z := Oᵀ * Y
  let B := (n : ℝ)⁻¹ • (Z * Zᵀ)
  have hY : sampleCenter (m+1) * Y = O * Z := by rw [← hO.2, Matrix.mul_assoc]
  have he : (n : ℝ)⁻¹ • ((sampleCenter (m+1) * Y) * (sampleCenter (m+1) * Y)ᵀ) =
      O * B * Oᵀ := by
    rw [hY]
    simp only [B, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hc : (O * B * Oᵀ).charpoly = X * B.charpoly := by
    simpa only [Fintype.card_fin, Nat.add_sub_cancel_left, pow_one, ← Matrix.mul_assoc Oᵀ,
      hO.1, one_mul] using charpoly_mul_comm_of_le (O * B) Oᵀ (by simp)
  have hbig := (rowGram_posSemidef n (sampleCenter (m+1) * Y)).isHermitian.roots_charpoly_eq_eigenvalues
  have hsmall := (rowGram_posSemidef n Z).isHermitian.roots_charpoly_eq_eigenvalues
  change B.charpoly.roots = _ at hsmall
  conv_lhs at hbig =>
    rw [he, hc, roots_mul (mul_ne_zero X_ne_zero B.charpoly_monic.ne_zero), roots_X, hsmall]
  simpa only [rowGramSpectrum, RCLike.ofReal_real_eq_id, Function.id_comp,
    Multiset.singleton_add, Z] using hbig.symm

/-- The sum of a test function over the centered Gram eigenvalues includes one term at zero,
with the same divisor for the original data and the contrast coordinates. -/
theorem centeredRowGramSpectrum_sum {m q : ℕ} (n : ℕ)
    (O : Matrix (Fin (m+1)) (Fin m) ℝ) (hO : IsCenteringContrast O)
    (Y : Matrix (Fin (m+1)) (Fin q) ℝ) (f : ℝ → ℝ) :
    (∑ i, f (rowGramSpectrum n (sampleCenter (m+1) * Y) i)) =
      f 0 + ∑ j, f (rowGramSpectrum n (Oᵀ * Y) j) := by
  classical
  have he := congrArg (fun s : Multiset ℝ ↦ (s.map f).sum)
    (centeredRowGramSpectrum_multiset n O hO Y)
  simpa only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, Function.comp_def,
    Finset.sum] using he

/-- Centering and taking orthonormal contrasts give the same largest Gram eigenvalue when
there is at least one contrast. -/
theorem centeredRowGramSpectrum_iSup {m q : ℕ} (hm : 0 < m) (n : ℕ)
    (O : Matrix (Fin (m+1)) (Fin m) ℝ) (hO : IsCenteringContrast O)
    (Y : Matrix (Fin (m+1)) (Fin q) ℝ) :
    (⨆ i, rowGramSpectrum n (sampleCenter (m+1) * Y) i) =
      ⨆ j, rowGramSpectrum n (Oᵀ * Y) j := by
  classical
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let a := rowGramSpectrum n (sampleCenter (m+1) * Y)
  let b := rowGramSpectrum n (Oᵀ * Y)
  have he : ∀ x, (∃ i, a i = x) ↔ x = 0 ∨ ∃ j, b j = x := by
    intro x
    have h := congrArg (fun s : Multiset ℝ ↦ x ∈ s) (centeredRowGramSpectrum_multiset n O hO Y)
    simpa only [Multiset.mem_cons, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      true_and, a, b] using Iff.of_eq h
  change (⨆ i, a i) = ⨆ j, b j
  apply le_antisymm
  · apply ciSup_le
    intro i
    obtain hi | ⟨j, hj⟩ := (he (a i)).mp ⟨i, rfl⟩
    · rw [hi]
      exact ((rowGram_posSemidef n (Oᵀ * Y)).eigenvalues_nonneg ⟨0, hm⟩).trans
        (le_ciSup (Set.finite_range b).bddAbove ⟨0, hm⟩)
    · rw [← hj]
      exact le_ciSup (Set.finite_range b).bddAbove j
  · apply ciSup_le
    intro j
    obtain ⟨i, hi⟩ := (he (b j)).mpr (Or.inr ⟨j, rfl⟩)
    rw [← hi]
    exact le_ciSup (Set.finite_range a).bddAbove i

/-- Changing only the divisor rescales every Gram eigenvalue by the same factor, including
all zero eigenvalues. In particular one can apply this with divisors m and m+1 for contrasts. -/
theorem rowGramSpectrum_change_divisor {r q m : ℕ} (hm : 0 < m) (n : ℕ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (i : Fin r) :
    rowGramSpectrum n Y i = ((m : ℝ) / n) * rowGramSpectrum m Y i := by
  classical
  let c := (m : ℝ) / n
  have hc : 0 ≤ c := by positivity
  let A := (m : ℝ)⁻¹ • (Y * Yᵀ)
  let B := (n : ℝ)⁻¹ • (Y * Yᵀ)
  have he : B = c • A := by
    dsimp only [B, c, A]
    rw [smul_smul]
    congr 1
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]
  obtain ⟨F, hF⟩ := exists_ordered_ordinary_basis (rowGram_posSemidef m Y).isHermitian
  obtain ⟨Q, hQ⟩ := exists_ordered_ordinary_basis (rowGram_posSemidef n Y).isHermitian
  have heig k : B *ᵥ F.basis k = (c * F.root k) • (1 *ᵥ F.basis k) := by
    rw [he, smul_mulVec, ← smul_smul, ← F.eigen k]
  let D : OrderedPencilBasis B 1 :=
    ⟨F.metric_pos, F.basis, fun k ↦ c * F.root k,
      fun _ _ h ↦ mul_le_mul_of_nonneg_left (F.decreasing h) hc, F.orth, heig⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
  change (rowGram_posSemidef n Y).isHermitian.eigenvalues₀ (e.symm i) =
    c * (rowGram_posSemidef m Y).isHermitian.eigenvalues₀ (e.symm i)
  rw [← hQ, Q.root_eq D, ← hF]

end Papers.arxiv_2612_50207
