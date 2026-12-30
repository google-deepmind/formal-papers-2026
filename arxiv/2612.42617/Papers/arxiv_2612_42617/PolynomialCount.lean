/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.EffectiveDimension
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Threshold counts for finite polynomial spectra -/

@[expose] public section

namespace Papers.arxiv_2612_42617

variable {p : ℕ} {d : Fin p → ℝ} {a L U t : ℝ}

/-- A polynomial envelope in the specified indexing of the clean spectrum.
The first eigenvalue has rank index one. -/
def HasPolynomialSpectrum (d : Fin p → ℝ) (a L U : ℝ) : Prop :=
  ∀ i, L * ((i.val+1 : ℕ) : ℝ)^(-a) ≤ d i ∧ d i ≤ U * ((i.val+1 : ℕ) : ℝ)^(-a)

private theorem polynomial_index_iff {j C : ℝ} (hj : 0 < j) (hC : 0 ≤ C)
    (ha : 0 < a) (ht : 0 < t) :
    t ≤ C*j^(-a) ↔ j ≤ (C/t)^a⁻¹ := by
  rw [Real.rpow_neg hj.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hj _),
    Real.le_rpow_inv_iff_of_pos hj.le (div_nonneg hC ht.le) ha, le_div_iff₀ ht, mul_comm t]

/-- The lower envelope guarantees all ranks up to its floor, capped at p. -/
theorem polynomial_count_floor_lower (hs : HasPolynomialSpectrum d a L U)
    (ha : 0 < a) (hL : 0 ≤ L) (ht : 0 < t) :
    min p ⌊(L/t)^a⁻¹⌋₊ ≤ eigenvalueCountAt d t := by
  let k := min p ⌊(L/t)^a⁻¹⌋₊
  have hkp : k ≤ p := min_le_left ..
  let active := (Finset.univ.filter fun i => t ≤ d i).map Fin.valEmbedding
  have hsub : Finset.range k ⊆ active := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    let i : Fin p := ⟨j, lt_of_lt_of_le hjk hkp⟩
    refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    apply le_trans _ (hs i).1
    apply (polynomial_index_iff (by positivity) hL ha ht).mpr
    have hfloor : j+1 ≤ ⌊(L/t)^a⁻¹⌋₊ := (Nat.succ_le_of_lt hjk).trans (min_le_right ..)
    exact (show ((j+1:ℕ):ℝ) ≤ ⌊(L/t)^a⁻¹⌋₊ by exact_mod_cast hfloor).trans
      (Nat.floor_le (Real.rpow_nonneg (div_nonneg hL ht.le) _))
  simpa [active, eigenvalueCountAt, k] using Finset.card_le_card hsub

/-- Every active rank index lies below the upper envelope floor. -/
theorem polynomial_count_floor_upper (hs : HasPolynomialSpectrum d a L U)
    (ha : 0 < a) (hU : 0 < U) (ht : 0 < t) :
    eigenvalueCountAt d t ≤ min p ⌊(U/t)^a⁻¹⌋₊ := by
  apply le_min
  · simpa [eigenvalueCountAt] using Finset.card_filter_le Finset.univ (fun i => t ≤ d i)
  · let active := (Finset.univ.filter fun i => t ≤ d i).map Fin.valEmbedding
    have hsub : active ⊆ Finset.range ⌊(U/t)^a⁻¹⌋₊ := by
      rintro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      have hle := (polynomial_index_iff (by positivity) hU.le ha ht).mp
        ((Finset.mem_filter.mp hi).2.trans (hs i).2)
      exact Finset.mem_range.mpr (Nat.lt_of_succ_le (Nat.le_floor hle))
    simpa [active, eigenvalueCountAt] using Finset.card_le_card hsub

theorem polynomial_count_upper (hs : HasPolynomialSpectrum d a L U)
    (ha : 0 < a) (hU : 0 < U) (ht : 0 < t) :
    (eigenvalueCountAt d t : ℝ) ≤ min (p : ℝ) ((U/t)^a⁻¹) := by
  have h := polynomial_count_floor_upper hs ha hU ht
  exact le_min (by exact_mod_cast h.trans (min_le_left ..))
    ((show (eigenvalueCountAt d t : ℝ) ≤ ⌊(U/t)^a⁻¹⌋₊ by
        exact_mod_cast h.trans (min_le_right ..)).trans (Nat.floor_le (by positivity)))

theorem polynomial_count_lower (hs : HasPolynomialSpectrum d a L U)
    (ha : 0 < a) (ht : 0 < t) (htL : t ≤ L) :
    min (p : ℝ) ((L/t)^a⁻¹) / 2 ≤ (eigenvalueCountAt d t : ℝ) := by
  have hL := ht.trans_le htL
  have hone : 1 ≤ (L/t)^a⁻¹ := Real.one_le_rpow ((one_le_div ht).mpr htL) (inv_nonneg.mpr ha.le)
  have h := polynomial_count_floor_lower hs ha hL.le ht
  have hr : min (p : ℝ) (⌊(L/t)^a⁻¹⌋₊ : ℝ) ≤ eigenvalueCountAt d t := by exact_mod_cast h
  apply le_trans _ hr
  exact le_min (by linarith [min_le_left (p:ℝ) ((L/t)^a⁻¹), Nat.cast_nonneg (α := ℝ) p])
    ((div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans
      (Nat.div_two_lt_floor hone).le)

theorem polynomial_classCount_upper {S : Set (Fin p → ℝ)} (hne : S.Nonempty)
    (hs : ∀ d ∈ S, HasPolynomialSpectrum d a L U) (ha : 0 < a) (hU : 0 < U) (ht : 0 < t) :
    (classEigenvalueCount S t : ℝ) ≤ min (p : ℝ) ((U/t)^a⁻¹) := by
  have hb : BddAbove ((fun d => eigenvalueCountAt d t) '' S) := by
    refine ⟨p, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact (polynomial_count_floor_upper (hs d hd) ha hU ht).trans (min_le_left ..)
  obtain ⟨d, hd, heq⟩ := Nat.sSup_mem (hne.image (fun d => eigenvalueCountAt d t)) hb
  exact (show eigenvalueCountAt d t = classEigenvalueCount S t from heq) ▸
    polynomial_count_upper (hs d hd) ha hU ht

theorem polynomial_classCount_lower {S : Set (Fin p → ℝ)} (hne : S.Nonempty)
    (hs : ∀ d ∈ S, HasPolynomialSpectrum d a L U) (ha : 0 < a) (ht : 0 < t) (htL : t ≤ L) :
    min (p : ℝ) ((L/t)^a⁻¹) / 2 ≤ (classEigenvalueCount S t : ℝ) := by
  obtain ⟨d, hd⟩ := hne
  exact (polynomial_count_lower (hs d hd) ha ht htL).trans
    (by exact_mod_cast eigenvalueCountAt_le_class hd t)

/-- Every eigenvalue is counted once the threshold is below the lower envelope
at the final rank. The closed threshold also covers equality. -/
theorem polynomial_count_saturated (hs : HasPolynomialSpectrum d a L U)
    (ha : 0 < a) (hL : 0 ≤ L) (ht : t ≤ L * (p : ℝ) ^ (-a)) :
    eigenvalueCountAt d t = p := by
  have hall (i : Fin p) : t ≤ d i := by
    apply ht.trans ((mul_le_mul_of_nonneg_left _ hL).trans (hs i).1)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast i.isLt)
      (neg_nonpos.mpr ha.le)
  simp [eigenvalueCountAt, hall]

end Papers.arxiv_2612_42617
