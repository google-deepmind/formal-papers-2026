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

/-! # Inclusive finite threshold counts for exponential spectra -/

@[expose] public section

namespace Papers.arxiv_2612_42617

variable {p : ℕ} {d : Fin p → ℝ} {η L U t : ℝ}

/-- A geometric envelope indexed from the first positive rank. The entries
within the envelope can have ties. -/
def HasExponentialSpectrum (d : Fin p → ℝ) (η L U : ℝ) : Prop :=
  ∀ i, L * Real.exp (-η * ((i.val+1 : ℕ) : ℝ)) ≤ d i ∧
    d i ≤ U * Real.exp (-η * ((i.val+1 : ℕ) : ℝ))

theorem exponential_index_iff {j C : ℝ} (hη : 0 < η) (hC : 0 < C) (ht : 0 < t) :
    t ≤ C*Real.exp (-η*j) ↔ j ≤ Real.log (C/t)/η := by
  rw [le_div_iff₀ hη, Real.le_log_iff_exp_le (div_pos hC ht), le_div_iff₀ ht,
    neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm j η,
    mul_comm (Real.exp (η*j)) t]

/-- The lower count includes the rank at equality, with the finite cap. -/
theorem exponential_count_floor_lower (hs : HasExponentialSpectrum d η L U)
    (hη : 0 < η) (hL : 0 < L) (ht : 0 < t) :
    min p ⌊Real.log (L/t)/η⌋₊ ≤ eigenvalueCountAt d t := by
  let k := min p ⌊Real.log (L/t)/η⌋₊
  have hkp : k ≤ p := min_le_left ..
  let active := (Finset.univ.filter fun i => t ≤ d i).map Fin.valEmbedding
  have hsub : Finset.range k ⊆ active := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    let i : Fin p := ⟨j, lt_of_lt_of_le hjk hkp⟩
    refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    apply le_trans _ (hs i).1
    apply (exponential_index_iff hη hL ht).mpr
    apply (Nat.le_floor_iff' (Nat.succ_ne_zero j)).mp
    exact (Nat.succ_le_of_lt hjk).trans (min_le_right ..)
  simpa [active,eigenvalueCountAt,k] using Finset.card_le_card hsub

theorem exponential_count_floor_upper (hs : HasExponentialSpectrum d η L U)
    (hη : 0 < η) (hU : 0 < U) (ht : 0 < t) :
    eigenvalueCountAt d t ≤ min p ⌊Real.log (U/t)/η⌋₊ := by
  apply le_min
  · simpa [eigenvalueCountAt] using Finset.card_filter_le Finset.univ (fun i => t ≤ d i)
  · let active := (Finset.univ.filter fun i => t ≤ d i).map Fin.valEmbedding
    have hsub : active ⊆ Finset.range ⌊Real.log (U/t)/η⌋₊ := by
      rintro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      have hle := (exponential_index_iff hη hU ht).mp ((Finset.mem_filter.mp hi).2.trans (hs i).2)
      exact Finset.mem_range.mpr (Nat.lt_of_succ_le (Nat.le_floor hle))
    simpa [active,eigenvalueCountAt] using Finset.card_le_card hsub

theorem exponential_count_lower (hs : HasExponentialSpectrum d η L U)
    (hη : 0 < η) (hL : 0 < L) (ht : 0 < t) (hone : 1 ≤ Real.log (L / t) / η) :
    min (p : ℝ) (Real.log (L/t)/η)/2 ≤ eigenvalueCountAt d t := by
  have hr : min (p:ℝ) (⌊Real.log (L/t)/η⌋₊:ℝ) ≤ eigenvalueCountAt d t := by
    exact_mod_cast exponential_count_floor_lower hs hη hL ht
  refine le_trans (le_min ?_ ?_) hr
  · linarith [min_le_left (p:ℝ) (Real.log (L/t)/η), Nat.cast_nonneg (α:=ℝ) p]
  · exact (div_le_div_of_nonneg_right (min_le_right _ _)
      (by norm_num)).trans (Nat.div_two_lt_floor hone).le

theorem exponential_count_upper (hs : HasExponentialSpectrum d η L U)
    (hη : 0 < η) (hU : 0 < U) (ht : 0 < t) (htU : t ≤ U) :
    (eigenvalueCountAt d t : ℝ) ≤ min (p:ℝ) (Real.log (U/t)/η) := by
  have h := exponential_count_floor_upper hs hη hU ht
  refine le_min (by exact_mod_cast h.trans (min_le_left ..)) ?_
  exact (show (eigenvalueCountAt d t:ℝ) ≤ ⌊Real.log (U/t)/η⌋₊ by
    exact_mod_cast h.trans (min_le_right ..)).trans
    (Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div ht).mpr htU)) hη.le))

theorem exponential_classCount_upper {S : Set (Fin p → ℝ)} (hne : S.Nonempty)
    (hs : ∀ d ∈ S, HasExponentialSpectrum d η L U) (hη : 0 < η) (hU : 0 < U)
    (ht : 0 < t) (htU : t ≤ U) :
    (classEigenvalueCount S t : ℝ) ≤ min (p:ℝ) (Real.log (U/t)/η) := by
  have hb : BddAbove ((fun d => eigenvalueCountAt d t) '' S) := by
    refine ⟨p, ?_⟩
    rintro _ ⟨d,hd,rfl⟩
    exact (exponential_count_floor_upper (hs d hd) hη hU ht).trans (min_le_left ..)
  obtain ⟨d,hd,h⟩ := Nat.sSup_mem (hne.image (fun d => eigenvalueCountAt d t)) hb
  exact (show eigenvalueCountAt d t = classEigenvalueCount S t from h) ▸
    exponential_count_upper (hs d hd) hη hU ht htU

theorem exponential_classCount_lower {S : Set (Fin p → ℝ)} (hne : S.Nonempty)
    (hs : ∀ d ∈ S, HasExponentialSpectrum d η L U) (hη : 0 < η) (hL : 0 < L)
    (ht : 0 < t) (hone : 1 ≤ Real.log (L / t) / η) :
    min (p:ℝ) (Real.log (L/t)/η)/2 ≤ (classEigenvalueCount S t : ℝ) := by
  obtain ⟨d,hd⟩ := hne
  exact (exponential_count_lower (hs d hd) hη hL ht hone).trans
    (by exact_mod_cast eigenvalueCountAt_le_class hd t)

end Papers.arxiv_2612_42617
