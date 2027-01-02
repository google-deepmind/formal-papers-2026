/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgeBranch
import Mathlib.Tactic

/-! # The first positive pole of the finite Schur map -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set Filter
open scoped Topology

/-- The first pole on the positive real axis when `0 < t` and `t² < max h`. -/
noncomputable def finiteSchurFirstPole {n : ℕ} (h : Fin n → ℝ) (t : ℝ) : ℝ :=
  t / ((⨆ j, h j) - t^2)

/-- A top hat eigenvalue gives a zero denominator at the first pole, and every
denominator is positive before it. The top eigenvalue may have multiplicity. -/
theorem finiteSchurFirstPole_spec {n : ℕ} (hn : 0 < n) (h : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) (hH : t^2 < ⨆ j, h j) :
    let b := finiteSchurFirstPole h t
    0 < b ∧ (∃ j, 1 + b * finiteSchurWeights h t j = 0) ∧
      ∀ v ∈ Ico 0 b, ∀ j, 0 < 1 + v * finiteSchurWeights h t j := by
  let H := ⨆ j, h j
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨k,hk⟩ : ∃ k, h k = H := exists_eq_ciSup_of_finite
  have hpos : 0 < H - t^2 := sub_pos.mpr hH
  have heq (v : ℝ) (j : Fin n) :
      1 + v * finiteSchurWeights h t j = (t - v*(h j-t^2))/t := by
    unfold finiteSchurWeights
    field_simp [ht.ne']
    ring
  refine ⟨div_pos ht hpos,⟨k,?_⟩,?_⟩
  · rw [heq, hk]
    change (t - t/(H-t^2)*(H-t^2))/t = 0
    rw [div_mul_cancel₀ _ hpos.ne',sub_self,zero_div]
  · intro v hv j
    rw [heq]
    apply div_pos _ ht
    have hj : h j ≤ H := le_ciSup (finite_range h).bddAbove j
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left (sub_le_sub_right hj _) hv.1).trans_lt
      ((lt_div_iff₀ hpos).mp hv.2))

/-- The first pole varies continuously along any converging levels and spectral maxima
whose limits satisfy the strict upper endpoint condition. -/
theorem finiteSchurFirstPole_tendsto {α : Type*} {l : Filter α} {N : α → ℕ}
    (h : ∀ a, Fin (N a) → ℝ) {T : α → ℝ} {t H : ℝ}
    (hT : Tendsto T l (𝓝 t)) (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hH : t^2 < H) :
    Tendsto (fun a ↦ finiteSchurFirstPole (h a) (T a)) l (𝓝 (t/(H-t^2))) :=
  hT.div (hmax.sub (hT.pow 2)) (sub_pos.mpr hH).ne'

end Papers.arxiv_2612_50207
