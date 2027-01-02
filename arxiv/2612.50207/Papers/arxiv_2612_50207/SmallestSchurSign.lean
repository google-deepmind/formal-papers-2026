/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedSampleSchurRoot
public import Papers.arxiv_2612_50207.SignedSchurEigenvalue
import Mathlib.Tactic

/-! # Bracketing the leading ridge root by the smallest Schur eigenvalue -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign

variable {p q r : ℕ} (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)
local notation "I" => Fin p ⊕ Fin q

/-- The last eigenvalue in the decreasingly ordered spectrum of the first-view Schur matrix. -/
noncomputable def signedSampleSchurMinEigenvalue (x y : ℝ) (hp : 0 < p) (t : ℝ) : ℝ :=
  signedSampleSchurEigenvalue n X Y x y t ⟨p-1, by omega⟩

/-- At a positive evaluation level t, the smallest Schur eigenvalue is nonnegative exactly
when the leading pencil root is at most t, and positive exactly when the root is below t. -/
theorem signedSampleSchurMinEigenvalue_sign_iff (hp : 0 < p) (dim : 0 < Fintype.card I)
    (hn : 0 < n) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    let s := selectedRidgeRoot x y ⟨0,dim⟩ (bulkGram n (fromCols X Y))
    (0 ≤ signedSampleSchurMinEigenvalue n X Y x y hp t ↔ s ≤ t) ∧
      (0 < signedSampleSchurMinEigenvalue n X Y x y hp t ↔ s < t) := by
  intro s
  let h := signedSampleSchur_isHermitian n X Y x y t
  let last : Fin (Fintype.card (Fin p)) := ⟨p-1, by simpa using Nat.sub_lt hp zero_lt_one⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p))) (β := Fin p)
  have atLast : h.eigenvalues (e last) = signedSampleSchurMinEigenvalue n X Y x y hp t := by
    change h.eigenvalues₀ (e.symm (e last)) = h.eigenvalues₀ last
    rw [e.symm_apply_apply]
  have least (i : Fin p) : signedSampleSchurMinEigenvalue n X Y x y hp t ≤ h.eigenvalues i := by
    change h.eigenvalues₀ last ≤ h.eigenvalues₀ (e.symm i)
    apply h.eigenvalues₀_antitone
    have hi : (e.symm i).val < p := (e.symm i).isLt.trans_eq (Fintype.card_fin p)
    change (e.symm i).val ≤ p-1
    omega
  obtain ⟨hpsd,hpd⟩ := signedSampleSchur_order_iff n X Y dim hn hx hy ht
  rw [h.posSemidef_iff_eigenvalues_nonneg] at hpsd
  rw [h.posDef_iff_eigenvalues_pos] at hpd
  refine ⟨⟨fun hl ↦ hpsd.mp (fun i ↦ hl.trans (least i)), ?_⟩,
    ⟨fun hl ↦ hpd.mp (fun i ↦ hl.trans_le (least i)), ?_⟩⟩
  · intro hs
    exact atLast ▸ hpsd.mpr hs (e last)
  · intro hs
    exact atLast ▸ hpd.mpr hs (e last)

/-- Opposite weak signs at two positive endpoints give a closed bracket for the leading
pencil root, including when an endpoint coincides with a repeated root. -/
theorem signedSampleSchurMinEigenvalue_bracket (hp : 0 < p) (dim : 0 < Fintype.card I)
    (hn : 0 < n) {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hlo : signedSampleSchurMinEigenvalue n X Y x y hp u ≤ 0)
    (hhi : 0 ≤ signedSampleSchurMinEigenvalue n X Y x y hp v) :
    let s := selectedRidgeRoot x y ⟨0,dim⟩ (bulkGram n (fromCols X Y))
    u ≤ s ∧ s ≤ v := by
  exact ⟨le_of_not_gt (fun h ↦ hlo.not_gt
    ((signedSampleSchurMinEigenvalue_sign_iff n X Y hp dim hn hx hy hu).2.mpr h)),
    (signedSampleSchurMinEigenvalue_sign_iff n X Y hp dim hn hx hy hv).1.mp hhi⟩

end Papers.arxiv_2612_50207
