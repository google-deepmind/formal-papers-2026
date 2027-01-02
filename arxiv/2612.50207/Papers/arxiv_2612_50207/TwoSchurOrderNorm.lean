/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic

/-! # Operator norm bounds for ordered Schur matrices -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

-- The Löwner bounds and the norm bound describe the same interval of eigenvalues.
private theorem hermitian_norm_iff_scalar_bounds {H : Two} (hH : H.IsHermitian)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖H‖ ≤ r ↔ (-r) • (1 : Two) ≤ H ∧ H ≤ r • (1 : Two) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
    algebraMap_le_iff_le_spectrum (R := ℝ) (a := H) hH.isSelfAdjoint,
    le_algebraMap_iff_spectrum_le (R := ℝ) (a := H) hH.isSelfAdjoint]
  constructor
  · intro hn
    have bounded {s : ℝ} (hs : s ∈ spectrum ℝ H) : |s| ≤ r :=
      (spectrum.norm_le_norm_of_mem hs).trans hn
    exact ⟨fun _ hs ↦ (abs_le.mp (bounded hs)).1, fun _ hs ↦ (abs_le.mp (bounded hs)).2⟩
  · rintro ⟨lo,hi⟩
    calc
      ‖H‖ = ‖diagonal hH.eigenvalues‖ := by
        conv_lhs => rw [hH.spectral_theorem]
        simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
          ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      _ ≤ r := by
        rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hr]
        intro i
        have hs := hH.eigenvalues_mem_spectrum_real i
        exact abs_le.mpr ⟨lo _ hs,hi _ hs⟩

/-- An operator norm error of at most r gives a lower bound in the Löwner order. -/
theorem two_sub_smul_one_le_of_norm {X M : Two} {r : ℝ}
    (hX : X.IsHermitian) (hM : M.IsHermitian) (h : ‖X-M‖ ≤ r) : M - r • 1 ≤ X := by
  have lo := ((hermitian_norm_iff_scalar_bounds (hX.sub hM) ((norm_nonneg _).trans h)).mp h).1
  calc
    M - r • 1 = (-r) • (1 : Two) + M := by rw [neg_smul]; abel
    _ ≤ (X-M) + M := add_le_add_left lo M
    _ = X := sub_add_cancel ..

/-- If both endpoints of a Löwner bracket are within operator norm distance r
of the target, every symmetric matrix between them has the same error bound. -/
theorem two_norm_sub_le_of_bracket {A X B M : Two} {r : ℝ}
    (hA : A.IsHermitian) (hX : X.IsHermitian) (hB : B.IsHermitian) (hM : M.IsHermitian)
    (hAX : A ≤ X) (hXB : X ≤ B) (ha : ‖A-M‖ ≤ r) (hb : ‖B-M‖ ≤ r) : ‖X-M‖ ≤ r := by
  have hr := (norm_nonneg _).trans ha
  have lo := ((hermitian_norm_iff_scalar_bounds (hA.sub hM) hr).mp ha).1
  have hi := ((hermitian_norm_iff_scalar_bounds (hB.sub hM) hr).mp hb).2
  exact (hermitian_norm_iff_scalar_bounds (hX.sub hM) hr).mpr
    ⟨lo.trans (sub_le_sub_right hAX M),(sub_le_sub_right hXB M).trans hi⟩

end Papers.arxiv_2612_50207.SphericalDesign
