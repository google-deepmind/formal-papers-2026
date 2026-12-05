/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierScalarOldGeometry
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Diagonal scalar observations suffice to control each two-column site in
the window, because the tested cutoff polynomial is positive on the old spectrum. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarWindowLeverage
open Matrix Finset RandomColorSpectralWindow RandomHermitianBorder RandomColorVariance
  FourierScalarObservedFrame FourierScalarWindowChart FourierScalarOldGeometry
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {H I : Type*} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] {J : ℕ}

theorem norm_le_trace {M : Matrix H H ℂ} (h : M.PosSemidef) : ‖M‖ ≤ M.trace.re := by
  let U := (h.isHermitian.eigenvectorUnitary : Matrix H H ℂ)
  let d := h.isHermitian.eigenvalues
  have repr : M = U * realDiag d * Uᴴ := h.isHermitian.spectral_theorem
  have uu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem h.isHermitian.eigenvectorUnitary.2
  have tr : M.trace.re = ∑ j, d j := by
    rw [repr,trace_mul_cycle,uu,one_mul]
    simp [realDiag,trace_diagonal,Complex.re_sum]
  rw [tr,repr]
  change ‖U * realDiag d * star U‖ ≤ _
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem h.isHermitian.eigenvectorUnitary.2),
    CStarRing.norm_mem_unitary_mul _ h.isHermitian.eigenvectorUnitary.2]
  unfold realDiag
  rw [euclidean_norm_diagonal,
      pi_norm_le_iff_of_nonneg (sum_nonneg fun j _ => h.eigenvalues_nonneg j)]
  intro j
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.eigenvalues_nonneg j)]
  exact single_le_sum (fun i _ => h.eigenvalues_nonneg i) (mem_univ _)

theorem cutoff_pos {A : Matrix I I ℂ} (h : A.IsHermitian) {K g : ℝ}
    (hg : 0 ≤ g) (hgK : g < K) (hK : ∀ j, |h.eigenvalues j| ≤ K) (k : ℕ) :
    ((spectral h (cutoff K g))^k).PosSemidef := by
  rw [←spectral_pow]
  unfold spectral
  apply PosSemidef.mul_mul_conjTranspose_same
  apply posSemidef_diagonal_iff.mpr
  exact fun i => Complex.zero_le_real.mpr (pow_nonneg (cutoff_nonneg hg hgK (hK i)) _)

/-- The only tested entries are the two genuine scalar basis diagonals at site i. -/
theorem site_leverage_diagonal {A : Matrix I I ℂ} (h : A.IsHermitian)
    (U : Matrix I I ℂ) (r : Record I J) {g K ε : ℝ} (hg : 0 ≤ g) (hgK : g < K)
    (hK : ∀ j, |h.eigenvalues j| ≤ K) (hε : 0 ≤ ε) (k : ℕ) (i : I)
    (diag : ∀ b : Bool, (((atSite (eligible U r) i)ᴴ*(spectral h (cutoff K g))^k*
      atSite (eligible U r) i) b b).re ≤ ε) :
    ‖(atSite (F h g (eligible U r)) i)ᴴ * atSite (F h g (eligible U r)) i‖ ≤ 2*ε := by
  apply site_leverage h U r hg hgK hK (mul_nonneg (by norm_num) hε) k i
  let E := atSite (eligible U r) i
  have pos := (cutoff_pos h hg hgK hK k).conjTranspose_mul_mul_same E
  apply (norm_le_trace pos).trans
  simp only [trace,Fintype.sum_bool,Complex.add_re]
  change (((atSite (eligible U r) i)ᴴ*(spectral h (cutoff K g))^k*atSite (eligible U r) i)
      true true).re +
    (((atSite (eligible U r) i)ᴴ*(spectral h (cutoff K g))^k*atSite (eligible U r) i)
        false false).re ≤ 2*ε
  linarith [diag true,diag false]

end FourierScalarWindowLeverage

end

end Papers.fourier_ten_percent
