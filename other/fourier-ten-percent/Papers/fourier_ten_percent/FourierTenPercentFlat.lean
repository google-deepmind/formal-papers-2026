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

public import Papers.fourier_ten_percent.FourierFreeModelStageData
public import Papers.fourier_ten_percent.RandomDenseCompression
import Mathlib.Tactic.Bound

/-! Exact coherence of the identity/Fourier pair used by the common-site
reveal model, with compatibility for both classical and native finite data. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTenPercentFlat
open Matrix FourierFreeModel RandomDenseCompression

theorem fourier_entry_norm (n : ℕ) [NeZero n] (i j : ZMod n) :
    ‖fourierMatrix n i j‖ = 1 / Real.sqrt n := by
  simp only [fourierMatrix, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), AddChar.norm_apply, mul_one, one_div]

theorem stageBases_transition_norm {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (b : ℝ) (bound : ∀ i j, ‖U i j‖ = b)
    (s t : Bool) (hst : s ≠ t) (i j : I) :
    ‖((stageBases U s)ᴴ * stageBases U t) i j‖ = b := by
  cases s <;> cases t
  · exact (hst rfl).elim
  · simp [stageBases,conjTranspose_apply,bound]
  · simp [stageBases,bound]
  · exact (hst rfl).elim

/-- Both off-diagonal basis transitions have exactly the Fourier entry norm. -/
theorem stage_fourier_flat (n : ℕ) [NeZero n]
    (s t : Bool) (hst : s ≠ t) (i j : ZMod n) :
    ‖((stageBases (fourierMatrix n) s)ᴴ * stageBases (fourierMatrix n) t) i j‖ =
      1/Real.sqrt (Fintype.card (ZMod n)) := by
  rw [ZMod.card]
  exact stageBases_transition_norm _ _ (fourier_entry_norm n) s t hst i j

private def cyclicEq (n : ℕ) : DecidableEq (ZMod n) := inferInstance

private abbrev cyclicFintype (n : ℕ) [NeZero n] : Fintype (ZMod n) := inferInstance

/-- The same unitary and coherence witnesses apply when another module
uses a classically chosen equality or enumeration on the cyclic sites. -/
theorem stage_fourier_data (n : ℕ) [NeZero n] (d : DecidableEq (ZMod n))
    (f : Fintype (ZMod n)) :
    letI : DecidableEq (ZMod n) := d
    letI : Fintype (ZMod n) := f
    fourierMatrix n ∈ unitary (Matrix (ZMod n) (ZMod n) ℂ) ∧
      ∀ s t : Bool, s ≠ t → ∀ i j : ZMod n,
        ‖((stageBases (fourierMatrix n) s)ᴴ * stageBases (fourierMatrix n) t) i j‖ ≤
          1/Real.sqrt (Fintype.card (ZMod n)) := by
  obtain rfl : d = cyclicEq n := Subsingleton.elim _ _
  obtain rfl : f = cyclicFintype n := Subsingleton.elim _ _
  exact ⟨fourierMatrix_unitary n, fun s t h i j => (stage_fourier_flat n s t h i j).le⟩

end FourierTenPercentFlat

end

end Papers.fourier_ten_percent
