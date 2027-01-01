/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Approximation
public import Papers.arxiv_2609_32357.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Approximation in the finite-duality case

The exact solver of Theorem 3.1 already gives the Section 4 approximation and sensitivity
guarantees for any language with finite duality.
-/

namespace Papers.arxiv_2609_32357

public section

/-- A finite-duality language satisfies the upper bound from Theorem 4.1(i). -/
theorem stableApproximability_of_finiteDuality {Γ : Language} (hΓ : Γ.WellFormed)
    (hdual : Γ.FiniteDuality) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ A : Algorithm, Approximates A Γ ε ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V),
          I.Over Γ → I.Satisfiable → 2 ≤ Fintype.card V →
            averageSensitivity A I ≤ C * ε⁻¹ * Real.log (Fintype.card V) := by
  have hstable : StableSolvability Γ :=
    (stableSolvabilityDichotomy Γ hΓ).1.resolve_right (fun h => h.1 hdual)
  obtain ⟨_, A, hsolve, B, hB⟩ := hstable
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := max B 0 / Real.log 2
  have hC : 0 ≤ C := div_nonneg (le_max_right B 0) hlog.le
  refine ⟨C, hC, fun ε hε hε₁ => ⟨A.toAlgorithm, hsolve.approximates hε.le, ?_⟩⟩
  intro V _ _ I hI hsat hcard
  have hinv : (1 : ℝ) ≤ ε⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hε, one_mul]
    exact hε₁
  have hlogn : Real.log 2 ≤ Real.log (Fintype.card V) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hcard)
  calc
    _ ≤ B := hB I hI hsat hcard
    _ ≤ max B 0 := le_max_left _ _
    _ = C * 1 * Real.log 2 := by simp [C, hlog.ne']
    _ ≤ C * ε⁻¹ * Real.log (Fintype.card V) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv hC) hlogn hlog.le
        (mul_nonneg hC (inv_nonneg.mpr hε.le))

end

end Papers.arxiv_2609_32357
