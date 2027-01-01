/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.LearnBridgeEnsemble
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fractional moments in the induction on the number of windows
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest.Averaging


variable {m : ℕ} {u k D r c : ℝ}

/-- `fraction` is given by `((m-1 : ℕ) : ℝ) / (m : ℝ)`. -/
def fraction (m : ℕ) : ℝ := ((m-1 : ℕ) : ℝ) / (m : ℝ)

theorem fraction_bounds (hm : 1 ≤ m) :
    0 ≤ fraction m ∧ fraction m ≤ 1 := by
  have h : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  exact ⟨by unfold fraction; positivity, (div_le_one h).mpr (by exact_mod_cast Nat.sub_le m 1)⟩

theorem power_back (hm : 1 ≤ m) (hD : 0 ≤ D) (hu : 0 ≤ u) :
    (D ^ ((2 : ℝ) / m) * u ^ fraction m)^m = D^2 * u^(m-1) := by
  have h : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [mul_pow,← Real.rpow_mul_natCast hD, ← Real.rpow_mul_natCast hu, fraction,
    div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne',Real.rpow_two,Real.rpow_natCast]

theorem homogeneous (hm : 2 ≤ m) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (h : k ^ m ≤ D ^ 2 * u ^ (m - 1)) :
    k ≤ D ^ ((2 : ℝ) / m) * u ^ fraction m := by
  have hm' : 1 ≤ m := by omega
  rw [← power_back hm' hD hu] at h
  exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity) h

variable {Z : Type*} [Fintype Z] (R : Law Z) {U K : Z → ℝ}

theorem average (hm : 2 ≤ m) (hD : 0 ≤ D) (hu : ∀ z, 0 ≤ U z)
    (hmean : R.avg U ≤ r) (h : ∀ z, K z ^ m ≤ D ^ 2 * U z ^ (m - 1)) :
    R.avg K ≤ D ^ ((2 : ℝ) / m) * r ^ fraction m := by
  have ⟨h0,h1⟩ := fraction_bounds (show 1 ≤ m by omega)
  have hj : R.avg (fun z => U z ^ fraction m) ≤ R.avg U ^ fraction m := by
    simpa only [Law.avg,smul_eq_mul] using
      (Real.concaveOn_rpow h0 h1).le_map_sum (p:=U) (fun i _ => R.pos i) R.total
        (fun i _ => hu i)
  have h' := R.mono (fun z => homogeneous hm hD (hu z) (h z))
  rw [R.left] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left
    (hj.trans (Real.rpow_le_rpow (R.nonneg hu) hmean h0)) (by positivity))

end QuantumLearning.ProductTest.Averaging

end

end Papers.quantum_learning_and_measurement
