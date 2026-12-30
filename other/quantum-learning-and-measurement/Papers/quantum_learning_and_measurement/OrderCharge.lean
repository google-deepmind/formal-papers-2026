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

public import Papers.quantum_learning_and_measurement.OrderCompare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Weighted diagonal dominance and the absolute off-diagonal contributions
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {n : Type} [Fintype n] [DecidableEq n] {M : Mat n}

omit [Fintype n] in
/-- `fee` is given by `if i = j then 0 else ‖M i j‖ * s j / s i`. -/
def fee (M : Mat n) (s : n → ℝ) (i j : n) : ℝ :=
  if i = j then 0 else ‖M i j‖ * s j / s i

/-- `charge` is given by `∑ j, fee M s i j`. -/
def charge (M : Mat n) (s : n → ℝ) (i : n) : ℝ := ∑ j, fee M s i j

theorem paid (p : (comparison M).PosSemidef) :
    ∃ s : n → ℝ, (∀ j, 0 < s j) ∧ ∀ i, charge M s i ≤ (M i i).re := by
  obtain ⟨v, h, b⟩ := positive_scale p (by
    intro i j ij
    simp [comparison,ij])
  refine ⟨v,h,fun i => ?_⟩
  have e : (comparison M *ᵥ v) i = ((M i i).re - charge M v i) * v i := by
    rw [sub_mul, charge, Finset.sum_mul,
      show (M i i).re * v i = ∑ j, if i = j then (M i i).re * v i else 0 by simp,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases ij : i = j
    · simp [comparison,fee,ij]
    · simp [comparison,fee,ij,(h i).ne']
  have q : 0 ≤ (comparison M *ᵥ v) i := b i
  rw [e] at q
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left q (h i))

theorem cross_size (u v g a b : ℝ) (hg : 0 ≤ g) (ha : 0 < a) (hb : 0 < b) :
    2*g*u*v ≤ g*b/a*u^2 + g*a/b*v^2 := by
  field_simp
  nlinarith only [mul_nonneg hg (sq_nonneg (b*u-a*v))]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
