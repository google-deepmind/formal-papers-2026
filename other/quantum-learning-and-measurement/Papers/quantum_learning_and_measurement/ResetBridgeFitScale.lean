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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}

variable {p j : ℕ} {u : ℝ}


/-- `scale` is given by `134217728 * (p:ℝ)^2 / (N * ξ)`. -/
def scale (p N : ℕ) (ξ : ℝ) := 134217728 * (p:ℝ)^2 / (N * ξ)

/-- `length` is given by `min R ⌊1/(64*u)⌋₊`. -/
def length (R : ℕ) (u : ℝ) := min R ⌊1/(64*u)⌋₊

lemma scale_pos (hp : 0 < p) (hn : 0 < N) (hξ : 0 < ξ) : 0 < scale p N ξ := by
  unfold scale; positivity

lemma length_bounds (hr : 0 < R) (hu : 0 < u) (hu' : u ≤ 1 / 64) :
    0 < length R u ∧ length R u ≤ R ∧ (length R u:ℝ)*u ≤ 1/64 ∧
      (length R u = R ∨ 1 ≤ 128 * length R u * u) := by
  have ht : 0 < 64*u := by positivity
  have hf : 0 < ⌊1/(64*u)⌋₊ :=
    Nat.floor_pos.mpr ((one_le_div ht).mpr (by linarith))
  refine ⟨lt_min hr hf, min_le_left _ _, ?_, ?_⟩
  · have hh : (length R u:ℝ) ≤ 1/(64*u) :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    linarith only [(le_div_iff₀ ht).mp hh]
  by_cases he : R ≤ ⌊1/(64*u)⌋₊
  · exact Or.inl (min_eq_left he)
  right
  rw [length, min_eq_right (le_of_not_ge he)]
  have h₁ : (1:ℝ) ≤ ⌊1/(64*u)⌋₊ := by exact_mod_cast hf
  have hh := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (1/(64*u)))
  nlinarith only [hh,mul_le_mul_of_nonneg_right h₁ hu.le]

lemma dyadic_scale (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ j, u ≤ stepSize j ^ 2 ∧ stepSize j ^ 2 ≤ 4 * u := by
  have hs := Real.sqrt_pos.mpr hu
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one hs
    (Real.sqrt_le_one.mpr hu') (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have h₃ : stepSize j ≤ 2 * √u := by
    rw [step_succ]
    exact mul_le_mul_of_nonneg_left h₁.le (by norm_num)
  exact ⟨j,(Real.sq_sqrt hu.le).symm.le.trans (pow_le_pow_left₀ hs.le h₂ 2),
    (pow_le_pow_left₀ (step_pos _).le h₃ 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hu.le]; ring)⟩

lemma phase_scale (hu : 0 < u) (hb : 0 < b) (hc : (b : ℝ) * u ≤ 1 / 64) :
    0 < √(b*u) ∧ √(b*u) ≤ 1/8 ∧ (√(b*u))^2 = b*u :=
  ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩,Real.sq_sqrt (by positivity)⟩

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
