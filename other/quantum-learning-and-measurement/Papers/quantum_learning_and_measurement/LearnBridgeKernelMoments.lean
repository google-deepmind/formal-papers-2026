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

public import Papers.quantum_learning_and_measurement.LearnBridgeKernel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extracting the moments of a positive mixture
-/

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace QuantumLearning.Block.Learn

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {s x : ℝ} {a b n : ℕ}

variable {J : Type*} [Fintype J] {a₁ : J → ℕ} {w : J → ℝ}

/-- `rising` is given by `(a.ascFactorial n : ℝ)`. -/
def rising (a n : ℕ) := (a.ascFactorial n : ℝ)

theorem rising_pos (ha : 0 < a) (n : ℕ) : 0 < rising a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  unfold rising
  exact_mod_cast Nat.ascFactorial_pos k n

theorem rising_step (a n : ℕ) : rising a (n+1) = ↑(a+n:ℕ) * rising a n := by
  rw [rising, rising, Nat.ascFactorial_succ, Nat.cast_mul]

/-- `derived` is given by `rising b n * ∫ x, kernel b n s x ∂μ`. -/
def derived (b n : ℕ) (μ : Measure ℝ) (s : ℝ) :=
  rising b n * ∫ x, kernel b n s x ∂μ

theorem derived_step (hu : OnUnit μ) (b n : ℕ) (hs : s < 1 / 4) :
    HasDerivAt (derived b n μ) (derived b (n+1) μ s) s := by
  unfold derived
  rw [rising_step, mul_comm (↑(b+n:ℕ):ℝ), mul_assoc]
  exact (kernel_derivative hu b n hs).const_mul _

/-- `singleKernel` is given by `rising a n * kernel a n s 1`. -/
def singleKernel (a n : ℕ) (s : ℝ) := rising a n * kernel a n s 1

theorem single_step (a n : ℕ) (hs : s < 1 / 4) :
    HasDerivAt (singleKernel a n) (singleKernel a (n+1) s) s := by
  unfold singleKernel
  rw [rising_step, mul_comm (↑(a+n:ℕ):ℝ), mul_assoc]
  exact (kernel_diff a n (show (1:ℝ) ∈ Set.Icc 0 1 by simp) hs).const_mul _

/-- `TransformIdentity` is given by `∀ s : ℝ, s < 1/4 → (∫ x, (1-s*x)⁻¹ ^ b ∂μ) = ∑ j, (1-s)⁻¹ ^
(a₁ j) * w j`. -/
def TransformIdentity (μ : Measure ℝ) (b : ℕ) (a₁ : J → ℕ) (w : J → ℝ) : Prop :=
  ∀ s : ℝ, s < 1/4 →
    (∫ x, (1-s*x)⁻¹ ^ b ∂μ) = ∑ j, (1-s)⁻¹ ^ (a₁ j) * w j

theorem derived_identity (hu : OnUnit μ) (h : TransformIdentity μ b a₁ w) (n : ℕ)
    (hs : s < 1 / 4) : derived b n μ s = ∑ j, singleKernel (a₁ j) n s * w j := by
  induction n generalizing s with
  | zero =>
    simpa [derived, rising, singleKernel, kernel] using h s hs
  | succ n ih =>
    have hd : HasDerivAt (fun u => ∑ j, singleKernel (a₁ j) n u * w j)
        (∑ j, singleKernel (a₁ j) (n+1) s * w j) s :=
      HasDerivAt.fun_sum (fun j _ => (single_step _ _ hs).mul_const _)
    have he : derived b n μ =ᶠ[𝓝 s] fun u => ∑ j, singleKernel (a₁ j) n u * w j :=
      (eventually_lt_nhds hs).mono fun _ h' => ih h'
    exact (derived_step hu b n hs).unique (hd.congr_of_eventuallyEq he)

theorem mixture_moments (hu : OnUnit μ) (hb : 0 < b)
    (h : TransformIdentity μ b a₁ w) (n : ℕ) :
    (∫ x, x^n ∂μ) = ∑ j, (rising (a₁ j) n / rising b n) * w j := by
  have hd := derived_identity hu h n (show (0:ℝ) < 1/4 by norm_num)
  simp only [derived, kernel, zero_mul, sub_zero, inv_one, one_pow, mul_one, singleKernel] at hd
  apply mul_left_cancel₀ (rising_pos hb n).ne'
  rw [hd, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_assoc, mul_div_cancel₀ _ (rising_pos hb n).ne']


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
