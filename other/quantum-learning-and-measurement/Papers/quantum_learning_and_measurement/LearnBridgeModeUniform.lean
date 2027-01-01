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

public import Papers.quantum_learning_and_measurement.LearnBridgeEscapeNearest
public import Papers.quantum_learning_and_measurement.LearnBridgeRelativeCompact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Converting a finite set of mode tolerances to a global frequency norm
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
variable {X : Type*} {P : X → Spectrum ι M} {a b d ε : ℝ}

open Spectrum
variable {p : ℕ} {U V : Spectrum ι M}

open QuantumLearning.Stationary.Dual Calibration

theorem Spectrum.sum_power_le (U : Spectrum ι M) (s : Finset ℤ) :
    ∑ n ∈ s, U.power n ≤ 2*M := by
  have h := U.power_total
  exact (h.summable.sum_le_tsum s (fun i _ => U.power_nonneg i)).trans
    (h.tsum_eq.trans_le (mul_le_mul_of_nonneg_left U.mass zero_le_two))

theorem Spectrum.Close.of_uniform (hp : 2 ≤ p) (ha : 0 ≤ a)
    (hb : a ^ (p - 1) * (4 * M) ≤ d ^ p) (h : ∀ i j n, ‖U.mode i j n - V.mode i j n‖ ≤ a) :
    U.Close V p d := by
  intro i j S
  calc
    _ ≤ ∑ n ∈ S, a^(p-1) * (U.power n + V.power n) := by
      refine sum_le_sum fun n _ => ?_
      dsimp only
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ p),pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h i j n) _)
        ((norm_sub_le _ _).trans (add_le_add (U.mode_le _ _ _) (V.mode_le _ _ _)))
        (norm_nonneg _) (pow_nonneg ha _)
    _ ≤ d^p := by
      rw [← mul_sum,sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left
        ((add_le_add (U.sum_power_le _) (V.sum_power_le _)).trans_eq
          (by ring : 2*M + 2*M = 4*M)) (pow_nonneg ha _)).trans hb

theorem uniform_tolerance (M : ℝ) (hp : 2 ≤ p) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ a^(p-1) * (4*M) ≤ d^p := by
  have ht : Tendsto (fun a : ℝ => a^(p-1) * (4*M)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(p-1) * (4*M))) :=
    (show Continuous (fun a : ℝ => a^(p-1) * (4*M)) by fun_prop).continuousWithinAt
  rw [zero_pow (by omega : p-1 ≠ 0),zero_mul] at ht
  have hv : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hh⟩ := (hv.and
    (ht.eventually (gt_mem_nhds (pow_pos hd p)))).exists
  exact ⟨a,ha,le_of_lt hh⟩

theorem PowerTail.uniform (h : PowerTail P) (hp : 2 ≤ p) (hd : 0 < d) :
    ∃ S : Finset ℤ, ∃ a : ℝ, 0 < a ∧ ∀ x y,
      (∀ i j, ∀ n ∈ S, ‖(P x).mode i j n - (P y).mode i j n‖ ≤ a) →
      (P x).Close (P y) p d := by
  obtain ⟨a,ha,hb⟩ := uniform_tolerance M hp hd
  obtain ⟨S,hS⟩ := h _ (half_pos ha)
  refine ⟨S,a,ha,fun x y he => Spectrum.Close.of_uniform hp ha.le hb ?_⟩
  intro i j n
  by_cases hn : n ∈ S
  · exact he i j n hn
  exact (norm_sub_le _ _).trans
    ((add_le_add (((P x).mode_le _ _ _).trans (hS n hn x))
      (((P y).mode_le _ _ _).trans (hS n hn y))).trans_eq (add_halves _))


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
