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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructBernoulli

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


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}


/-- `rate` is given by `(1/4+u)/t`. -/
def rate (t u : ℝ) := (1/4+u)/t

lemma rate_mem (ht : 1 ≤ t) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    rate t u ∈ Set.Ioo (0:ℝ) 1 := by
  have ht' : 0 < t := by linarith
  exact ⟨div_pos (by linarith [hu.1]) ht', (div_lt_one ht').mpr (by linarith [hu.2])⟩

lemma rate_zero (ht : 1 ≤ t) : rate t 0 ∈ Set.Ioo (0:ℝ) 1 :=
  rate_mem ht ⟨le_rfl,by norm_num⟩

lemma rate_chi (ht : 1 ≤ t) (u : ℝ) :
    (rate t 0 - rate t u)^2 / (rate t 0 * (1-rate t 0)) ≤ 8 * u^2 / t := by
  have hp := rate_zero ht
  have ht' : 0 < t := by linarith
  have he : rate t 0 - rate t u = -u/t := by unfold rate; ring
  have hb : 1/2 ≤ 1-rate t 0 := by
    have : rate t 0 ≤ 1/2 := (div_le_iff₀ ht').mpr (by linarith)
    linarith
  calc
    _ ≤ (rate t 0 - rate t u)^2 / (rate t 0 * (1/2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos hp.1 (by norm_num)) (mul_le_mul_of_nonneg_left hb hp.1.le)
    _ = _ := by rw [he]; unfold rate; field_simp; ring

omit [Nonempty n] [Fintype n] in
theorem Strategy.rate_advantage (h : Strategy V R α N P)
    (ha : proc V A) (hb : proc V B) (ht : 1 ≤ t) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hd : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) :
    (P (blend A B (rate t 0)) d - P (blend A B (rate t u)) d)^2 * t ≤ 32 * N * u^2 := by
  have ht' : 0 < t := by linarith
  have hq := rate_mem ht hu
  refine (le_div_iff₀ ht').mp ((h.rare_advantage ha hb (rate_zero ht) ⟨hq.1,hq.2.le⟩ hd).trans ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rate_chi ht u)
    (Nat.cast_nonneg N)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

lemma power_difference (hp : 0 ≤ p) (h : p ≤ q) (hp1 : p ≤ 1) (M : ℕ) :
    M * (q-p) * p^M ≤ q^M - p^M := by
  have hq := hp.trans h
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have h1 := mul_le_mul_of_nonneg_right ih hq
    have h2 : 0 ≤ (M:ℝ) * (q-p)^2 * p^M := by positivity
    have h3 : 0 ≤ (q-p)*p^M*(1-p) := by
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (by positivity))
        (sub_nonneg.mpr hp1)
    linarith only [h1,h2,h3]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
