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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorRepeat

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

variable {k : ℕ} {p₀ : Ω → ℝ} {γ : ℝ}
open Finset

/-- `centre` has type `ℝ` in the companion construction. -/
def centre (S : Finset Ω) (u : ℝ) (y : Ω) : ℝ := by
  classical
  exact (if y ∈ S then 1 else 0) - u

/-- `votes` has type `Finset (Fin k)` in the companion construction. -/
def votes (S : Finset Ω) (w : Fin k → Ω) : Finset (Fin k) := by
  classical
  exact univ.filter fun i => w i ∈ S

omit [Fintype Ω] in
theorem total_votes (S : Finset Ω) (w : Fin k → Ω) (u : ℝ) :
    total (centre S u) w = (votes S w).card - k*u := by
  classical
  simp [total,centre,votes,sum_sub_distrib]

theorem centre_zero (ht : ∑ y, p₀ y = 1) (S : Finset Ω) :
    ∑ y, p₀ y * centre S (∑ z ∈ S, p₀ z) y = 0 := by
  classical
  simp [centre,mul_sub,mul_ite,sum_sub_distrib,← sum_mul,ht]

theorem centre_sq (hp : ∀ y, 0 ≤ p₀ y) (ht : ∑ y, p₀ y = 1) (S : Finset Ω) :
    ∑ y, p₀ y * centre S (∑ z ∈ S, p₀ z) y ^ 2 ≤ 1 := by
  have hs : 0 ≤ ∑ z ∈ S, p₀ z := sum_nonneg fun _ _ => hp _
  have hu : ∑ z ∈ S, p₀ z ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp i)).trans_eq ht
  refine (sum_le_sum (s := univ) (g := p₀) ?_).trans_eq ht
  intro y _
  apply mul_le_of_le_one_right (hp y)
  rw [sq_le_one_iff_abs_le_one,abs_le]
  unfold centre
  split <;> constructor <;> linarith

omit [Fintype Ω] in
theorem minority_loss (S : Finset Ω) (u : ℝ) (hu : 1 / 2 + γ ≤ u) (hγ : 0 < γ)
    (w : Fin k → Ω) (hw : 2 * (votes S w).card ≤ k) :
    (k * γ)^2 ≤ total (centre S u) w ^ 2 := by
  rw [total_votes, sq_le_sq, abs_of_nonneg (by positivity)]
  apply le_trans _ (neg_le_abs _)
  have ht : (2:ℝ) * (votes S w).card ≤ k := by exact_mod_cast hw
  nlinarith only [ht,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)]

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
