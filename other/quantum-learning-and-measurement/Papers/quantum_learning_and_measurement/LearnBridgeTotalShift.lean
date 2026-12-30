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

public import Papers.quantum_learning_and_measurement.LearnBridgeTotalTerm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cancellation between neighboring bidegrees
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

namespace LastTime
variable (S : Bath H 1) (M : Bath E a)

/-- `lead` is given by `∫ z in leading T q p, density S M K J z`. -/
def lead (T : ℝ) (K : Letters q) (J : Letters p) :=
  ∫ z in leading T q p, density S M K J z

/-- `trail` is given by `∫ z in trailing T q p, density S M K J z`. -/
def trail (T : ℝ) (K : Letters q) (J : Letters p) :=
  ∫ z in trailing T q p, density S M K J z

theorem term_partition (ha : 0 < a) (T : ℝ) (hn : 1 ≤ q + p)
    (K : Letters q) (J : Letters p) :
    S.full.weight.term T M K J = lead S M T K J + trail S M T K J :=
  partition_integral hn (S.full.weight.term_integrable ha M K J T)

theorem term_cancel (T : ℝ) (K : Letters q) (J : Letters p) (j : Fin 3) :
    lead S M T (snoc K j) J = -trail S M T K (snoc J j) := by
  rw [lead,trail,← integral_indicator (leading_measurable _ _ _),
    ← integral_indicator (trailing_measurable _ _ _),
    ← (left_preserving q p).integral_comp',← (right_preserving q p).integral_comp',
    ← integral_neg]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  rintro ⟨t,x,y⟩
  simp only [left_apply,right_apply]
  by_cases h : (snoc x t,y) ∈ leading T (q+1) p
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((swap_latest _ _ _ _).mp h),
      density_shift]
  rw [Set.indicator_of_notMem h,
    Set.indicator_of_notMem (mt (swap_latest _ _ _ _).mpr h),neg_zero]

/-- `leads` is given by `∑ K : Letters q, ∑ J : Letters p, lead S M T K J`. -/
def leads (T : ℝ) (q p : ℕ) := ∑ K : Letters q, ∑ J : Letters p, lead S M T K J

/-- `trails` is given by `∑ K : Letters q, ∑ J : Letters p, trail S M T K J`. -/
def trails (T : ℝ) (q p : ℕ) := ∑ K : Letters q, ∑ J : Letters p, trail S M T K J

theorem sum_snoc (f : Letters (n + 1) → ℂ) :
    ∑ J, f J = ∑ j : Fin 3, ∑ K : Letters n, f (snoc K j) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 3)) f,
    Fintype.sum_prod_type]
  rfl

theorem entries_cancel (T : ℝ) (q p : ℕ) :
    leads S M T (q+1) p = -trails S M T q (p+1) := by
  rw [leads,trails,sum_snoc,sum_comm]
  simp_rw [sum_snoc,term_cancel,sum_neg_distrib]

theorem entries_partition (ha : 0 < a) (T : ℝ) (hn : 1 ≤ q + p) :
    S.full.weight.entries T M q p = leads S M T q p + trails S M T q p := by
  simp_rw [Weight.entries,term_partition S M ha T hn,sum_add_distrib]
  rfl


end LastTime
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
