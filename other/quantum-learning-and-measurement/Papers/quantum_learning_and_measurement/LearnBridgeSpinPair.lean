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

public import Papers.quantum_learning_and_measurement.LearnBridgeLottery
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Qubit coupled to an arbitrary complex Hilbert space
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Fin 4}

/-- Abbreviation for `WithLp 2 (E × E)`. -/
abbrev Q (E : Type*) := WithLp 2 (E × E)

/-- `first` is given by `WithLp.fstL 2 ℂ E E`. -/
def first : Q E →L[ℂ] E := WithLp.fstL 2 ℂ E E
/-- `second` is given by `WithLp.sndL 2 ℂ E E`. -/
def second : Q E →L[ℂ] E := WithLp.sndL 2 ℂ E E

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `join` is given by `(WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
(U.prod W)`. -/
def join (U W : V →L[ℂ] E) : V →L[ℂ] Q E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp (U.prod W)

theorem fst_join (U W : V →L[ℂ] E) (v : V) : (join U W v).fst = U v := rfl

theorem snd_join (U W : V →L[ℂ] E) (v : V) : (join U W v).snd = W v := rfl

theorem fst_apply (z : Q E) : first z = z.fst := rfl
theorem snd_apply (z : Q E) : second z = z.snd := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
theorem ext {v w : Q E} (h₁ : v.fst = w.fst) (h₂ : v.snd = w.snd) : v = w :=
  (WithLp.equiv 2 (E × E)).injective (Prod.ext h₁ h₂)

theorem inner_apply (v w : Q E) :
    inner ℂ v w = inner ℂ v.fst w.fst + inner ℂ v.snd w.snd := rfl

/-- `diag` is given by `join (U.comp first) (V.comp second)`. -/
def diag (U V : Op E) : Op (Q E) := join (U.comp first) (V.comp second)

theorem fst_diag (U V : Op E) (v : Q E) : (diag U V v).fst = U v.fst := rfl
theorem snd_diag (U V : Op E) (v : Q E) : (diag U V v).snd = V v.snd := rfl

theorem diag_bound {U V : Op E} (hc : 0 ≤ a) (hU : ‖U‖ ≤ a) (hV : ‖V‖ ≤ a) :
    ‖diag U V‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2, fst_diag, snd_diag, mul_pow, WithLp.prod_norm_sq_eq_of_L2,
      mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hU (norm_nonneg _))) _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((V.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hV (norm_nonneg _))) _


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
