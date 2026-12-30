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

public import Papers.quantum_learning_and_measurement.LearnBridgeScaledProduct
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two microscopic models as one complex operator product
-/

open MeasureTheory Finset
open scoped Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
open ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {A : Ops X E} {B : Ops X F} {v w : E} {v' w' : F}

/-- Abbreviation for `WithLp 2 (E × F)`. -/
abbrev SumSpace (E F : Type*) := WithLp 2 (E × F)

/-- `pair` is given by `WithLp.toLp 2 (u,v)`. -/
def pair (u : E) (v : F) : SumSpace E F := WithLp.toLp 2 (u,v)

/-- `parallel` has type `SumSpace E F →L[ℂ] SumSpace E F` in two microscopic models as one complex
operator product. -/
def parallel (U : E →L[ℂ] E) (V : F →L[ℂ] F) :
    SumSpace E F →L[ℂ] SumSpace E F :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ E F
  e.symm.toContinuousLinearMap.comp ((U.prodMap V).comp e.toContinuousLinearMap)

theorem parallel_apply (U : E →L[ℂ] E) (V : F →L[ℂ] F) (u : E) (v : F) :
    parallel U V (pair u v) = pair (U u) (V v) := rfl

omit [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] in
theorem pair_sq (u : E) (v : F) : ‖pair u v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

omit [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] in
theorem pair_small (hv : ‖v‖ ≤ 1) (hv' : ‖v'‖ ≤ 1) : ‖pair v v'‖ ≤ Real.sqrt 2 := by
  apply (Real.le_sqrt (norm_nonneg _) zero_le_two).mpr
  rw [pair_sq]
  exact (add_le_add (pow_le_one₀ (norm_nonneg _) hv) (pow_le_one₀
    (norm_nonneg _) hv')).trans_eq (by norm_num)

theorem parallel_norm {U : E →L[ℂ] E} {V : F →L[ℂ] F} (hu : ‖U‖ ≤ a) (hv : ‖V‖ ≤ a) :
    ‖parallel U V‖ ≤ a := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hu
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro x
  obtain ⟨⟨u,v⟩⟩ := x
  change ‖parallel U V (pair u v)‖ ≤ a * ‖pair u v‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [parallel_apply, pair_sq, mul_pow, pair_sq, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (U.le_of_opNorm_le hu u) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (V.le_of_opNorm_le hv v) 2)

/-- `parallelOps` is given by `fun i x => parallel (A i x) (B i x)`. -/
def parallelOps (A : Ops X E) (B : Ops X F) : Ops X (SumSpace E F) :=
  fun i x => parallel (A i x) (B i x)

omit [∀ i, MeasurableSpace (X i)] in
theorem parallel_limited (hA : Limited A a) (hB : Limited B a) :
    Limited (parallelOps A B) a := fun i x => parallel_norm (hA i x) (hB i x)

theorem parallel_strong (hA : StrongOps A) (hB : StrongOps B) :
    StrongOps (parallelOps A B) := by
  intro i x
  exact Continuous.comp_stronglyMeasurable (WithLp.prod_continuous_toLp 2 E F)
    ((hA i x.fst).prodMk (hB i x.snd))

omit [∀ i, MeasurableSpace (X i)] in
theorem parallel_act (A : Ops X E) (B : Ops X F) (w : E) (w' : F) (x : ∀ i, X i) :
    act (parallelOps A B) (pair w w') x = pair (act A w x) (act B w' x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [act, act, act]
    change parallel (A 0 _) (B 0 _)
      (act (parallelOps (fun i : Fin n => A i.succ) (fun i => B i.succ))
        (pair w w') (Fin.tail x)) = _
    rw [ih, parallel_apply]

omit [∀ i, MeasurableSpace (X i)] in
theorem parallel_amp (A : Ops X E) (B : Ops X F) (v w : E) (v' w' : F) (x : ∀ i, X i) :
    amp (parallelOps A B) (pair v (-v')) (pair w w') x =
      amp A v w x - amp B v' w' x := by
  rw [amp, parallel_act, WithLp.prod_inner_apply]
  simp [pair, amp, sub_eq_add_neg]


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
