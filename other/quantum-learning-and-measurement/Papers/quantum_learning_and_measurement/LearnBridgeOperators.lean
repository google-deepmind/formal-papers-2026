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

public import Papers.quantum_learning_and_measurement.LearnBridgeSingletonTest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ordered complex operator products and normalized real tests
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

/-- Abbreviation for `∀ i : Fin n, X i → E →L[ℂ] E`. -/
abbrev Ops (X : Fin n → Type*) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  ∀ i : Fin n, X i → E →L[ℂ] E

/-- `act` in ordered complex operator products and normalized real tests. -/
def act : ∀ {n : ℕ} {X : Fin n → Type*}, Ops X E → E → (∀ i, X i) → E
  | 0, _, _, w, _ => w
  | n+1, _, A, w, x => A 0 (x 0) (act (n := n) (fun i => A i.succ) w (Fin.tail x))

/-- `amp` is given by `inner ℂ v (act A w x)`. -/
def amp (A : Ops X E) (v w : E) (x : ∀ i, X i) := inner ℂ v (act A w x)

/-- `StrongOps` is given by `∀ i v, StronglyMeasurable (fun x => A i x v)`. -/
def StrongOps (A : Ops X E) := ∀ i v, StronglyMeasurable (fun x => A i x v)

/-- `Limited` is given by `∀ i x, ‖A i x‖ ≤ a`. -/
def Limited (A : Ops X E) (a : ℝ) := ∀ i x, ‖A i x‖ ≤ a

variable {A : Ops X E}

/-- The underlying real inner product obtained by taking the real part. -/
local instance realIPs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- `normal` is given by `fun i x => a⁻¹ • (A i x).restrictScalars ℝ`. -/
def normal (a : ℝ) (A : Ops X E) : Chain X (fun _ => E) :=
  fun i x => a⁻¹ • (A i x).restrictScalars ℝ

omit [∀ i, MeasurableSpace (X i)] in
theorem normal_contract (ha : 0 < a) (hA : Limited A a) :
    Contracts (normal a A) := by
  intro i x
  unfold normal
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹),
    ContinuousLinearMap.norm_restrictScalars]
  exact (inv_mul_le_iff₀ ha).mpr (by rw [mul_one]; exact hA i x)

theorem normal_measurable (a : ℝ) (hm : StrongOps A) : pointwise (normal a A) :=
  fun i v => (hm i v).const_smul a⁻¹

omit [∀ i, MeasurableSpace (X i)] in
theorem normal_act (a : ℝ) (A : Ops X E) (w : E) (x : ∀ i, X i) :
    run (normal a A) w x = (a⁻¹)^n • act A w x := by
  induction n with
  | zero => simp only [run, act, pow_zero, one_smul]
  | succ n ih =>
    rw [run, act]
    change a⁻¹ • A 0 (x 0) (run (normal a (fun i : Fin n => A i.succ)) w (Fin.tail x)) = _
    rw [ih, ContinuousLinearMap.map_smul_of_tower, smul_smul, pow_succ']

omit [∀ i, MeasurableSpace (X i)] in
theorem normal_form (a b : ℝ) (A : Ops X E) (v w : E) (x : ∀ i, X i) :
    coefficient (normal a A) (b⁻¹ • v) (b⁻¹ • w) x =
      (a^n * b^2)⁻¹ * (amp A v w x).re := by
  have hs (x : ∀ i, X i) : act A (b⁻¹ • w) x = b⁻¹ • act A w x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [act, act, ih _ (Fin.tail x) (Fin.tail x), ContinuousLinearMap.map_smul_of_tower]
  rw [coefficient, normal_act, hs, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right]
  change b⁻¹ * ((a⁻¹)^n * (b⁻¹ * (amp A v w x).re)) = _
  rw [mul_inv, ← inv_pow, ← inv_pow]
  ring


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
