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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityAdvance

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
variable {H : Type} [Fintype H] {u : List ℕ} {Z : H → Θ → Mat A}
/-- A successful intermediate instrument. All missing mass is
assigned to a single user-selected failure label. -/
def History (f : Θ → Mat D) (u : List ℕ) (Z : H → Θ → Mat A) :=
  ∀ {Ω : Type} [Fintype Ω] (b : Ω) (ks : List ℕ) (Q : H → Ω → Θ → ℝ),
  (∀ h, Suffix f Ω ks (Z h) (Q h)) →
    ∃ P, Suffix f Ω (u ++ ks) (fun _ => (1 : Mat Unit)) P ∧
      ∀ y, y ≠ b → ∀ θ, P y θ = marginal Q y θ

/-- `launch` is given by `Matrix.of fun i _ => z i`. -/
def launch (z : Ket A) : Matrix A Unit ℂ := Matrix.of fun i _ => z i

omit [DecidableEq A] in
theorem launch_gram (v : H → Ket A) (hv : ∑ h, ‖v h‖ ^ 2 = 1) :
    ∑ h, (launch (v h))ᴴ * launch (v h) = 1 := by
  ext a b
  rw [Matrix.sum_apply]
  have he (h : H) : ((launch (v h))ᴴ * launch (v h)) a b =
      ((‖v h‖^2 : ℝ) : ℂ) := by
    change star (v h).ofLp ⬝ᵥ (v h).ofLp = _
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow]
  simp only [he,← Complex.ofReal_sum,hv,Complex.ofReal_one,Matrix.one_apply,
    Subsingleton.elim a b,ite_true]

theorem History.start (f : Θ → Mat D) (v : H → Ket A) (hv : ∑ h, ‖v h‖ ^ 2 = 1) :
    History f [] (fun h _ => state (v h)) := by
  let N (h : H) := one (launch (v h))
  have hn : Complete N := by
    have he (h : H) : (N h).pull 1 = (launch (v h))ᴴ * launch (v h) := by
      change (∑ _ : Unit, (launch (v h))ᴴ * 1 * launch (v h)) = _
      rw [Fintype.sum_unique,Matrix.mul_one]
    simp only [Complete,he,launch_gram v hv]
  intro Ω _ b ks Q hq
  refine ⟨marginal Q,Suffix.preprocess hn fun h => ?_,fun _ _ _ => rfl⟩
  have he : (N h).push (1:Mat Unit) = state (v h) := by
    rw [show N h = one _ from rfl,direct,Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_unique]
    rfl
  simpa only [Function.comp_def,he,List.nil_append] using hq h

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
