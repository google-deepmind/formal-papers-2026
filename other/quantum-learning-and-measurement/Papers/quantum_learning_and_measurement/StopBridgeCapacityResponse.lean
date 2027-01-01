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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityPlan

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
/-- `linear` in the companion construction. -/
def linear (U : Mat D) (T : Operation (Entry D A) B) : Mat A →ₗ[ℝ] Mat B where
  toFun X := T.push (source U X)
  map_add' X Y := by
    rw [source,kronecker_add]
    exact map_add T.map _ _
  map_smul' r X := by
    rw [source,kronecker_smul]
    exact map_smul T.map _ _

/-- `read` is given by `Complex.reLm.comp (Matrix.traceLinearMap A ℝ ℂ)`. -/
def read (A : Type) [Fintype A] : Mat A →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (Matrix.traceLinearMap A ℝ ℂ)

/-- `result` is given by `F y θ (Z θ)`. -/
def result (F : Ω → Θ → Mat A →ₗ[ℝ] ℝ) (Z : Θ → Mat A) (y : Ω) (θ : Θ) := F y θ (Z θ)

theorem Plan.response (h : Plan f Ω ks X P) :
    ∃ F : Ω → Θ → Mat A →ₗ[ℝ] ℝ, P = result F X ∧ ∀ Z, Plan f Ω ks Z (result F Z) := by
  induction h with
  | @last A _ _ X C hc =>
    exact ⟨fun y θ => (read Unit).comp (linear (f θ) (C y)),rfl,fun Z => .last hc⟩
  | @step A I _ _ _ k ks X C Q hc _ ih =>
    choose F he hh using ih
    let G (y : Ω) (θ : Θ) := ∑ i, (F i y θ).comp (linear (f θ) (C i))
    have hg (Z : Θ → Mat A) :
        result G Z = marginal (fun i => result (F i) (evaluated f Z (C i))) := by
      funext y θ
      unfold result G
      rw [LinearMap.sum_apply]
      rfl
    refine ⟨G,?_,fun Z => ?_⟩
    · rw [hg]
      exact congrArg marginal (funext he)
    rw [hg]
    exact .step hc (fun i => hh i _)

theorem Plan.scale (h : Plan f Ω ks X P) (r : ℝ) :
    Plan f Ω ks (fun θ => r • X θ) (fun y θ => r * P y θ) := by
  obtain ⟨F,rfl,hh⟩ := h.response
  convert hh (fun θ => r • X θ) using 1
  funext y θ
  rw [result,result,map_smul,smul_eq_mul]

theorem Plan.split (h : Plan f Ω ks X P) (Z : ι → Θ → Mat A)
    (he : ∀ θ, X θ = ∑ i, Z i θ) :
    ∃ Q : ι → Ω → Θ → ℝ, (∀ i, Plan f Ω ks (Z i) (Q i)) ∧ P = marginal Q := by
  obtain ⟨F,rfl,hh⟩ := h.response
  refine ⟨fun i => result F (Z i),fun _ => hh _,?_⟩
  funext y θ
  rw [result,he,map_sum]
  rfl

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
