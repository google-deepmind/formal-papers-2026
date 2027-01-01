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

public import Papers.quantum_learning_and_measurement.BlockDegree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The response degree is bounded by the pathwise cost

A Kraus instrument preserves entrywise degree. The last-channel action
increases it by at most one. At a reset the observed probability multiplies
the conditional response of the new laboratory, adding the two degrees.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  {M : Type u} [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v} {p : Mat (B × P) → Ω → ℝ}
  {c : Ω → ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat M}

/-- `Entries` is given by `∀ i j, Degree k (fun X : Source B P => ρ X.val i j)`. -/
def Entries (k : ℕ) (ρ : Mat (B × P) → Mat M) : Prop :=
  ∀ i j, Degree k (fun X : Source B P => ρ X.val i j)

omit [DecidableEq B] [Fintype P] [DecidableEq M] in
theorem Entries.kraus {N G : Type u} [Fintype G] (hs : Entries k ρ) (K : G → Matrix N M ℂ) :
    Entries k (fun X => instrument K (ρ X)) := by
  intro i j
  simp only [instrument, Matrix.sum_apply, Matrix.mul_apply]
  refine Degree.sum fun g _ => Degree.sum fun b _ => Degree.right ?_ _
  exact Degree.sum fun a _ => (hs a b).left _

omit [DecidableEq B] [Fintype M] [DecidableEq M] in
theorem Entries.deliver {σ : Mat (B × P) → Mat (P × M)} (hs : Entries k σ) :
    Entries (k + 1) (fun X => channel X (σ X)) := by
  intro i j
  simp only [channel, of_apply]
  rw [add_comm k 1]
  apply Degree.left
  exact Degree.sum fun p _ => Degree.sum fun q _ =>
    (Degree.entry (i.1, p) (j.1, q)).mul (hs _ _)

theorem Laboratory.degree (h : Laboratory r p c k E ρ)
    (hp : ∀ X, Device X → 0 ≤ ρ X) (hs : Entries k ρ) {y : Ω} (hy : y ∈ E) :
    Degree (c y) (fun X : Source B P => (p X.val y : ℂ)) := by
  induction h with
  | @finish M _ _ k E ρ F pos complete charge born =>
    have he (X : Source B P) : (p X.val y : ℂ) = Matrix.trace (F y * ρ X.val) := by
      rw [born _ hy _ X.property, State.pos_value (Registers.trace_positive (pos y hy)
        (hp _ X.property))]
    simp_rw [he, charge _ hy, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Degree.sum fun i _ => Degree.sum fun j _ => (hs j i).left _
  | branch label K complete next ih =>
    exact ih (label y) (fun X hx => instrument_positive _ (hp X hx))
      (hs.kraus _) (mem_filter.mpr ⟨hy, rfl⟩)
  | final room next ih =>
    exact ih (fun X hx => channel_positive hx.1 (hp X hx)) hs.deliver hy

variable [Fintype Ω]

theorem Survey.degree (h : Survey B P r p c) (y : Ω) :
    Degree (c y) (fun X : Source B P => (p X.val y : ℂ)) := by
  induction h with
  | stop =>
    simp only [Complex.ofReal_one]
    exact Degree.constant _ _
  | @step Ω _ M _ _ σ hσ ht p c block Γ _ f g next ih =>
    simp only [Complex.ofReal_mul]
    exact (block.degree (fun _ _ => hσ) (fun _ _ => Degree.constant _ _)
      (mem_univ y.1)).mul (ih y.1 y.2)

theorem Survey.event (h : Survey B P r p c) (hc : ∀ y, c y ≤ n)
    (s : Finset Ω) :
    Degree n (fun X : Source B P => ((∑ y ∈ s, p X.val y : ℝ) : ℂ)) := by
  simp_rw [Complex.ofReal_sum]
  exact Degree.sum fun y _ => (h.degree y).mono (hc y)

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
