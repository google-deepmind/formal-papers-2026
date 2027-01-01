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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructMix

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

variable {f g : Ω → ℝ} {x y : Ω → ℝ}


/-- Abbreviation for `Fin k → Mat n`. -/
abbrev Batch (n : Type) (k : ℕ) := Fin k → Mat n

/-- `same` is given by `fun _ => X`. -/
def same (k : ℕ) (X : Mat n) : Batch n k := fun _ => X

/-- Fields of `Packet` for the companion construction: `mass`, `slot`, `count`, `silent`. -/
structure Packet (V : Submodule ℝ (Mat n)) {k : ℕ}
    (G : Batch n k → Ω → ℝ) (c : Ω → ℕ) : Prop where
  /-- `Packet.mass` has type `∀ T, (∀ i, proc V (T i)) → Mass (G T)`. -/
  mass : ∀ T, (∀ i, proc V (T i)) → Mass (G T)
  /-- `Packet.slot` has type `∀ T j y, ∃ L : Mat n →ₗ[ℝ] ℝ, ∀ Z, G (Function.update T j Z) y = L
  Z`. -/
  slot : ∀ T j y, ∃ L : Mat n →ₗ[ℝ] ℝ, ∀ Z, G (Function.update T j Z) y = L Z
  /-- `Packet.count` has type `∀ y, c y ≤ k`. -/
  count : ∀ y, c y ≤ k
  /-- `Packet.silent` in the companion construction. -/
  silent : ∀ T S, (∀ i, proc V (T i)) → (∀ i, proc V (S i)) →
    ∀ y, (∀ i : Fin k, i.val < c y → T i = S i) → G T y = G S y

/-- `play` is given by `fun X g => Compete.average (G (same k X)) (fun i => Q i X g)`. -/
def play (G : Batch n k → Ω → ℝ) (Q : Ω → Eval n α) : Eval n α :=
  fun X g => Compete.average (G (same k X)) (fun i => Q i X g)

/-- Strategy in the companion construction. -/
inductive Strategy (V : Submodule ℝ (Mat n)) (R : ℕ) (α : Type) :
    ℕ → Eval n α → Prop
  | endAt {N : ℕ} (a : α) : Strategy V R α N (ret a)
  | stage {Ω : Type} [Fintype Ω] {N k : ℕ}
      {G : Batch n k → Ω → ℝ} {c : Ω → ℕ} {Q : Ω → Eval n α}
      (hk : k ≤ R) (hg : Packet V G c) (hc : ∀ i, c i ≤ N)
      (next : ∀ i, Strategy V R α (N - c i) (Q i)) :
      Strategy V R α N (play G Q)

variable {P : Eval n α} {Q : α → Eval n β}

omit [Nonempty n] [Fintype n] in
theorem Strategy.cap (h : Strategy V R α N P) (hN : N ≤ M) : Strategy V R α M P := by
  induction h generalizing M with
  | endAt a => exact .endAt a
  | stage hk hg hc _ ih =>
    exact .stage hk hg (fun i => (hc i).trans hN)
      (fun i => ih i (Nat.sub_le_sub_right hN _))

omit [Nonempty n] [Fintype n] in
theorem Strategy.append (hp : Strategy V R α N P) (hq : ∀ a, Strategy V R β M (Q a)) :
    Strategy V R β (N + M) (bind P Q) := by
  induction hp with
  | endAt a => exact (hq a).cap (Nat.le_add_left _ _)
  | @stage Ω _ N k G c U hk hg hc _ ih =>
    have he (i) : N - c i + M = N + M - c i := by have := hc i; omega
    exact .stage (Q := fun i => bind (U i) Q) hk hg
      (fun i => (hc i).trans (Nat.le_add_right _ _))
      (fun i => (ih i).cap (he i).le)

omit [Nonempty n] [Fintype n] in
theorem Strategy.unit (hp : Strategy V R α N P) (hx : proc V X) (d : α → ℝ)
    (hd : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) : P X d ∈ Set.Icc (0:ℝ) 1 := by
  induction hp with
  | endAt a => exact hd _
  | stage _ hg _ _ ih => exact (hg.mass _ (fun _ => hx)).average ih

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
