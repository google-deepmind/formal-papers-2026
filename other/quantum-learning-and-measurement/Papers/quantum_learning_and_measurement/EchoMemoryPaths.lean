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

public import Papers.quantum_learning_and_measurement.EchoMemoryCut

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite, classically adapted Kraus paths

A stage takes one fresh query and emits one refined outcome. Its matrix
is linear in the query matrix. Its normalization rule includes arbitrary
finite Kraus representations of a scaled trace-preserving query.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {n a b d ω ι : Type} {m : ℕ} {η : ω → Type}

/-- Abbreviation for `ω → Mat n →ₗ[ℂ] Matrix b a ℂ`. -/
abbrev Action (n a b ω : Type) := ω → Mat n →ₗ[ℂ] Matrix b a ℂ
/-- Abbreviation for `(Fin m → Mat n) → ω → Matrix b a ℂ`. -/
abbrev Paths (n a b ω : Type) (m : ℕ) :=
  (Fin m → Mat n) → ω → Matrix b a ℂ

/-- `last` is given by `fun Q h => L h (Q 0)`. -/
def last (L : Action n a b ω) : Paths n a b ω 1 := fun Q h => L h (Q 0)

/-- `prepend` is given by `fun Q p => R p.1 (fun j => Q j.succ) p.2 * L p.1 (Q 0)`. -/
def prepend [Fintype d] (L : Action n a d ω)
    (R : ∀ x, Paths n d b (η x) m) : Paths n a b (Σ x, η x) (m+1) :=
  fun Q p => R p.1 (fun j => Q j.succ) p.2 * L p.1 (Q 0)

variable [Fintype n] [DecidableEq n]

/-- `Stage` is given by `∀ {ι : Type} [Fintype ι] (Z : ι → Mat n) (c : ℂ), (∑ i, (Z i)ᴴ * Z i) = c
• (1 : Mat n) → (∑ i, ∑ x, (L x (Z i))ᴴ * L x (Z i)) = c • (1 : Mat a)`. -/
def Stage [DecidableEq a] [Fintype b] [Fintype ω] (L : Action n a b ω) : Prop :=
  ∀ {ι : Type} [Fintype ι] (Z : ι → Mat n) (c : ℂ), (∑ i, (Z i)ᴴ * Z i) = c • (1 : Mat n) →
    (∑ i, ∑ x, (L x (Z i))ᴴ * L x (Z i)) = c • (1 : Mat a)

/-- The first action emits a classical label x. The entire remaining circuit
may depend on x. Its first quantum register has at most budget levels.
The last action releases the final output, which has no such bound. -/
inductive Runs (n b : Type) [Fintype n] [DecidableEq n] [Fintype b] (budget : ℕ) :
    {a ω : Type} → [Fintype a] → [DecidableEq a] → [Fintype ω] → {m : ℕ} →
    Paths n a b ω m → Prop where
  | finish {a ω : Type} [Fintype a] [DecidableEq a] [Fintype ω]
      {L : Action n a b ω} (hL : Stage L) : Runs n b budget (last L)
  | step {a d ω : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
      [Fintype ω] {η : ω → Type} [∀ x, Fintype (η x)] {m : ℕ}
      {L : Action n a d ω} {R : ∀ x, Paths n d b (η x) m}
      (hd : Fintype.card d ≤ budget) (hL : Stage L) (hR : ∀ x, Runs n b budget (R x)) :
      Runs n b budget (prepend L R)

/-- Identity at all slots except j. -/
def place (j : Fin m) (Z : Mat n) : Fin m → Mat n := fun k => if k = j then Z else 1

omit [Fintype n] in
lemma place_head (Z : Mat n) : place (0 : Fin (m+1)) Z 0 = Z := ite_eq_left rfl

omit [Fintype n] in
lemma place_tail (Z : Mat n) :
    (fun k : Fin m => place (0 : Fin (m+1)) Z k.succ) = fun _ => 1 := by
  funext k
  exact ite_eq_right (Fin.succ_ne_zero k)

omit [Fintype n] in
lemma place_succ_head (j : Fin m) (Z : Mat n) : place j.succ Z 0 = 1 :=
  ite_eq_right (Ne.symm (Fin.succ_ne_zero j))

omit [Fintype n] in
lemma place_succ_tail (j : Fin m) (Z : Mat n) :
    (fun k : Fin m => place j.succ Z k.succ) = place j Z := by
  funext k
  simp [place]

variable [Fintype a] [DecidableEq a] [Fintype b] [Fintype ω] {L : Action n a b ω}

omit [Fintype a] in
lemma Stage.nominal [Finite a] (hL : Stage L) :
    (∑ x, (L x 1)ᴴ * L x 1) = 1 := by
  let _ := Fintype.ofFinite a
  simpa using hL (fun _ : Unit => 1) 1 (by simp)

variable {budget : ℕ} {K : Paths n a b ω m}

theorem Runs.positive (hk : Runs n b budget K) : 0 < m := by
  cases hk <;> exact Nat.succ_pos _


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
