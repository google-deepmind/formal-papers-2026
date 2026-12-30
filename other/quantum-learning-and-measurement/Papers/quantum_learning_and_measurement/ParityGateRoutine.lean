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

public import Papers.quantum_learning_and_measurement.ParityGateColumns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One pass through the two named ports followed by a finite measurement
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- Fields of `Recipe` for one pass through the two named ports followed by a finite measurement:
`prep`, `step`, `read`, `init`, `mid`, `final`. -/
structure Recipe where
  /-- `Recipe.prep` has type `Col Port`. -/
  prep : Col Port
  /-- `Recipe.step` has type `Matrix Joint Port ℂ`. -/
  step : Matrix Joint Port ℂ
  /-- `Recipe.read` has type `Read → Matrix Unit Joint ℂ`. -/
  read : Read → Matrix Unit Joint ℂ
  /-- `Recipe.init` has type `prepᴴ * prep = 1`. -/
  init : prepᴴ * prep = 1
  /-- `Recipe.mid` has type `stepᴴ * step = 1`. -/
  mid : stepᴴ * step = 1
  /-- `Recipe.final` has type `∑ r, (read r)ᴴ * read r = 1`. -/
  final : ∑ r, (read r)ᴴ * read r = 1

/-- `Recipe.prob` is given by `mark (R.read r) (beam R.prep R.step k)`. -/
def Recipe.prob (R : Recipe) (k : Label) (r : Read) :=
  mark (R.read r) (beam R.prep R.step k)
/-- `Recipe.signed` is given by `response R.read (beam R.prep R.step k)`. -/
def Recipe.signed (R : Recipe) (k : Label) :=
  response R.read (beam R.prep R.step k)

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
  {s : Stage (n := n)} {p : Report n}

/-- Abbreviation for `fun _ => false`. -/
abbrev straight (n : ℕ) : Order n := fun _ => false
/-- `coin` is given by `fun a => (w a) • (1 : Mat Unit)`. -/
def coin (w : Assignment n → ℂ) : RegisterLaw n Unit := fun a => (w a) • (1 : Mat Unit)

lemma one_map [DecidableEq A] (K : Matrix B A ℂ) (hk : Kᴴ * K = 1) {ρ : RegisterLaw n A}
    (h : Lab n s (straight n) (active K ρ) p) : Lab n s (straight n) ρ p := by
  have he : collectPaths (fun _ : Unit => p) = p := by
    funext a g
    simp [collectPaths]
  rw [← he]
  exact .operate (fun _ : Unit => K) (by simp [hk]) _ (fun _ => h)

lemma forward (i : Fin n) (k : Bool) (hi : s i = beforeCall k)
    {ρ : RegisterLaw n (D × A)}
    (h : Lab n (Function.update s i (afterCall k)) (straight n)
      (fun a => onRegister (box (a i) k) (ρ a)) p) : Lab n s (straight n) ρ p := by
  refine .query i k false hi ?_
  have he : remember (straight n) i k false = straight n := by
    cases k
    · funext j
      by_cases hj : j = i <;> simp [remember,straight,hj]
    rfl
  unfold received
  rw [he]
  exact h

lemma coin_first (R : Recipe) (w : Assignment n → ℂ) (i : Fin n) :
    (fun a => onRegister (box (a i) false) (active R.prep (coin w) a)) =
      (fun a => put (w a) (applyGate (pair (a i)).1 R.prep)) := by
  funext a
  rw [active,coin,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  exact after_gate _ _ _

lemma coin_second (R : Recipe) (w : Assignment n → ℂ) (i : Fin n) :
    (fun a => onRegister (box (a i) true)
      (active R.step (fun x => put (w x) (applyGate (pair (x i)).1 R.prep)) a)) =
    (fun a => put (w a) (beam R.prep R.step (a i))) := by
  funext a
  rw [active,after_map]
  exact after_gate _ _ _

/-- `advancePair` is given by `Function.update (Function.update s i (afterCall false)) i
(afterCall true)`. -/
def advancePair (s : Stage (n := n)) (i : Fin n) :=
  Function.update (Function.update s i (afterCall false)) i (afterCall true)

theorem run_pair (R : Recipe) (w : Assignment n → ℂ) (i : Fin n) (hi : s i = .fresh)
    (q : Read → Report n)
    (hq : ∀ r, Lab n (advancePair s i) (straight n)
      (coin (fun a => w a * R.prob (a i) r)) (q r)) :
    Lab n s (straight n) (coin w) (collectPaths q) := by
  apply one_map R.prep R.init
  apply forward i false hi
  rw [coin_first]
  apply one_map R.step R.mid
  apply forward i true (by rw [Function.update_self]; rfl)
  rw [coin_second]
  refine .operate R.read R.final q (fun r => ?_)
  have he : active (R.read r) (fun a => put (w a) (beam R.prep R.step (a i))) =
      coin (fun a => w a * R.prob (a i) r) := by
    funext a
    exact mark_scalar (R.read r) (beam R.prep R.step (a i)) (w a)
  rw [he]
  exact hq r

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
