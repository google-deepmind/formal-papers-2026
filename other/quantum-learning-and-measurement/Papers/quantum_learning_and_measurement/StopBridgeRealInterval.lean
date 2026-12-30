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

public import Papers.quantum_learning_and_measurement.StopBridgeRealTurn

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

variable {B : Multiset ℕ} {flex : Bool}
  {α : Type} [Fintype α] [DecidableEq α] {X : ℝ → Mat α}

open Qubit
namespace Rotation
variable {r s u z : ℝ}


lemma cx_zero (x y : ℝ) : cx 0 x y = x := by simp [cx]
lemma cy_zero (x y : ℝ) : cy 0 x y = y := by simp [cy]

lemma cx_add (a b x y : ℝ) :
    cx b (cx a x y) (cy a x y) = cx (a+b) x y := by
  rw [cx,cx,cy,cx,add_div,Real.cos_add,Real.sin_add]
  ring

lemma cy_add (a b x y : ℝ) :
    cy b (cx a x y) (cy a x y) = cy (a+b) x y := by
  rw [cy,cx,cy,cy,add_div,Real.cos_add,Real.sin_add]
  ring

/-- `controls` is given by `fun _ => leg`. -/
def controls (G : Grid n) (hn : 0 < n) : (Repeat.block G hn).Controls := fun _ => leg

/-- `inputs` is given by `fun _ => Unitary.matrix (Repeat.gate.U θ)`. -/
def inputs (G : Grid n) (hn : 0 < n) (θ : ℝ) :
    Data (Repeat.block G hn).space := fun _ => Unitary.matrix (Repeat.gate.U θ)

variable {hn : 0 < n} {F : (Repeat.block G hn).StateMap}

theorem repeated (hf : F (inputs G hn θ) = ray x y) (j k : ℕ) :
    (Repeat.block G hn).run (controls G hn) F j k (inputs G hn θ) =
      ray (cx (k*θ) x y) (cy (k*θ) x y) := by
  induction k with
  | zero => simp only [Block.run,hf,Nat.cast_zero,zero_mul,cx_zero,cy_zero]
  | succ k ih =>
    simp only [Block.run,ih,Nat.cast_succ,add_mul,one_mul]
    rw [← cx_add,← cy_add]
    exact rotate _ _ _

theorem stretch (hf : F (inputs G hn θ) = ray x y) (j : ℕ) :
    (Repeat.block G hn).interval (controls G hn) F j (inputs G hn θ) =
      ray (cx ((G.b (j+1) - G.b j : ℕ)*θ) x y) (cy ((G.b (j+1) - G.b j : ℕ)*θ) x y) :=
  repeated hf _ _

/-- `emitted` is given by `(Repeat.block G hn).emit (controls G hn) (tail n q) t i (inputs G hn
θ)`. -/
def emitted (G : Grid n) (hn : 0 < n) (q : ℕ → ℝ) (t i : ℕ) (θ : ℝ) :=
  (Repeat.block G hn).emit (controls G hn) (tail n q) t i (inputs G hn θ)

theorem filters (G : Grid n) {q : ℕ → ℝ} {t : ℕ} (h : StopFilter.Last n q t) (a : ℝ) :
    ∃ p : Pulse G, ∀ i θ, p.out i θ = emitted G h.law.pos q t i (θ-a) := by
  obtain ⟨C,hc,he⟩ := (Repeat.block G h.law.pos).filters (controls G h.law.pos) h
  exact ⟨⟨h.law.pos,a,C,hc⟩,fun i θ => he i (θ-a)⟩

end Rotation
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
