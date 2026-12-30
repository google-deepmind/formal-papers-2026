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

public import Papers.quantum_learning_and_measurement.StopBridgeWordOperations

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
variable {F : Flow D B Y} {S' : ℝ} {fresh : Bool} {cap : ℕ}

/-- `Packet` is given by `∀ i, WordForm (fun V => a V i ()) n`. -/
def Packet (a : Mat D → Col B) (n : ℕ) := ∀ i, WordForm (fun V => a V i ()) n

omit [DecidableEq D] [DecidableEq B] [Fintype B] in
theorem Packet.constant (a : Col B) : Packet (D:=D) (fun _ => a) 0 :=
  fun i => WordForm.constant (a i ())

omit [DecidableEq D] [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem Packet.act {a : Mat D → Col B} (h : Packet a n) (M : Matrix C B ℂ) :
    Packet (fun V => M * a V) n := by
  intro i
  simp only [Matrix.mul_apply]
  exact WordForm.sum fun j => (h j).scalar _

omit [DecidableEq D] in
theorem Packet.query {a : Mat D → Col (D × E)} (h : Packet a n) :
    Packet (fun V => extended E V * a V) (n+1) := by
  intro i
  simp only [Matrix.mul_apply,extended,kroneckerMap_apply]
  apply WordForm.sum
  intro j
  have hf := (h j).mul
    ((WordForm.entry i.1 j.1).scalar ((1:Mat E) i.2 j.2))
  convert hf using 1
  funext V
  ring

namespace Tree

variable (h : Tree D cap fresh S F)
include h

theorem packet {a : Mat D → Col B} (ha : Packet a n) (y : Y) :
    WordForm (fun V => F.run V (a V) y) (n + F.length y) := by
  induction h generalizing n with
  | read _ hm =>
    simpa only [Flow.read,add_zero] using ha.act _ y
  | branch _ hr _ ih =>
    obtain ⟨i,y⟩ := y
    exact ih i (ha.act _) y
  | call _ _ _ hw _ ih =>
    simp only [Flow.next]
    rw [show ∀ x : ℕ, n + (x + 1) = n + 1 + x by intro;omega]
    exact ih (ha.act _ |>.query) y

theorem words (a : Col B) : Expansion (fun V => F.run V a) F.length := by
  intro y
  simpa only [zero_add] using h.packet (Packet.constant a) y

theorem process {a : Col B} (ha : weight a = 1) {T : Y → ℝ}
    (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) :
    Noise.Process (fun V => F.run V a) F.length (fun J => F.output J (project a)) T :=
  ⟨h.words a,fun _ hj => h.valid.law hj ha,fun V _ => h.valid.pure V a,
    fun _ _ _ hv => h.valid.minor hv a,ht⟩

end Tree
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
