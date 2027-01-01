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

public import Papers.quantum_learning_and_measurement.StopBridgeAngleSensor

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

/-- Abbreviation for `Repeat.gate.space × Repeat.gate.space`. -/
abbrev Slot := Repeat.gate.space × Repeat.gate.space
/-- Abbreviation for `Row (fun _ => Slot) (Tester.calls G i)`. -/
abbrev entry (G : Grid n) (i : Fin n) := Row (fun _ => Slot) (Tester.calls G i)

/-- `duration` is given by `G.b (i.val+1)`. -/
def duration (G : Grid n) (i : Fin n) := G.b (i.val+1)

/-- Fields of `Packet` for the companion construction: `active`, `offset`, `C`, `valid`. -/
structure Packet (G : Grid n) (β : Fin n → Type) [∀ i, Fintype (β i)] where
  /-- `Packet.active` has type `0 < n`. -/
  active : 0 < n
  /-- `Packet.offset` has type `ℝ`. -/
  offset : ℝ
  /-- `Packet.C` has type `∀ i, Operation (entry G i) (β i)`. -/
  C : ∀ i, Operation (entry G i) (β i)
  /-- `Packet.valid` has type `Prefix G (fun _ => Repeat.gate.slice) C`. -/
  valid : Prefix G (fun _ => Repeat.gate.slice) C

theorem sensor_slice (x : ℝ) : (around x).slice = Repeat.gate.slice := by
  unfold Gate.slice
  rfl

theorem centered_slice (x : ℝ) (G : Grid n) (ha : 0 < n) :
    (centered x G ha).slice = (fun _ => Repeat.gate.slice) := by
  funext i
  exact sensor_slice x

namespace Packet
variable (p : Packet G β)

/-- `out` is given by `outputAt G p.C (fun _ => Unitary.matrix (Repeat.gate.U (x-p.offset))) i`.
-/
def out (i : Fin n) (x : ℝ) :=
  outputAt G p.C (fun _ => Unitary.matrix (Repeat.gate.U (x-p.offset))) i

/-- `path` is given by `p.out i (θ+t)`. -/
def path (θ : ℝ) (i : Fin n) (t : ℝ) := p.out i (θ+t)

/-- `law` is given by `weights G p.C ((centered (θ-p.offset) G p.active).input 1 0)`. -/
def law (θ : ℝ) : ℕ → ℝ :=
  weights G p.C ((centered (θ-p.offset) G p.active).input 1 0)

omit [∀ i, DecidableEq (β i)] in
theorem periodic (i : Fin n) : Function.Periodic (p.out i) (2*π) := by
  intro x
  simp only [out,show x+2*π-p.offset = x-p.offset+2*π by ring,gate_periodic (x-p.offset)]

omit [∀ i, DecidableEq (β i)] in
theorem centered_path (θ : ℝ) (i : Fin n) :
    p.path θ i = fresh G p.C ((centered (θ-p.offset) G p.active).input 1) i := by
  funext t
  change outputAt G p.C (fun _ => Unitary.matrix (Repeat.gate.U (θ+t-p.offset))) i =
    outputAt G p.C (fun _ => Unitary.matrix (Repeat.gate.U (θ-p.offset+t • (1:ℝ)))) i
  rw [show θ-p.offset+t • (1:ℝ) = θ+t-p.offset by simp; ring]

omit [∀ i, DecidableEq (β i)] in
theorem regular (θ : ℝ) (i : Fin n) : Regular (p.path θ i) := by
  rw [p.centered_path]
  let b := centered (θ-p.offset) G p.active
  exact fresh_regular G p.C (f := b.input 1) (S := b.slice)
    (fun x j => (b.gates j).choi_proc 1 x) (fun j => (b.gates j).choi_deriv 1) i

omit [∀ i, DecidableEq (β i)] in
theorem total (θ t : ℝ) : ∑ i, mass (p.path θ i) t = 1 := by
  simp only [centered_path]
  let b := centered (θ-p.offset) G p.active
  have hv : Prefix G b.slice p.C := by
    dsimp only [b]
    rw [centered_slice]
    exact p.valid
  exact hv.normalized (f := b.input 1) (fun x j => (b.gates j).choi_proc 1 x) t

omit [∀ i, DecidableEq (β i)] in
theorem law_at (θ : ℝ) (i : Fin n) : p.law θ i = mass (p.path θ i) 0 := by
  rw [p.centered_path]
  exact weights_apply G p.C _ i

omit [∀ i, DecidableEq (β i)] in
theorem quantum (θ : ℝ) :
    IsLaw n (p.law θ) ∧ (∑ i, qfi (p.path θ i)) ≤ G.J (p.law θ) := by
  classical
  simp only [centered_path]
  let b := centered (θ-p.offset) G p.active
  have hv : Prefix G b.slice p.C := by
    dsimp only [b]
    rw [centered_slice]
    exact p.valid
  have hh := hv.quantum (f := b.input 1) (s := b.speed 1)
    (fun x j => (b.gates j).choi_proc 1 x) (fun j => (b.gates j).choi_deriv 1)
    (fun j => Classical.choice ((b.gates j).lift 1))
  exact ⟨hh.1,hh.2.trans_eq (centered_response _ _ _ _)⟩

end Packet
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
