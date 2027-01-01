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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityCircuit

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
/-- `blank` is given by `(Fintype.card D : ℂ)⁻¹ • 1`. -/
def blank (D A : Type) [Fintype D] [DecidableEq D] [DecidableEq A] : Mat (Entry D A) :=
  (Fintype.card D : ℂ)⁻¹ • 1

theorem blank_positive (D A : Type) [Fintype D] [DecidableEq D] [DecidableEq A] :
    (blank D A).PosSemidef :=
  Matrix.PosSemidef.one.smul (by positivity)

theorem blank_valid [Nonempty D] : Admissible (blank D A) := by
  intro K hk Z
  have ht : K.trace = (Fintype.card D : ℂ) := by
    rw [← foldTrace K,hk.2,Matrix.trace_one]
  rw [blank,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_kronecker,
    ht,smul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem ignore [Nonempty D] (f : Θ → Mat D) (ks : List ℕ) (X : Θ → Mat A)
    (b : Ω) : ∃ P, Plan f Ω ks X P ∧ ∀ y, y ≠ b → ∀ θ, P y θ = 0 := by
  classical
  induction ks generalizing A with
  | nil =>
    let H (y : Ω) := if y = b then blank D A else 0
    have hh (y) : (H y).PosSemidef := by
      unfold H
      split
      · exact blank_positive _ _
      exact .zero
    have hn : Admissible (∑ y, H y) := by
      simpa [H] using (blank_valid (D:=D) (A:=A))
    exact ⟨_,final_effects hh hn,fun y hy θ => by simp [statistics,H,hy,rp]⟩
  | cons k ks ih =>
    obtain ⟨T,hT⟩ := readout_exists (blank_positive D A)
    have hv : Valid (fun _ : Unit => T) := by
      rw [Valid,Fintype.sum_unique,hT]
      exact blank_valid
    obtain ⟨P,hp,he⟩ := ih (evaluated f X T)
    have hh := Plan.step_width (k:=k) hv (fun _ => by simp)
      (fun _ => inferInstance) (Q:=fun _ => P) (fun _ => hp)
    exact ⟨_,hh,fun y hy θ => by simpa [marginal] using he y hy θ⟩

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
