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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthTarget
public import Papers.quantum_learning_and_measurement.PaperAuditFifthNetwork

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finding and decoding the best of the word-angle programs
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open WordFamily _root_.Papers.quantum_learning_and_measurement.Phase.Stream

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}

/-- Results of one linear objective per angle per sequence. -/
def Maximizes (slots : Ω → Finset ι) (S : Stream.Spaces n) (X Y : ∀ i, Mat (n i))
    (w : Ω) (j : Fin 32) (u : ℝ) (W : ∀ i : slots w, Mat (n i)) : Prop :=
  Ray (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) u W ∧
  ∀ v (k : Fin 32) r Z, Ray (onWord (slots v) S) (onWord (slots v) X)
    (onWord (slots v) Y) r Z →
    binaryObjective (onWord (slots v) X) (onWord (slots v) Y) (root32 k) Z ≤
      binaryObjective (onWord (slots w) X) (onWord (slots w) Y) (root32 j) W

variable [∀ i, Nonempty (n i)] [Fintype Ω] [Nonempty Ω]

omit [Fintype Ω] in
theorem optimum_exists [Finite Ω] (slots : Ω → Finset ι)
    (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    ∃ w j u W, Maximizes slots S X Y w j u W := by
  let _ := Fintype.ofFinite Ω
  choose r U hU hm using fun (v : Ω) (k : Fin 32) =>
    Ray.attained (V := onWord (slots v) S) (X := onWord (slots v) X) (Y := onWord (slots v) Y)
      (fun i => hv i) (fun i => hx i) (fun i => hy i) (root32 k)
  let score (p : Ω × Fin 32) := binaryObjective (onWord (slots p.1) X)
    (onWord (slots p.1) Y) (root32 p.2) (U p.1 p.2)
  obtain ⟨⟨w,j⟩,_,h⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  refine ⟨w,j,r w j,U w j,hU w j,?_⟩
  intro v k r' Z hz
  exact (hm v k r' Z hz).trans (h (v,k) (Finset.mem_univ _))

variable {w : Ω} {j : Fin 32} {u : ℝ} {W : ∀ i : slots w, Mat (n i)}

omit [∀ i, Nonempty (n i)] [Fintype Ω] [Nonempty Ω] in
theorem projected_max (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    (h : Maximizes slots S X Y w j u W)
    (v : Ω) (k : Fin 32) (Z : ∀ i : slots v, Mat (n i)) (hz : ∀ i : slots v, cross (S i) (Z i)) :
    projection (onWord (slots v) X) (onWord (slots v) Y) (root32 k) Z ≤
      projection (onWord (slots w) X) (onWord (slots w) Y) (root32 j) (u⁻¹ • W) := by
  have hm := h.2 v k _ _ (Ray.of_cross (fun i => hx i) (fun i => hy i) hz)
  rw [objective_at_scale] at hm
  conv_rhs => rw [← objective_at_scale, ← h.1.recover.2, smul_inv_smul₀ h.1.positive.ne']
  exact hm

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
