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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteVary

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open Finset
variable {B P κ Ω I D T A : Type}
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D]
  {n : ℕ} {ε η : ℝ}
  {H : Mat (Half B × P)} {ha : Admissible H}
  {t : Block.Tester Ω I (Mat D)} {w : Wires I (B × P) (Mat D)}
  {q : Coordinates (Half B × P) κ}
omit [Nonempty B] [Nonempty P]

variable {i j : I}

/-- `twoRest` is given by `w.pack ((univ.erase i).erase j) (fun _ => X)`. -/
def twoRest (w : Wires I (B × P) (Mat D)) (X : Mat (B × P)) (i j : I) :=
  w.pack ((univ.erase i).erase j) (fun _ => X)

lemma Independent.two (h : Independent t w) (hij : i ≠ j)
    {X Y Z : Mat (B × P)} (hx : Device X) (hy : Device Y) (hz : Device Z) :
    t.event univ (w.put i Y * (w.put j Z * twoRest w X i j)) = 1 := by
  let x k := if k = i then Y else if k = j then Z else X
  have he : w.pack ((univ.erase i).erase j) x = twoRest w X i j := by
    apply w.pack_congr
    intro k hk
    simp only [mem_erase,mem_univ,and_true] at hk
    simp only [x,ite_eq_right hk.2,ite_eq_right hk.1]
  have h₁ : ∀ k, Device (x k) := by
    intro k
    unfold x
    split_ifs <;> assumption
  have ht := h x h₁
  rw [w.pack_erase (mem_univ i),w.pack_erase
    (show j ∈ univ.erase i from mem_erase.mpr ⟨hij.symm,mem_univ _⟩),he] at ht
  simpa only [x,hij.symm,↓reduceIte] using ht

lemma Independent.double_zero (h : Independent t w) (hij : i ≠ j)
    {X : Mat (B × P)} (hx : Device X) (C E : Mat (Half B × P)) :
    t.event univ (w.put i ((split P (halves B)).signed C) *
      (w.put j ((split P (halves B)).signed E) * twoRest w X i j)) = 0 := by
  let R := twoRest w X i j
  let l (Y : Mat (B × P)) : Mat (B × P) →ₗ[ℂ] ℂ :=
    { toFun Z := t.event univ (w.put i Y * (w.put j Z * R))
      map_add' := by intros; rw [map_add,add_mul,mul_add,map_add]
      map_smul' := by intros; rw [map_smul,smul_mul_assoc,mul_smul_comm,map_smul]; rfl }
  have hh (Y) (hy : Device Y) : ∀ Z, Device Z → l Y Z = 1 :=
    fun _ hz => h.two hij hx hy hz
  let g : Mat (B × P) →ₗ[ℂ] ℂ :=
    { toFun Y := t.event univ (w.put i Y *
        (w.put j ((split P (halves B)).signed E) * R))
      map_add' := by intros; rw [map_add,add_mul,map_add]
      map_smul' := by intros; rw [map_smul,smul_mul_assoc,map_smul]; rfl }
  have hg (Y) (hy : Device Y) : g Y = 0 := tangent_complex (l Y) (hh Y hy) E
  exact tangent_complex g hg C

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
