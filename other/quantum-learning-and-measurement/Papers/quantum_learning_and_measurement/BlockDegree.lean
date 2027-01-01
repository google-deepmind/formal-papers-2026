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

public import Papers.quantum_learning_and_measurement.BlockNetwork
public import Mathlib.RingTheory.Finiteness.Subalgebra

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite-dimensional spaces of response functions

Use the restriction of the matrix-coordinate polynomials of degree at most n
to the physical last channels. The multiplication is pointwise. A finite set
of actual channels distinguishes any two functions in each space.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  {n m : ℕ}

/-- Abbreviation for `{X : Mat (B × P) // Device X}`. -/
abbrev Source (B P : Type u) [Fintype B] [DecidableEq P] :=
  {X : Mat (B × P) // Device X}

/-- `affine` is given by `Submodule.span ℂ (insert 1 (Set.range fun ij : (B × P) × (B × P) => fun
X : Source B P => X.val ij.1 ij.2))`. -/
def affine (B P : Type u) [Fintype B] [DecidableEq P] :
    Submodule ℂ (Source B P → ℂ) :=
  Submodule.span ℂ (insert 1 (Set.range fun ij : (B × P) × (B × P) =>
    fun X : Source B P => X.val ij.1 ij.2))

/-- `Degree` is given by `f ∈ affine B P ^ n`. -/
def Degree (n : ℕ) (f : Source B P → ℂ) : Prop := f ∈ affine B P ^ n

namespace Degree

variable {f g : Source B P → ℂ}

omit [DecidableEq B] [Fintype P] in
theorem one (n : ℕ) : Degree (B := B) (P := P) n 1 := by
  have ho : (1 : Source B P → ℂ) ∈ affine B P :=
    Submodule.subset_span (Set.mem_insert 1 _)
  simpa only [Degree, one_pow] using (affine B P).pow_mem_pow ho n

omit [DecidableEq B] [Fintype P] in
theorem entry (i j : B × P) : Degree 1 (fun X : Source B P => X.val i j) := by
  rw [Degree, pow_one]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)

omit [DecidableEq B] [Fintype P] in
theorem mul (hf : Degree n f) (hg : Degree m g) :
    Degree (n + m) (fun X => f X * g X) := by
  rw [Degree, pow_add]
  exact Submodule.mul_mem_mul hf hg

omit [DecidableEq B] [Fintype P] in
theorem mono (hf : Degree n f) (h : n ≤ m) : Degree m f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [Pi.one_apply, mul_one] using hf.mul (one k)

omit [DecidableEq B] [Fintype P] in
theorem left (hf : Degree n f) (a : ℂ) : Degree n (fun X => a * f X) :=
  (affine B P ^ n).smul_mem _ hf

omit [DecidableEq B] [Fintype P] in
theorem right (hf : Degree n f) (a : ℂ) : Degree n (fun X => f X * a) := by
  simp_rw [mul_comm _ a]
  exact hf.left a

omit [DecidableEq B] [Fintype P] in
theorem constant (n : ℕ) (a : ℂ) : Degree n (fun _ : Source B P => a) := by
  simpa only [Pi.one_apply, mul_one] using (one (B := B) (P := P) n).left a

omit [DecidableEq B] [Fintype P] in
theorem sum {ι : Type v} {s : Finset ι} {a : ι → Source B P → ℂ}
    (ha : ∀ i ∈ s, Degree n (a i)) : Degree n (fun X => ∑ i ∈ s, a i X) := by
  have hh := (affine B P ^ n).sum_mem (f := a) ha
  simp_rw [← Finset.sum_apply]
  exact hh

theorem finite (B P : Type u) [Fintype B] [Finite P] [DecidableEq P] (n : ℕ) :
    FiniteDimensional ℂ (affine B P ^ n : Submodule ℂ (Source B P → ℂ)) := by
  let _ := Fintype.ofFinite P
  exact Module.Finite.of_fg ((Submodule.fg_span ((Set.finite_range _).insert _)).pow _)

omit [DecidableEq B] in
omit [Fintype P] in
theorem probes [Finite P] (n : ℕ) :
    ∃ s : Finset (Source B P), ∀ f g : Source B P → ℂ,
      Degree n f → Degree n g → (∀ X ∈ s, f X = g X) → f = g := by
  let _ := Fintype.ofFinite P
  classical
  let V := affine B P ^ n
  have : FiniteDimensional ℂ V := finite B P n
  let ker (s : Finset (Source B P)) : Submodule ℂ V :=
    { carrier := {h | ∀ X ∈ s, h.val X = 0}
      add_mem' := fun ha hb X hx => by simp [ha X hx, hb X hx]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun a _ hh X hx => by simp [hh X hx] }
  obtain ⟨_, ⟨s, rfl⟩, hmin⟩ := wellFounded_lt.has_min _ (Set.range_nonempty ker)
  refine ⟨s, fun f g hf hg he => ?_⟩
  let h : V := ⟨f - g, V.sub_mem hf hg⟩
  have hh : h ∈ ker s := fun X hx => sub_eq_zero.mpr (he X hx)
  funext X
  have hl : ker (insert X s) ≤ ker s :=
    fun _ hk Y hy => hk Y (mem_insert_of_mem hy)
  have he' := hl.eq_of_not_lt (hmin _ ⟨insert X s, rfl⟩)
  rw [← he'] at hh
  exact sub_eq_zero.mp (hh X (mem_insert_self _ _))

end Degree
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
