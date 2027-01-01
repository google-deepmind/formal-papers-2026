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

public import Papers.quantum_learning_and_measurement.BlockAlgebra
public import Mathlib.Data.Finset.NoncommProd

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Products over labelled specimens

Commutation on disjoint slots makes the product independent of enumeration.
At three distinct sites, the global square-root sandwich can be evaluated as
three local sandwiches with the baseline process at every remaining site.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]

namespace Wires

variable (w : Wires I D A)

/-- `pack` is given by `s.noncommProd (fun i => w.put i (x i)) (fun _ _ _ _ h => w.disjoint h _
_)`. -/
def pack (s : Finset I) (x : I → Mat D) : A :=
  s.noncommProd (fun i => w.put i (x i)) (fun _ _ _ _ h => w.disjoint h _ _)

theorem pack_congr {s : Finset I} {x y : I → Mat D} (h : ∀ i ∈ s, x i = y i) :
    w.pack s x = w.pack s y := by
  exact noncommProd_congr rfl (fun i hi => congrArg (w.put i) (h i hi)) _

@[simp] theorem pack_empty (x : I → Mat D) : w.pack ∅ x = 1 := noncommProd_empty _ _

theorem pack_insert [DecidableEq I] {i : I} {s : Finset I} (hi : i ∉ s) (x : I → Mat D) :
    w.pack (insert i s) x = w.put i (x i) * w.pack s x :=
  noncommProd_insert_of_notMem _ _ _ _ hi

theorem pack_erase [DecidableEq I] {i : I} {s : Finset I} (hi : i ∈ s) (x : I → Mat D) :
    w.pack s x = w.put i (x i) * w.pack (s.erase i) x :=
  (mul_noncommProd_erase _ hi _ _).symm

theorem pack_disjoint {i : I} {s : Finset I} (hi : i ∉ s) (x : I → Mat D) (M : Mat D) :
    Commute (w.put i M) (w.pack s x) := by
  apply Finset.noncommProd_commute
  exact fun j hj => w.disjoint (fun h : i = j => hi (h.symm ▸ hj)) _ _

theorem pack_mul (s : Finset I) (x y : I → Mat D) :
    w.pack s x * w.pack s y = w.pack s (fun i => x i * y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [pack_insert w hi, pack_insert w hi, pack_insert w hi,
      (w.pack_disjoint hi x (y i)).symm.mul_mul_mul_comm, ih, map_mul]

theorem star_pack (s : Finset I) (x : I → Mat D) :
    star (w.pack s x) = w.pack s (fun i => star (x i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [pack_insert w hi, pack_insert w hi, star_mul, (w.pack_disjoint hi _ _).eq, ih, map_star]

@[simp] theorem pack_one (s : Finset I) : w.pack s (fun _ => 1) = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [pack_insert w hi, ih, map_one, one_mul]

variable [Fintype I]

/-- `power` is given by `w.pack univ fun _ => M`. -/
def power (M : Mat D) : A := w.pack univ fun _ => M

theorem power_mul (M N : Mat D) : w.power M * w.power N = w.power (M * N) :=
  w.pack_mul _ _ _

theorem power_star (M : Mat D) : star (w.power M) = w.power (star M) :=
  w.star_pack _ _

theorem power_self {M : Mat D} (hM : IsSelfAdjoint M) : IsSelfAdjoint (w.power M) := by
  unfold IsSelfAdjoint
  rw [power_star, hM.star_eq]

@[simp] theorem power_one : w.power 1 = 1 := w.pack_one _

variable [DecidableEq I]

/-- `sparse` is given by `if j = i then M else 1`. -/
def sparse (i : I) (M : Mat D) (j : I) : Mat D := if j = i then M else 1

theorem pack_sparse (i : I) (M : Mat D) :
    w.pack univ (sparse i M) = w.put i M := by
  rw [pack_erase w (mem_univ i)]
  have h : w.pack (univ.erase i) (sparse i M) = 1 :=
    (w.pack_congr (y := fun _ => 1) fun _ hx => ite_eq_right (mem_erase.mp hx).1).trans (w.pack_one
        _)
  simp only [h, sparse, ↓reduceIte, mul_one]

/-- `triple` is given by `w.put i M * w.put j B * w.put l C * w.pack (((univ.erase i).erase
j).erase l) (fun _ => X)`. -/
def triple (X : Mat D) (i j l : I) (M B C : Mat D) : A :=
  w.put i M * w.put j B * w.put l C *
    w.pack (((univ.erase i).erase j).erase l) (fun _ => X)

theorem sandwich_triple (S : Mat D) {i j l : I} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (M B C : Mat D) :
    w.power S * (w.put i M * w.put j B * w.put l C) * w.power S =
      w.triple (S * S) i j l (S * M * S) (S * B * S) (S * C * S) := by
  rw [← pack_sparse w i M, ← pack_sparse w j B, ← pack_sparse w l C]
  simp only [power, pack_mul]
  rw [pack_erase w (mem_univ i), pack_erase w (show j ∈ univ.erase i by simp [hij.symm]),
    pack_erase w (show l ∈ (univ.erase i).erase j by simp [hil.symm, hjl.symm])]
  simp only [triple, sparse, hij, hil, hjl, hij.symm, hil.symm, hjl.symm, ↓reduceIte,
    one_mul, mul_one, mul_assoc]
  congr 1
  congr 1
  congr 1
  apply pack_congr
  intro k hk
  simp only [mem_erase, mem_univ, and_true] at hk
  simp [hk.1, hk.2.1, hk.2.2]

end Wires

namespace Model

variable (m : Model D d)

/-- The (unwhitened) local process at which the information is evaluated. -/
def X : Mat D := m.S * m.S

theorem X_nonneg : 0 ≤ m.X := m.selfS.mul_self_nonneg

theorem unwhiten (M : Mat D) : m.S * m.whiten M * m.S = M := by
  change m.S * (m.L * M * m.L) * m.S = M
  rw [← mul_assoc, ← mul_assoc, m.cancel', one_mul, mul_assoc, m.cancel, mul_one]

theorem sandwich_tangent (B : Mat d) : m.S * m.tangent B * m.S = m.signed B :=
  m.unwhiten _

end Model


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
