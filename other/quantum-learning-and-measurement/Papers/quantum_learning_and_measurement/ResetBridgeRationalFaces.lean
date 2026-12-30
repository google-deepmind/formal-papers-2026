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

public import Papers.quantum_learning_and_measurement.ResetBridgePulse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integer checks for deterministic and split continuation bounds
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


@[simp] lemma Q.zero : (0:Q).val = 0 := by simpa using Q.nat_val 0
@[simp] lemma Q.one : (1:Q).val = 1 := by simpa using Q.nat_val 1
@[simp] lemma Q.two : (2:Q).val = 2 := by simpa using Q.nat_val 2

/-- `Q.x` is given by `(1-q.sq)*(1+q.sq).invPos`. -/
def Q.x (q : Q) := (1-q.sq)*(1+q.sq).invPos
/-- `Q.d` is given by `(2*q)*(1+q.sq).invPos`. -/
def Q.d (q : Q) := (2*q)*(1+q.sq).invPos

@[simp] lemma Q.x_val (q : Q) : q.x.val = X q.val := by
  have hp : 0 < (1+q.sq).val := by simp only [add_val, one, sq_val]; positivity
  rw [Q.x,Q.mul_val,Q.inv_val hp]
  simp [X,div_eq_mul_inv]

@[simp] lemma Q.d_val (q : Q) : q.d.val = D q.val := by
  have hp : 0 < (1+q.sq).val := by simp only [add_val, one, sq_val]; positivity
  rw [Q.d,Q.mul_val,Q.inv_val hp]
  simp [D,div_eq_mul_inv]

/-- `factor` is given by `((l.map fun n => (spin n).cos)).foldr (· * ·) 1`. -/
def factor (l : List ℕ) : Q := ((l.map fun n => (spin n).cos)).foldr (· * ·) 1

lemma factor_val {l : List ℕ} (h : ∀ n ∈ l, n ≤ 86) :
    (factor l).val = Tree.product pulse l := by
  induction l with
  | nil => simp [factor,Tree.product]
  | cons n l ih =>
    change ((spin n).cos * factor l).val = pulse.ks n * Tree.product pulse l
    rw [Q.mul_val,k_value (h n List.mem_cons_self),ih fun i hi => h _ (List.mem_cons_of_mem _ hi)]

/-- Fields of `Cost` for integer checks for deterministic and split continuation bounds: `A`, `B`,
`E`. -/
structure Cost where
  /-- `Cost.A` has type `Q`. -/
  A : Q
  /-- `Cost.B` has type `Q`. -/
  B : Q
  /-- `Cost.E` has type `Q`. -/
  E : Q

namespace Cost

/-- `val` is given by `⟨f.A.val,f.B.val,f.E.val⟩`. -/
def val (f : Cost) : Face := ⟨f.A.val,f.B.val,f.E.val⟩

/-- `due` is given by `f.A-f.B*x-f.E*d`. -/
def due (f : Cost) (d x : Q) := f.A-f.B*x-f.E*d
/-- `pull` is given by `⟨f.A,f.B*k,f.E⟩`. -/
def pull (f : Cost) (k : Q) : Cost := ⟨f.A,f.B*k,f.E⟩

/-- `dominates` is given by `g.A.le f.A && ((f.B-g.B).sq+(f.E-g.E).sq+c.sq).le (f.A-g.A).sq`. -/
def dominates (f g : Cost) (c : Q) : Bool :=
  g.A.le f.A && ((f.B-g.B).sq+(f.E-g.E).sq+c.sq).le (f.A-g.A).sq

/-- `dual` is given by `(0:Q).le g.B && h.dominates f 0 && h.dominates (g.pull (spin n).cos)
(g.B*(spin n).sin)`. -/
def dual (f g h : Cost) (n : ℕ) : Bool :=
  (0:Q).le g.B && h.dominates f 0 &&
    h.dominates (g.pull (spin n).cos) (g.B*(spin n).sin)

/-- `tangent` has type `Bool` in integer checks for deterministic and split continuation bounds.
-/
def tangent (f : Cost) (l : List ℕ) : Bool :=
  let k := factor l
  (0:Q).lt k && (0:Q).le f.A && f.E.eq 0 && (k.sq+f.B.sq).le (f.A*k).sq

/-- `charge` is given by `(f.B*(b-a).sq).le (2*b.x*(f.due u.d u.x-h.due u.d ((spin j).cos*u.x)))`.
-/
def charge (f h : Cost) (j : ℕ) (a b u : Q) : Bool :=
  (f.B*(b-a).sq).le (2*b.x*(f.due u.d u.x-h.due u.d ((spin j).cos*u.x)))

@[simp] theorem due_val (f : Cost) (d x : Q) :
    (f.due d x).val = f.val.amount 1 d.val x.val := by
  simp [due,val,Face.amount]

@[simp] theorem pull_val (f : Cost) (k : Q) : (f.pull k).val = f.val.pull k.val := by
  simp [pull,val,Face.pull]

@[simp] theorem dominates_iff (f g : Cost) (c : Q) :
    f.dominates g c = true ↔ f.val.Dominates g.val c.val := by
  simp [dominates,Face.Dominates,val]

@[simp] theorem dual_iff (f g h : Cost) (n : ℕ) : f.dual g h n = true ↔
    Face.Dual (Real.cos (n*pulse.θ)) (Real.sin (n*pulse.θ)) f.val g.val h.val := by
  simp [dual,(spin_values n).1,(spin_values n).2,Face.Dual,and_assoc]
  rfl

theorem tangent_iff (f : Cost) (l : List ℕ) (h : ∀ n ∈ l, n ≤ 86) :
    f.tangent l = true ↔ Face.Tangent (Tree.product pulse l) f.val := by
  simp [tangent,Face.Tangent,val,factor_val h,and_assoc]

theorem charge_le {f h : Cost} {j : ℕ} (hj : j ≤ 86)
    {a b u : Q} (hb : 0 ≤ b.val) (hb' : b.val < 1) (he : f.charge h j a b u = true) :
    h.val.amount 1 (D u.val) (pulse.ks j*X u.val) ≤
      f.val.amount 1 (D u.val) (X u.val) - f.val.B*slack a.val b.val := by
  simp only [charge,Q.le_iff,Q.mul_val,Q.sq_val,Q.sub_val,Q.two,Q.x_val,Q.d_val,due_val,
    k_value hj] at he
  rw [le_sub_comm,slack,← mul_div_assoc,div_le_iff₀ (mul_pos (by norm_num) (X_pos hb hb'))]
  exact he.trans_eq (mul_comm _ _)

end Cost
end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
