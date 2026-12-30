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

public import Papers.quantum_learning_and_measurement.ResetBridgeSpread

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Kernel arithmetic for the six-order comparison

Fractions remain unnormalized. Every comparison reduces to one integer
inequality and is connected explicitly to its real interpretation.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


namespace Check


/-- Fields of `Q` for kernel arithmetic for the six-order comparison: `num`, `den`, `pos`. -/
structure Q where
  /-- `Q.num` has type `ℤ`. -/
  num : ℤ
  /-- `Q.den` has type `ℕ`. -/
  den : ℕ
  /-- `Q.pos` has type `0 < den`. -/
  pos : 0 < den

namespace Q

/-- `val` is given by `a.num / (a.den : ℝ)`. -/
def val (a : Q) : ℝ := a.num / (a.den : ℝ)

instance (n : ℕ) : OfNat Q n := ⟨⟨n,1,by decide⟩⟩

instance : Add Q := ⟨fun a b =>
  ⟨a.num*b.den+b.num*a.den,a.den*b.den,Nat.mul_pos a.pos b.pos⟩⟩

instance : Sub Q := ⟨fun a b =>
  ⟨a.num*b.den-b.num*a.den,a.den*b.den,Nat.mul_pos a.pos b.pos⟩⟩

instance : Mul Q := ⟨fun a b =>
  ⟨a.num*b.num,a.den*b.den,Nat.mul_pos a.pos b.pos⟩⟩

instance : Neg Q := ⟨fun a => ⟨-a.num,a.den,a.pos⟩⟩

/-- `sq` is given by `a*a`. -/
def sq (a : Q) := a*a

/-- `le` is given by `decide (a.num*b.den ≤ b.num*a.den)`. -/
def le (a b : Q) : Bool := decide (a.num*b.den ≤ b.num*a.den)
/-- `lt` is given by `decide (a.num*b.den < b.num*a.den)`. -/
def lt (a b : Q) : Bool := decide (a.num*b.den < b.num*a.den)
/-- `eq` is given by `decide (a.num*b.den = b.num*a.den)`. -/
def eq (a b : Q) : Bool := decide (a.num*b.den = b.num*a.den)

/-- `invPos` has type `Q` in kernel arithmetic for the six-order comparison. -/
def invPos (a : Q) : Q :=
  if h : 0 < a.num then ⟨a.den,a.num.toNat,by omega⟩ else 0

lemma den_pos (a : Q) : 0 < (a.den : ℝ) := Nat.cast_pos.mpr a.pos

@[simp] lemma nat_val (n : ℕ) : (OfNat.ofNat n : Q).val = (n:ℝ) := by
  change ((n:ℤ):ℝ)/(1:ℕ) = (n:ℝ)
  simp

@[simp] lemma add_val (a b : Q) : (a+b).val = a.val+b.val := by
  change (((a.num*b.den+b.num*a.den:ℤ):ℝ)/(a.den*b.den:ℕ)) = _
  push_cast
  rw [val,val]
  have ha := a.den_pos
  have hb := b.den_pos
  field_simp

@[simp] lemma sub_val (a b : Q) : (a-b).val = a.val-b.val := by
  change (((a.num*b.den-b.num*a.den:ℤ):ℝ)/(a.den*b.den:ℕ)) = _
  push_cast
  rw [val,val]
  have ha := a.den_pos
  have hb := b.den_pos
  field_simp

@[simp] lemma mul_val (a b : Q) : (a*b).val = a.val*b.val := by
  change (((a.num*b.num:ℤ):ℝ)/(a.den*b.den:ℕ)) = _
  push_cast
  rw [val,val,mul_div_mul_comm]

@[simp] lemma neg_val (a : Q) : (-a).val = -a.val := by
  change ((-a.num:ℤ):ℝ)/a.den = _
  rw [Int.cast_neg,neg_div,val]

@[simp] lemma sq_val (a : Q) : a.sq.val = a.val^2 := by rw [sq,mul_val,pow_two]

@[simp] lemma le_iff (a b : Q) : a.le b = true ↔ a.val ≤ b.val := by
  rw [le,decide_eq_true_eq,val,val,div_le_div_iff₀ a.den_pos b.den_pos,
    ← Int.cast_le (R := ℝ)]
  push_cast
  rfl

@[simp] lemma lt_iff (a b : Q) : a.lt b = true ↔ a.val < b.val := by
  rw [lt,decide_eq_true_eq,val,val,div_lt_div_iff₀ a.den_pos b.den_pos,
    ← Int.cast_lt (R := ℝ)]
  push_cast
  rfl

@[simp] lemma eq_iff (a b : Q) : a.eq b = true ↔ a.val = b.val := by
  rw [eq,decide_eq_true_eq,val,val,div_eq_div_iff a.den_pos.ne' b.den_pos.ne',
    ← Int.cast_inj (α := ℝ)]
  push_cast
  rfl

lemma inv_val {a : Q} (h : 0 < a.val) : a.invPos.val = 1/a.val := by
  have hp : 0 < a.num := by
    have hx := (lt_div_iff₀ a.den_pos).mp h
    rw [zero_mul] at hx
    exact Int.cast_pos.mp hx
  rw [invPos,dite_eq_left hp,val,val,one_div,inv_div]
  have hc := congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg hp.le)
  push_cast at hc
  simp [hc]

end Q
end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
