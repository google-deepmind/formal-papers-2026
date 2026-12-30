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

public import Papers.quantum_learning_and_measurement.ResetBridgeFractions
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact rational coordinates of the repeated phase
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


namespace Check


/-- `pulse` in exact rational coordinates of the repeated phase. -/
def pulse : Angle where
  θ := 2*Real.arctan (94/19575)
  nonneg := mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (by norm_num))
  le := by
    linarith only [Real.arctan_le_self (by norm_num : (0:ℝ) ≤ 94/19575),Real.pi_gt_three]

lemma pulse_pos : 0 < pulse.θ := mul_pos (by norm_num) (Real.arctan_pos.mpr (by norm_num))

lemma pulse_short {n : ℕ} (h : n ≤ 86) : n*pulse.θ < Real.pi/2 := by
  have hh := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h : (n:ℝ) ≤ (86:ℕ)) pulse.nonneg
  simp only [pulse] at hh ⊢
  push_cast at hh
  linarith only [hh,Real.arctan_le_self (by norm_num : (0:ℝ) ≤ 94/19575),Real.pi_gt_three]

lemma pulse_circle (u : ℝ) :
    Real.cos (2*Real.arctan u) = X u ∧ Real.sin (2*Real.arctan u) = D u := by
  have hs := Real.tan_arctan u
  rw [Real.tan_eq_sin_div_cos,div_eq_iff (Real.cos_arctan_pos _).ne'] at hs
  have he := Real.cos_sq_add_sin_sq (Real.arctan u)
  rw [hs] at he
  rw [show 2*Real.arctan u = Real.arctan u + Real.arctan u by ring,
    Real.cos_add,Real.sin_add,hs,X,D]
  constructor <;> field_simp <;> nlinarith only [he,
    congrArg (fun t => u^2*t) he,congrArg (fun t => u*t) he]

/-- Fields of `Spin` for exact rational coordinates of the repeated phase: `c`, `s`, `d`, `pos`.
-/
structure Spin where
  /-- `Spin.c` has type `ℤ`. -/
  c : ℤ
  /-- `Spin.s` has type `ℤ`. -/
  s : ℤ
  /-- `Spin.d` has type `ℕ`. -/
  d : ℕ
  /-- `Spin.pos` has type `0 < d`. -/
  pos : 0 < d

/-- `Spin.cos` is given by `⟨a.c,a.d,a.pos⟩`. -/
def Spin.cos (a : Spin) : Q := ⟨a.c,a.d,a.pos⟩
/-- `Spin.sin` is given by `⟨a.s,a.d,a.pos⟩`. -/
def Spin.sin (a : Spin) : Q := ⟨a.s,a.d,a.pos⟩

/-- `base` has type `Spin` in exact rational coordinates of the repeated phase. -/
def base : Spin :=
  ⟨19575^2-94^2,2*94*19575,19575^2+94^2,by decide⟩

/-- `Spin.turn` is given by `⟨a.c*b.c-a.s*b.s,a.s*b.c+a.c*b.s,a.d*b.d,Nat.mul_pos a.pos b.pos⟩`.
-/
def Spin.turn (a b : Spin) : Spin :=
  ⟨a.c*b.c-a.s*b.s,a.s*b.c+a.c*b.s,a.d*b.d,Nat.mul_pos a.pos b.pos⟩

/-- `spin` in exact rational coordinates of the repeated phase. -/
def spin : ℕ → Spin
  | 0 => ⟨1,0,1,by decide⟩
  | n+1 => (spin n).turn base

lemma turn_cos (a b : Spin) :
    (a.turn b).cos.val = a.cos.val*b.cos.val-a.sin.val*b.sin.val := by
  simp only [Spin.turn,Spin.cos,Spin.sin,Q.val]
  push_cast
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div]

lemma turn_sin (a b : Spin) :
    (a.turn b).sin.val = a.sin.val*b.cos.val+a.cos.val*b.sin.val := by
  simp only [Spin.turn,Spin.cos,Spin.sin,Q.val]
  push_cast
  rw [div_mul_div_comm,div_mul_div_comm,← add_div]

lemma base_values : base.cos.val = Real.cos pulse.θ ∧ base.sin.val = Real.sin pulse.θ := by
  simp only [pulse,(pulse_circle _).1,(pulse_circle _).2]
  norm_num [base,Spin.cos,Spin.sin,Q.val,X,D]

theorem spin_values (n : ℕ) :
    (spin n).cos.val = Real.cos (n*pulse.θ) ∧ (spin n).sin.val = Real.sin (n*pulse.θ) := by
  induction n with
  | zero => norm_num [spin,Spin.cos,Spin.sin,Q.val]
  | succ n ih =>
    rw [spin,turn_cos,turn_sin,base_values.1,base_values.2,ih.1,ih.2,
      Nat.cast_add_one,add_mul,one_mul,Real.cos_add,Real.sin_add]
    exact ⟨rfl,rfl⟩

theorem k_value {n : ℕ} (h : n ≤ 86) : (spin n).cos.val = pulse.ks n := by
  rw [(spin_values _).1,Angle.ks,capped,min_eq_right (pulse_short h).le]

end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
