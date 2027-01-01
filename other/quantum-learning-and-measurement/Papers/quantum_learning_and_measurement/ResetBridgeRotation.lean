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

public import Papers.quantum_learning_and_measurement.ResetBridgeOperationalRatio

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Repeated calls on an arbitrary surviving Gram matrix
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram

variable {G S T : Gram} {γ : Angle} {n : ℕ}


/-- `calls` in repeated calls on an arbitrary surviving Gram matrix. -/
def calls (G : Gram) (γ : Angle) : ℕ → Gram
  | 0 => G
  | n+1 => (G.calls γ n).step γ

lemma calls_left (G : Gram) (γ : Angle) (n : ℕ) : (G.calls γ n).a = G.a := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

lemma calls_right (G : Gram) (γ : Angle) (n : ℕ) : (G.calls γ n).b = G.b := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

lemma calls_covers (h : G.Covers S) (γ : Angle) (n : ℕ) :
    (G.calls γ n).Covers (S.calls γ n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.step _

lemma calls_fresh (γ : Angle) (n : ℕ) : (fresh.calls γ n).c = capped (n*γ.θ) := by
  induction n with
  | zero =>
    change (1:ℝ) = _
    simp [capped,min_eq_right Real.pi_div_two_pos.le]
  | succ n ih =>
    have hn := γ.nonneg
    rw [calls]
    change (fresh.calls γ n).cut γ = _
    rw [cut,calls_left,calls_right,ih,Nat.cast_add_one,add_mul,one_mul]
    change max 0 (_ - Real.sqrt (1*1-_) * _) = _
    rw [one_mul]
    exact capped_add (by positivity) γ

lemma turn_composition (x r k s : ℝ) (γ : Angle) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hk : 0 ≤ k) (hs : 0 ≤ s) (h : k ^ 2 + s ^ 2 = 1) :
    let y := max 0 (x*k-r*s)
    max 0 (y*γ.k - Real.sqrt (x^2+r^2-y^2)*γ.s) =
      max 0 (x*(k*γ.k-s*γ.s)-r*(s*γ.k+k*γ.s)) := by
  have hp : 0 ≤ x*s+r*k := by positivity
  have he : x*(k*γ.k-s*γ.s)-r*(s*γ.k+k*γ.s) =
      (x*k-r*s)*γ.k-(x*s+r*k)*γ.s := by ring
  dsimp only
  rw [he]
  rcases le_total (x*k-r*s) 0 with h₁|h₁
  · rw [max_eq_left h₁,zero_mul,
      max_eq_left (sub_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) γ.hs)),
      max_eq_left (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg h₁ γ.hk).trans
        (mul_nonneg hp γ.hs)))]
  · rw [max_eq_right h₁,show x^2+r^2-(x*k-r*s)^2 = (x*s+r*k)^2 by
      linarith only [congrArg (fun t => (x^2+r^2)*t) h],Real.sqrt_sq hp]

theorem calls_formula (G : Gram) (γ : Angle) (n : ℕ) (hl : n * γ.θ ≤ Real.pi / 2) :
    (G.calls γ n).c = max 0 (G.c*Real.cos (n*γ.θ) -
      Real.sqrt (G.a*G.b-G.c^2)*Real.sin (n*γ.θ)) := by
  induction n with
  | zero => simp [calls,max_eq_right G.hc]
  | succ n ih =>
    rw [Nat.cast_add_one,add_mul,one_mul] at hl ⊢
    have hn : n*γ.θ ≤ Real.pi/2 := (le_add_of_nonneg_right γ.nonneg).trans hl
    let a : Angle := ⟨n*γ.θ,mul_nonneg (by positivity) γ.nonneg,hn⟩
    have h := turn_composition G.c (Real.sqrt (G.a*G.b-G.c^2)) a.k a.s γ
      G.hc (Real.sqrt_nonneg _) a.hk a.hs a.unit
    rw [Real.sq_sqrt (sub_nonneg.mpr G.bound),add_sub_cancel] at h
    rw [Real.cos_add,Real.sin_add,calls,step]
    simp only [cut,calls_left,calls_right,ih hn]
    exact h

end Gram
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
