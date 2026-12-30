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

public import Papers.quantum_learning_and_measurement.RetryKets

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A sequential program whose controls receive no noise flag

A known laboratory operation can branch on a recorded outcome. An oracle
call has exactly one continuation. The substitution and its Kraus index
are summed out in the value function before the continuation can act.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

/-- Circuit in the companion construction. -/
inductive Circuit (n : ℕ) (A : Type) : Type 1 where
  | reply (a : A)
  | perform {I : Type} [Fintype I] (K : I → Op) (h : valid K)
      (next : I → Circuit n A)
  | ask (i : Fin n) (turn : Fin 3) (next : Circuit n A)

variable {n : ℕ} {A B J : Type} [Fintype J]

namespace Circuit

/-- In addition to the calls consumed here, leave at least hold(a)
further calls on every path that gives answer a. -/
def fits (hold : A → ℕ) : Circuit n A → ℕ → Prop
  | .reply a, q => hold a ≤ q
  | @Circuit.perform _ _ _ _ _ _ next, q => ∀ j, fits hold (next j) q
  | .ask _ _ next, q => 1 ≤ q ∧ fits hold next (q-1)

/-- `val` is given by `inst; ∑ j : I, val F p z (next j) (K j * v) f | .ask i t next, v, f =>
(1-p) * val F p z next (tick (z i) * v) f + p * ∑ j, val F p z next (F.op i t (z i) j * v) f`. -/
def val (F : Substitution n J) (p : ℝ) (z : Answers n) :
    Circuit n A → Ket → (A → ℝ) → ℝ
  | .reply a, v, f => weight v * f a
  | @Circuit.perform _ _ I inst K _ next, v, f => letI := inst; ∑ j : I, val F p z (next j) (K j *
      v) f
  | .ask i t next, v, f => (1-p) * val F p z next (tick (z i) * v) f +
      p * ∑ j, val F p z next (F.op i t (z i) j * v) f

/-- `bind` in the companion construction. -/
def bind (next : A → Circuit n B) : Circuit n A → Circuit n B
  | .reply a => .perform reset reset_valid (fun _ => next a)
  | @Circuit.perform _ _ I inst K h children => @Circuit.perform n B I inst K h (fun j =>
      bind next (children j))
  | .ask i t child => .ask i t (bind next child)

theorem fits_more (C : Circuit n A) (hold : A → ℕ) {q r : ℕ}
    (h : fits hold C q) (hr : q ≤ r) : fits hold C r := by
  induction C generalizing q r with
  | reply a => exact le_trans h hr
  | perform K hk children ih => exact fun j => ih j (h j) hr
  | ask i t child ih => exact ⟨le_trans h.1 hr,ih h.2 (Nat.sub_le_sub_right hr _)⟩

theorem fits_bind (C : Circuit n A) (next : A → Circuit n B)
    (hold : A → ℕ) (after : B → ℕ) {q : ℕ} (h : fits hold C q)
    (hg : ∀ a, fits after (next a) (hold a)) :
    fits after (bind next C) q := by
  induction C generalizing q with
  | reply a => exact fun _ => fits_more _ _ (hg a) h
  | perform K hk children ih => exact fun j => ih j (h j)
  | ask i t child ih => exact ⟨h.1,ih h.2⟩

variable (F : Substitution n J) (p : ℝ) (z : Answers n)

lemma val_scale (C : Circuit n A) (v : Ket) (f : A → ℝ) (c : ℂ) :
    val F p z C (c • v) f = Complex.normSq c * val F p z C v f := by
  induction C generalizing v with
  | reply a => rw [val,val,weight_scale,mul_assoc]
  | perform K hk children ih =>
    simp only [val,Matrix.mul_smul,ih,Finset.mul_sum]
  | ask i t child ih =>
    simp only [val,Matrix.mul_smul,ih,← Finset.mul_sum]
    ring

lemma val_const (C : Circuit n A) (v : Ket) (c : ℝ) :
    val F p z C v (fun _ => c) = weight v * c := by
  induction C generalizing v with
  | reply a => rfl
  | perform K hk children ih => simp only [val,ih,← Finset.sum_mul,weight_inst hk]
  | ask i t child ih =>
    simp only [val,ih,weight_op (tick_valid _),← Finset.sum_mul,weight_inst (F.ok _ _ _)]
    ring

lemma val_bind (C : Circuit n A) (next : A → Circuit n B) (v : Ket) (f : B → ℝ) :
    val F p z (bind next C) v f = val F p z C v (fun a => val F p z (next a) seed f) := by
  induction C generalizing v with
  | reply a =>
    simp only [bind,val,reset_acts,val_scale F p z,← Finset.sum_mul,weight_sum]
  | perform K hk children ih => simp only [bind,val,ih]
  | ask i t child ih => simp only [bind,val,ih]

lemma val_add (C : Circuit n A) (v : Ket) (f g : A → ℝ) :
    val F p z C v (fun a => f a + g a) = val F p z C v f + val F p z C v g := by
  induction C generalizing v with
  | reply a => rw [val,val,val,mul_add]
  | perform K hk children ih => simp only [val,ih,Finset.sum_add_distrib]
  | ask i t child ih =>
    simp only [val,ih,Finset.sum_add_distrib]
    ring

lemma val_mul (C : Circuit n A) (v : Ket) (f : A → ℝ) (c : ℝ) :
    val F p z C v (fun a => f a * c) = val F p z C v f * c := by
  induction C generalizing v with
  | reply a => rw [val,val,mul_assoc]
  | perform K hk children ih => simp only [val,ih,Finset.sum_mul]
  | ask i t child ih =>
    simp only [val,ih,← Finset.sum_mul]
    ring

lemma val_mono {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (C : Circuit n A) (v : Ket) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    val F p z C v f ≤ val F p z C v g := by
  induction C generalizing v with
  | reply a => exact mul_le_mul_of_nonneg_left (h a) (weight_nonneg v)
  | perform K hk children ih => exact Finset.sum_le_sum fun j _ => ih j _
  | ask i t child ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => ih _) hp.1)

end Circuit

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
