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

public import Papers.quantum_learning_and_measurement.RetryCircuit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A fault bound at the clean expected number of calls

A path that finishes with a further call reserved does not pay the price
of a fault in that unused call. No assumption about the replacement
operations beyond trace preservation is used.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

namespace Circuit

variable {n : ℕ} {A J : Type} [Fintype J] (F : Substitution n J) (z : Answers n)

lemma val_clean (i : Fin n) (t : Fin 3) (C : Circuit n A) (v : Ket) (f : A → ℝ) :
    val F 0 z (.ask i t C) v f = val F 0 z C (tick (z i) * v) f := by simp [val]

lemma val_range {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (C : Circuit n A) (v : Ket) {f : A → ℝ} (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    val F p z C v f ∈ Set.Icc (0:ℝ) (weight v) := by
  constructor
  · have h := val_mono F z hp C v (f:=fun _ => 0) (fun a => (hf a).1)
    rwa [val_const,mul_zero] at h
  have h := val_mono F z hp C v (g:=fun _ => 1) (fun a => (hf a).2)
  rwa [val_const,mul_one] at h

theorem damage {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (C : Circuit n A) (v : Ket) {f : A → ℝ} (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (hold : A → ℕ) {q : ℕ} (h : fits hold C q) :
    val F p z C v f ≤ val F 0 z C v (fun a => f a + p*((q:ℝ)-hold a)) := by
  induction C generalizing q v with
  | reply a =>
    rw [val,val]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
    have hq : hold a ≤ q := h
    exact le_add_of_nonneg_right (mul_nonneg hp.1 (sub_nonneg.mpr (by exact_mod_cast hq)))
  | perform K hk children ih =>
    rw [val,val]
    exact Finset.sum_le_sum fun j _ => ih j _ (h j)
  | ask i t child ih =>
    have hq : 1 ≤ q := h.1
    have he : (fun a => f a + p*((q:ℝ)-hold a)) =
        (fun a => f a + p*(((q-1:ℕ):ℝ)-hold a) + p) := by
      funext a
      rw [Nat.cast_sub hq,Nat.cast_one]
      ring
    rw [val,val_clean,he,val_add _ _ _ _ _ _ (fun _ => p),val_const,
      weight_op (tick_valid _)]
    have hg := (val_range F z hp child (tick (z i)*v) hf).1
    have hfault : (∑ j, val F p z child (F.op i t (z i) j * v) f) ≤ weight v := by
      conv_rhs => rw [← weight_inst (F.ok i t (z i)) v]
      exact Finset.sum_le_sum fun j _ => (val_range F z hp child _ hf).2
    refine add_le_add ((mul_le_of_le_one_left hg (sub_le_self _ hp.1)).trans (ih _ h.2)) ?_
    exact (mul_le_mul_of_nonneg_left hfault hp.1).trans_eq (mul_comm _ _)

end Circuit

lemma noise_range : noise ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num [noise]

lemma noise_price : Pooled.fault = noise := by norm_num [Pooled.fault,noise]

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
