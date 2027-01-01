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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthBudget

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One set of completions for all permissible words
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open WordFamily

variable {ι Ω : Type} {n : ι → Type} {R : Ω → Type} [Fintype Ω] [∀ w, Fintype (R w)]
  [∀ i, Fintype (n i)] [DecidableEq ι] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n}
  {H : ∀ w, R w → Mat (Row n (slots w))}
  {X Y : ∀ i, Mat (n i)}

variable [∀ i, Nonempty (n i)]

theorem enlarged_disk (h : Test slots S H) (hv : ∀ i, traceless (S i))
    {κ : ℝ} (hk : 0 < κ) (hm : ∀ w, Within (onWord (slots w) S) (onWord (slots w) X) (onWord (slots
        w) Y) κ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑ w, ∑ y, ‖(H w y * Stream.tensor
      (onWord (slots w) (fun i => line (X i) (Y i) κ z))).trace‖) ≤ Real.exp (7/16) := by
  let J := fun i => line (X i) (Y i) κ z
  let c := fun i => support (S i) (J i)
  have hd (i : ι) : dual (S i) (J i) (c i) := (support_duality (hv i) _).2.1
  have hc (i : ι) : 0 ≤ c i := by
    obtain ⟨a, b, _, _, ha, hb, _, _, _, he⟩ := hd i
    rw [← he]
    positivity
  refine common h hd (Real.exp_pos _).le fun w => ?_
  have hs : (∑ i : slots w, (c i - 1)) ≤ 7/16 :=
    support_bound (V := onWord (slots w) S)
      (X := onWord (slots w) X) (Y := onWord (slots w) Y)
      (fun i => hv i) hk
      (hm w) hz
  apply le_trans _ (Real.exp_le_exp.mpr hs)
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => hc i)
    fun i _ => by simpa only [sub_add_cancel] using Real.add_one_le_exp (c i - 1)

theorem exp_budget : Real.exp (7/16) ≤ Real.sqrt (12/5) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq, ← Real.exp_add, show (7/16:ℝ) + 7/16 = 7/8 by norm_num]
  have h := Real.exp_bound' (x := 7/8) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem exp_short : Real.exp (7/16) ≤ 31/20 := by
  exact exp_budget.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
