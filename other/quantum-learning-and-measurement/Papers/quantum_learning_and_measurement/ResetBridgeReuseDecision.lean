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

public import Papers.quantum_learning_and_measurement.ResetBridgeReuseVisit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Derivative of a bounded classical decision
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

open scoped Kronecker
open Precision

variable {α ι Ω : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype Ω]
  {L : Set (List ℕ)} {l : List ℕ} {P : Ω → Mat n → ℝ}


open Filter Topology

theorem signed {Q : Ω → ℝ → ℝ} (hp : Smooth Q) (ht : ∀ s, ∑ y, Q y s = 1)
    {d : Ω → ℝ} (hd : ∀ y, |d y| ≤ 1) :
    ∃ a, HasDerivAt (mean d Q) a 0 ∧ |a| ≤ √(StopFilter.information Q) := by
  refine ⟨_,hp.mean_deriv d,Real.le_sqrt_of_sq_le ?_⟩
  rw [sq_abs]
  apply (hp.score_product d).trans
  refine mul_le_of_le_one_left hp.information_nonneg ?_
  refine (Finset.sum_le_sum fun y _ => mul_le_of_le_one_left (hp.nonneg y 0) ?_).trans_eq (ht 0)
  exact (sq_le_one_iff_abs_le_one _).mpr (hd y)

omit [Fintype n] [Nonempty n] [DecidableEq n] in
lemma uncenter {d : Ω → ℝ} {a : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (h : HasDerivAt (mean d (record P X Y t)) a 0) :
    HasDerivAt (fun s => expect P d (blend X Y s)) a t := by
  have hc : HasDerivAt (mean d (record P X Y t)) a (t-t) := by rw [sub_self];exact h
  refine (hc.comp_sub_const t t).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have he : center t (Set.Ioo 0 1) (s-t) = s := by
    rw [center,add_sub_cancel,ite_eq_left hs]
  simp only [expect,mean,record,visit,Function.comp_apply,he]

theorem Downstream.derivative (h : Downstream V L P) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hl : ∀ l ∈ L, Declared.cost (localInfo V X Y t) l ≤ w)
    {d : Ω → ℝ} (hd : ∀ y, |d y| ≤ 1) :
    ∃ a, HasDerivAt (fun s => expect P d (blend X Y s)) a t ∧ |a| ≤ √w := by
  obtain ⟨hs,hn,he⟩ := h.information hv hx hy ht hl
  obtain ⟨a,ha,hb⟩ := signed hs hn hd
  exact ⟨a,uncenter ht ha,hb.trans (Real.sqrt_le_sqrt he)⟩

omit [Nonempty n] in
theorem Downstream.sign (hp : Downstream V L P) (hx : proc V X) (d : Ω → ℝ) :
    expect P (fun i => 2*d i-1) X = 2*expect P d X-1 := by
  simp only [expect,sub_mul,mul_assoc,one_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,(hp.law hx).2]

omit [Nonempty n] in
theorem Downstream.continuous_mean (hp : Downstream V L P) (X Y : Mat n) (d : Ω → ℝ) :
    Continuous (fun s => expect P d (blend X Y s)) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (hp.continuous X Y i)

end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
