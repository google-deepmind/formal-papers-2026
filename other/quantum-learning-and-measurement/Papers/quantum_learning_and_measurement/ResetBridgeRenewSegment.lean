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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewCurve

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}

omit [Nonempty A] in
lemma Future.sign (hp : Future V L P) (hx : proc V X) (d : Ω → ℝ) :
    expect P (fun i => 2*d i-1) X = 2*expect P d X-1 := by
  simp only [expect,_root_.sub_mul,_root_.mul_assoc,_root_.one_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,(hp.law hx).2]

omit [Nonempty A] in
theorem Future.integrate (h : Future V L P) (hx : proc V X) (hy : proc V Y)
    {S : ℝ} (hS : 0 ≤ S)
    (hl : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Smooth (record P X Y t) ∧
      (∀ s, ∑ y, record P X Y t y s = 1) ∧ StopFilter.information (record P X Y t) ≤ S / tau t)
    (hd : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) :
    |expect P d Y - expect P d X| ≤ √S := by
  let f := fun y => 2*d y - 1
  have hf : ∀ y, |f y| ≤ 1 := fun y =>
    abs_le.mpr ⟨by unfold f;linarith only [(hd y).1],by unfold f;linarith only [(hd y).2]⟩
  have hu (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      ∃ a, HasDerivAt (fun s => expect P f (blend X Y s)) a t ∧
        |a| ≤ √S / √(2 * min t (1-t)) + 2*0 := by
    rw [show (2:ℝ)*0 = 0 by norm_num,add_zero,← Real.sqrt_div hS]
    obtain ⟨hs,hn,he⟩ := hl t ht
    obtain ⟨a,ha,hb⟩ := signed hs hn hf
    exact ⟨a,uncenter ht ha,hb.trans (Real.sqrt_le_sqrt he)⟩
  have hc : Continuous (fun s => expect P f (blend X Y s)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (h.continuous X Y i)
  have hh := full_segment hc hu
  have e₁ : blend X Y 1 = Y := by simp [blend]
  have e₀ : blend X Y 0 = X := by simp [blend]
  rw [e₁,e₀,h.sign hy d,h.sign hx d,sub_sub_sub_cancel_right,
    ← _root_.mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),add_zero] at hh
  exact hh

theorem Future.segment (h : Future V L P) (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hs : Schedules m L) (hb : 0 < b) (hd : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) :
    |expect P d Y - expect P d X| ≤ min 1 (√(60 * price m b L) * proxy V X Y b) := by
  have hp := price_nonneg m b L
  refine le_min (h.trivial hx hy hd) ?_
  rw [← Real.sqrt_sq (proxy_nonneg V X Y b),← Real.sqrt_mul (by positivity)]
  refine h.integrate hx hy (by positivity) (fun t ht => ?_) hd
  obtain ⟨hs',hn,he⟩ := h.information hv hx hy ht hs hb
  refine ⟨hs',hn,he.trans ?_⟩
  have hc := calibrated hv hx hy ht hb
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 6)) hp).trans_eq (by ring)

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
