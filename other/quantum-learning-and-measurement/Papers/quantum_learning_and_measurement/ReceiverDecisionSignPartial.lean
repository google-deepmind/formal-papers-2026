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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignProtocol

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# How far apart can the two signs be while the experiment is running?
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {c : E → E → ℝ} {P : Segment E H}

theorem signs_open (hP : AffineDrive P)
    (r : AffineRun E H (fun z => P.state z 0) c) {x h : E}
    (hc : c (x + h) x + cost P (x + h) x ≤ π / 2) {t : ℝ} (ht : t ∈ Icc 0 P.time) :
    ‖P.state (x+h) t-P.state (x-h) t‖ ≤
    2*Real.sin (c (x+h) x + expense P t (x+h) x) := by
  obtain ⟨hu,hb⟩ := run_bound (stop_partway ht (affine_run r))
  have he : c (x+h) x + expense P t (x+h) x ≤ π/2 :=
    (add_le_add_right (expense_le hP _ _ ht) _).trans hc
  have hp := add_nonneg (affine_pos r (x+h) x) (expense_pos hP (x+h) x ht)
  have how (a b : ℝ) : ‖P.state (x+a • h) t - P.state (x+b • h) t‖ ≤
      |a-b| * (c (x+h) x + expense P t (x+h) x) := by
    refine (hb (x+a • h) (x+b • h)).trans_eq ?_
    rw [affine_lines r x h a b,expense_lines hP t x h a b,mul_add]
  have hr := opposite_chord (u:=fun a : ℝ => P.state (x+a • h) t)
    hp he (fun _ => hu _) how
  simpa only [one_smul,neg_smul,sub_eq_add_neg] using hr

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem energy_bound (P : Segment E H) (x y : E) (t : ℝ)
    (ht : t ∈ Icc 0 P.time) (v : H) :
    ‖P.energy x t v-P.energy y t v‖ ≤ P.rate x y t * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have h := P.bound x y t ht (‖v‖⁻¹ • v) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,map_smul,← smul_sub,
    ← RCLike.real_smul_eq_coe_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at h
  exact (div_le_iff₀ hp).mp h

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
