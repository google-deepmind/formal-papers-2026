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

public import Papers.quantum_learning_and_measurement.ResetBridgeVarying

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Declared overlap and exponential energy bounds
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


namespace Tree
variable {n : ℝ} {t : Tree}


lemma cosine_decay {x : ℝ} (hx : 0 ≤ x) (h : x ≤ Real.pi / 2) :
    Real.cos x ^ 2 ≤ Real.exp (-(x^2)) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp
  let f := fun t => Real.cos t ^ 2 * Real.exp (t^2)
  let g := fun t => (2*Real.cos t*(-Real.sin t))*Real.exp (t^2) +
    Real.cos t ^ 2*(Real.exp (t^2)*(2*t))
  have hd (t) : HasDerivAt f (g t) t := by
    simpa [f,g,Pi.mul_def,Pi.pow_def] using (((Real.hasDerivAt_cos t).pow 2).mul (((hasDerivAt_id'
        t).pow 2).exp))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => hd z)
  have ht' := ht.2.trans_le h
  have hcos := Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans ht.1,ht'⟩)
  have hs := Real.le_tan ht.1.le ht'
  rw [Real.tan_eq_sin_div_cos,le_div_iff₀ hcos] at hs
  have hnon : g t ≤ 0 := by
    unfold g
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg hcos.le (Real.exp_pos (t^2)).le)]
  rw [he,sub_zero,div_le_iff₀ hx,zero_mul] at hnon
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
  simpa [f] using sub_nonpos.mp hnon

theorem capped_sq {x : ℝ} (hx : 0 ≤ x) :
    1 - capped x ^ 2 ≤ x^2 ∧ capped x ^ 2 ≤ Real.exp (-(x^2)) := by
  have hh := le_min Real.pi_div_two_pos.le hx
  have h := Real.sin_le hh
  have hpos := Real.sin_nonneg_of_nonneg_of_le_pi hh
    ((min_le_left _ _).trans (by linarith only [Real.pi_pos]))
  constructor
  · unfold capped
    rw [← Real.sin_sq]
    exact pow_le_pow_left₀ hpos (h.trans (min_le_right _ _)) 2
  · unfold capped
    rcases le_total x (Real.pi/2) with h'|h'
    · rw [min_eq_right h']
      exact cosine_decay hx h'
    · rw [min_eq_left h',Real.cos_pi_div_two]
      simpa using (Real.exp_pos (-(x^2))).le

theorem product_decay (t : Tree) :
    1 - t.overlap^2 ≤ t.energy ∧ t.overlap^2 ≤ Real.exp (-t.energy) := by
  induction t with
  | done => simp [overlap,Tree.energy]
  | node m next ih =>
    constructor
    · obtain ⟨i,hi,he⟩ := (overlap_node m next).1
      rw [he,mul_pow]
      refine le_trans ?_ ((energy_max m next).2 i hi)
      have hl : 1 - factor m.γ i ^ 2 ≤ width m.γ i.succ ^ 2 :=
        (capped_sq (width_nonneg _ _)).1
      have hp : factor m.γ i ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (factor_nonneg m.γ i) (factor_le _ _) 2
      have hu : (next i).overlap^2 ≤ 1 := by
        have h := (next i).overlap_minimum.2
        simpa using pow_le_pow_left₀ h.1 h.2 2
      linarith only [hl,(ih i).1,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu)]
    · obtain ⟨i,hi,he⟩ := (energy_max m next).1
      rw [he,neg_add,Real.exp_add]
      refine le_trans (pow_le_pow_left₀ (overlap_minimum _).2.1 ((overlap_node _ next).2 i hi) 2) ?_
      rw [mul_pow]
      exact mul_le_mul (capped_sq (width_nonneg _ _)).2 (ih i).2
        (sq_nonneg _) (Real.exp_pos _).le

theorem declared_bounds (t : Tree) (a : Bool) :
    1 - Real.exp (-t.energy) ≤ (t.value a true prior)^2 ∧
      (t.value a true prior)^2 ≤ t.energy := by
  have h := t.overlap_minimum.2
  have hh := pow_le_pow_left₀ h.1 h.2 2
  rw [t.declared_contrast,Real.sq_sqrt (sub_nonneg.mpr (by simpa using hh))]
  exact ⟨sub_le_sub_left t.product_decay.2 _,t.product_decay.1⟩

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
