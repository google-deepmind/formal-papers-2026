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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitCoherence

@[expose] public section

namespace Papers.quantum_learning_and_measurement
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

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {A B W : Mat n} {u v : ℂ}

omit [Nonempty n] in
lemma dilute (hy : proc V Y) (hf : tester V A) (hz : cross V Z)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : t * loss Z Y ≤ 1 / (m : ℝ)) :
    t • Z + (1-t) • A ∈ low V m Y := by
  refine ⟨hz.mix hf.cross_self ht (sub_nonneg.mpr ht') (by ring), Or.inr ?_⟩
  rw [loss,rp_add,rp_smul,rp_smul,hf.rp_eq hy]
  unfold loss at he
  linarith

omit [Nonempty n] in
lemma dilute_difference (hx : proc V X) (hy : proc V Y) (hf : tester V A)
    (t : ℝ) (Z : Mat n) :
    z (t • Z + (1-t) • A) X - z (t • Z + (1-t) • A) Y = t • (z Z X - z Z Y) := by
  simp only [z,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,hf.2 X hx,hf.2 Y hy,
    add_sub_add_right_eq_sub,smul_sub]

omit [Nonempty n] in
lemma outside (hm : 0 < m) (hz : cross V Z) (h : Z ∉ low V m Y) :
    m ≠ 1 ∧ 1 / (m:ℝ) < loss Z Y ∧
    0 < 1 / (m:ℝ) / loss Z Y ∧ 1 / (m:ℝ) / loss Z Y ≤ 1 := by
  have h' : ¬(m = 1 ∨ loss Z Y ≤ 1 / (m:ℝ)) := fun he => h ⟨hz,he⟩
  have hu : 1 / (m:ℝ) < loss Z Y := lt_of_not_ge (not_or.mp h').2
  have hd : 0 < loss Z Y := lt_trans (by positivity) hu
  exact ⟨(not_or.mp h').1, hu, by positivity, (div_le_one hd).mpr hu.le⟩

theorem low_separating (hv : traceless V) (hm : 0 < m) (hy : proc V Y)
    (hd : D ∈ space V) (h : ∀ Z ∈ low V m Y, rp D Z = 0) : D = 0 := by
  have hherm : D.IsHermitian := hd.2
  apply cross_separating hv hherm
  intro Z hz
  by_cases he : Z ∈ low V m Y
  · exact h _ he
  obtain ⟨_,hu,ht,ht'⟩ := outside hm hz he
  let t := 1 / (m:ℝ) / loss Z Y
  have hd' : 0 < loss Z Y := lt_trans (by positivity) hu
  have hf := uniform_tester hv
  have ha := h _ (dilute hy hf hz ht.le ht' (le_of_eq (div_mul_cancel₀ _ hd'.ne')))
  have hzero : rp D ((Fintype.card n:ℝ)⁻¹ • (1 : Mat n)) = 0 := by
    rw [rp_smul,rp_one,hv _ hd.1,mul_zero]
  rw [rp_add,rp_smul,rp_smul,hzero,mul_zero,add_zero] at ha
  exact (mul_eq_zero.mp ha).resolve_left ht.ne'

theorem extend_outside (hv : traceless V) (hm : 0 < m)
    (hx : proc V X) (hy : proc V Y) (hw : proc V W)
    (hfit : ∀ Z ∈ low V m Y, ‖z Z X - z Z W‖ ≤ η / 2 * (1 / (m : ℝ)))
    (hz : cross V Z) (h : Z ∉ low V m Y) :
    ‖z Z X - z Z W‖ ≤ η/2 * loss Z Y := by
  obtain ⟨_,hu,ht,ht'⟩ := outside hm hz h
  have hd' : 0 < loss Z Y := lt_trans (by positivity) hu
  have ht_eq := div_mul_cancel₀ (1/(m:ℝ)) hd'.ne'
  have ha := hfit _ (dilute hy (uniform_tester hv) hz ht.le ht' (le_of_eq ht_eq))
  rw [dilute_difference hx hw (uniform_tester hv),norm_smul, Real.norm_of_nonneg ht.le] at ha
  exact (mul_le_mul_iff_right₀ ht).mp
    (ha.trans_eq (by rw [mul_left_comm, ht_eq]))

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
