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

public import Papers.quantum_learning_and_measurement.WordArmsSaddle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Attainment of the joint cost

Optimize over the affine space of velocities in the gauge orbit.
The uniform tester bounds the Frobenius norm of any candidate in a
sublevel set. This proves compactness even for redundant columns of V.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius ComplexConjugate

noncomputable section
namespace QuantumLearning.WordArms

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n]
  {S : Submodule ℝ (Mat n)} {V W : Matrix n k ℂ} {r K : ℝ}

/-- The linear image of all Hermitian changes of gauge. -/
def changes (V : Matrix n k ℂ) : Submodule ℝ (Matrix n k ℂ) where
  carrier := {A | ∃ h : Mat k, h.IsHermitian ∧ A = Complex.I • (V*h)}
  zero_mem' := ⟨0, Matrix.isHermitian_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    exact ⟨g+h,hg.add hh,by rw [Matrix.mul_add, smul_add]⟩
  smul_mem' := by
    rintro a _ ⟨g,hg,rfl⟩
    exact ⟨a • g, hg.smul (IsSelfAdjoint.all a), by rw [Matrix.mul_smul, smul_comm]⟩

/-- `feasible` is given by `{p | p.1 - W ∈ changes V ∧ ∀ F, tester S F → charge V p.1 r F ≤ p.2}`.
-/
def feasible (S : Submodule ℝ (Mat n)) (V W : Matrix n k ℂ) (r : ℝ) :
    Set (Matrix n k ℂ × ℝ) :=
  {p | p.1 - W ∈ changes V ∧ ∀ F, tester S F → charge V p.1 r F ≤ p.2}

theorem feasible_closed (S : Submodule ℝ (Mat n)) (V W : Matrix n k ℂ) (r : ℝ) :
    IsClosed (feasible S V W r) := by
  rw [feasible,Set.ofPred_and]
  refine ((changes V).isClosed_of_finiteDimensional.preimage
    (continuous_fst.sub continuous_const)).inter ?_
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro F
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro _
  refine isClosed_le ?_ continuous_snd
  unfold charge ampSq rp tag
  fun_prop

variable [Nonempty n]

theorem worst_tester (hv : traceless S) (V W : Matrix n k ℂ) (r : ℝ) :
    ∃ F, tester S F ∧ ∀ G, tester S G → charge V W r G ≤ charge V W r F := by
  have hc : Continuous (charge V W r) := by unfold charge ampSq rp tag; fun_prop
  obtain ⟨F,hf,hmax⟩ := (testers_compact S).exists_isMaxOn
    ⟨_,uniform_tester hv⟩ hc.continuousOn
  exact ⟨F,hf,fun _ hg => hmax hg⟩

theorem uniform_bound (hv : traceless S) (hr : 0 < r)
    (h : ∀ F, tester S F → charge V W r F ≤ K) :
    0 ≤ K ∧ ‖W‖^2 ≤ (Fintype.card n : ℝ)*K / r^2 := by
  have hu := uniform_tester hv
  refine ⟨(charge_nonneg hr.le hu.1 V W).trans (h _ hu),?_⟩
  have he : ‖W‖^2 = (W*Wᴴ).trace.re := by
    rw [← Matrix.frobenius_norm_sq_eq_trace, ← RCLike.ofReal_pow]
    rfl
  have h0 := (le_add_of_nonneg_right (show 0 ≤ 2*r*|tag V W _| from
    mul_nonneg (by positivity) (abs_nonneg _))).trans (h _ hu)
  rw [ampSq, rp_comm, rp_smul, rp_one, ← he] at h0
  have hc : 0 < (Fintype.card n : ℝ) := by positivity
  field_simp at h0 ⊢
  linarith only [h0]

/-- An explicit minimizer and the matching threshold for every competitor. -/
theorem minimum (hv : traceless S) (hr : 0 < r) (V W : Matrix n k ℂ) :
    ∃ (g : Mat k) (K : ℝ), g.IsHermitian ∧ 0 ≤ K ∧
      (∀ F, tester S F → charge V (twist V W g) r F ≤ K) ∧
      (∀ h : Mat k, h.IsHermitian → ∃ F, tester S F ∧ K ≤ charge V (twist V W h) r F) := by
  obtain ⟨F,_,hmax⟩ := worst_tester hv V W r
  let B := charge V W r F
  let R := Real.sqrt ((Fintype.card n : ℝ)*B/r^2)
  let box := Metric.closedBall (0 : Matrix n k ℂ) R ×ˢ Set.Icc (0:ℝ) B
  have hcap (p : Matrix n k ℂ × ℝ) (hp : p ∈ feasible S V W r) (hb : p.2 ≤ B) :
      p ∈ box := by
    obtain ⟨hn,hu⟩ := uniform_bound hv hr hp.2
    refine ⟨mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le (hu.trans ?_)), hn, hb⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (sq_nonneg _)
  have hc : IsCompact box := (isCompact_closedBall _ _).prod isCompact_Icc
  have hw : (W,B) ∈ feasible S V W r := by
    refine ⟨?_,hmax⟩
    simp
  obtain ⟨⟨U,K⟩,⟨hb,ha⟩,hmin⟩ := (hc.inter_right (feasible_closed S V W r)).exists_isMinOn
    ⟨(W,B),hcap _ hw le_rfl,hw⟩ continuous_snd.continuousOn
  obtain ⟨g,hg,he⟩ := ha.1
  have he' : twist V W g = U := by
    change U-W = _ at he
    rw [twist, ← he, add_sub_cancel]
  refine ⟨g,K,hg,hb.2.1,by rw [he']; exact ha.2,?_⟩
  intro h hh
  obtain ⟨G,hG,hg'⟩ := worst_tester hv V (twist V W h) r
  refine ⟨G,hG,?_⟩
  rcases le_total (charge V (twist V W h) r G) B with hb'|hb'
  · have hx : (twist V W h,charge V (twist V W h) r G) ∈ feasible S V W r :=
      ⟨⟨h,hh,by simp [twist]⟩,hg'⟩
    exact hmin ⟨hcap _ hx hb',hx⟩
  · exact le_trans hb.2.2 hb'

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
