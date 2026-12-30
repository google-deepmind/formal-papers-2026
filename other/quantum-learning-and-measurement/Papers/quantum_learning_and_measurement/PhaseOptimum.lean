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

public import Papers.quantum_learning_and_measurement.PhaseJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The unrestricted optimum

Every tuple of independently chosen deterministic processes normalizes a
product of local testers. The joint feasible set is a closed subset of the
projection of a compact positive trace slice. Thus the unrestricted value
is an actual maximum.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase

variable {n : Type*} [Fintype n] {M : ℕ}

/-- Tensor multiplication factors coordinatewise. -/
theorem tensor_mul (X Y : Fin M → Mat n) :
    tensor X * tensor Y = tensor fun i => X i * Y i := by
  ext i j
  simp only [tensor, Matrix.mul_apply, of_apply]
  rw [Fintype.prod_sum (κ := fun _ => n) (fun t k => X t (i t) k * Y t k (j t))]
  simp only [Finset.prod_mul_distrib]

theorem trace_tensor (X : Fin M → Mat n) :
    (tensor X).trace = ∏ i, (X i).trace := by
  simp only [Matrix.trace, diag_apply, tensor, of_apply]
  exact (Fintype.prod_sum (κ := fun _ => n) (fun t k => X t k k)).symm

theorem trace_copies_mul (M : ℕ) (X Y : Mat n) :
    (copies M X * copies M Y).trace = (X * Y).trace ^ M := by
  simp [copies, tensor_mul, trace_tensor]

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}
variable {T H K : Mat (Fin M → n)} {X₀ X₁ : Mat n}

omit [Fintype n] in
lemma copies_one (M : ℕ) : copies M (1 : Mat n) = 1 := by
  ext i j
  rw [copies_apply]
  by_cases h : i = j
  · subst j
    simp
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.one_apply_ne ht)

lemma tester.normalized (M : ℕ) {F : Mat n} (hf : tester V F) :
    Phase.normalized V (copies M F) := by
  intro Y hy
  rw [trace_mul_comm, copies, tensor_mul, trace_tensor]
  exact Finset.prod_eq_one (fun i _ => hf.2 _ (hy i))

lemma normalized.trace (ht : normalized V T) : T.trace = 1 := by
  have h := ht.copies (proc_one V)
  rwa [copies_one, Matrix.mul_one] at h

lemma normalized_closed (M : ℕ) (V : Submodule ℝ (Mat n)) :
    IsClosed {T : Mat (Fin M → n) | normalized V T} := by
  unfold normalized
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro Y
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro _
  exact isClosed_eq (continuous_id.matrix_mul continuous_const).matrix_trace continuous_const

omit [DecidableEq n] in
omit [Fintype n] in
lemma block_diag_psd [Finite n] {A B : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (fromBlocks A (0 : Mat n) (0 : Mat n) B).PosSemidef := by
  let _ := Fintype.ofFinite n
  classical
  have hl := ha.mul_mul_conjTranspose_same (fromRows (1 : Mat n) (0 : Mat n))
  have hr := hb.mul_mul_conjTranspose_same (fromRows (0 : Mat n) (1 : Mat n))
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul,
    fromRows_mul_fromCols] at hl hr
  simpa [fromBlocks_add] using hl.add hr

/-- The diagonal pair, divided by two to use the same trace-two slice. -/
def splitEffects (T : Mat (n ⊕ n)) : Mat n × Mat n :=
  ((1/2 : ℝ) • T.toBlocks₁₁, (1/2 : ℝ) • T.toBlocks₂₂)

omit [Fintype n] [DecidableEq n] in
lemma splitEffects_continuous : Continuous (splitEffects (n := n)) :=
  ((continuous_const (y := (1/2 : ℝ))).smul (continuous_id.matrix_submatrix Sum.inl Sum.inl)).prodMk
    ((continuous_const (y := (1/2 : ℝ))).smul (continuous_id.matrix_submatrix Sum.inr Sum.inr))

theorem joint_compact [Nonempty n] (M : ℕ) (V : Submodule ℝ (Mat n)) :
    IsCompact {p : Mat (Fin M → n) × Mat (Fin M → n) | joint V p.1 p.2} := by
  have hc := (psd_trace_two_compact (n := (Fin M → n) ⊕ (Fin M → n))).image
    splitEffects_continuous
  have he := (normalized_closed M V).preimage
    (show Continuous (fun p : Mat (Fin M → n) × Mat (Fin M → n) => p.1 + p.2)
      from continuous_fst.add continuous_snd)
  convert hc.inter_right he using 1
  ext ⟨H,K⟩
  constructor
  · rintro ⟨hh,hk,ht⟩
    refine ⟨⟨(2 : ℝ) • fromBlocks H (0 : Mat (Fin M → n)) (0 : Mat (Fin M → n)) K,
      ⟨(block_diag_psd hh hk).smul (by norm_num), ?_⟩, ?_⟩, ht⟩
    · rw [trace_smul, trace_fromBlocks, ← trace_add, ht.trace, Complex.smul_re,
        smul_eq_mul, Complex.one_re, mul_one]
    · simp only [splitEffects, fromBlocks_smul, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂,
        smul_smul]
      norm_num
  · rintro ⟨⟨R, ⟨hr, _⟩, heq⟩, ht⟩
    obtain ⟨A,B,C,D,rfl⟩ := choose_blocks R
    refine ⟨?_, ?_, ht⟩
    · change H.PosSemidef
      rw [← show (1/2 : ℝ) • A = H from congrArg Prod.fst heq]
      exact (psd_corner_left hr).smul (by norm_num)
    · change K.PosSemidef
      rw [← show (1/2 : ℝ) • D = K from congrArg Prod.snd heq]
      exact (psd_corner_right hr).smul (by norm_num)

/-- `allAdvantages` is given by `(fun p => advantage p.1 X₀ X₁) '' {p : Mat (Fin M → n) × Mat (Fin
M → n) | joint V p.1 p.2}`. -/
def allAdvantages (V : Submodule ℝ (Mat n)) (M : ℕ) (X₀ X₁ : Mat n) : Set ℝ :=
  (fun p => advantage p.1 X₀ X₁) ''
    {p : Mat (Fin M → n) × Mat (Fin M → n) | joint V p.1 p.2}

/-- The largest absolute difference of unrestricted acceptance probabilities. -/
def tAll (V : Submodule ℝ (Mat n)) (M : ℕ) (X₀ X₁ : Mat n) : ℝ :=
  sSup (allAdvantages V M X₀ X₁)

variable [Nonempty n]

theorem tAll_greatest (M : ℕ) (hv : traceless V) (X₀ X₁ : Mat n) :
    IsGreatest (allAdvantages V M X₀ X₁) (tAll V M X₀ X₁) := by
  have hf := uniform_tester hv
  have hne : {p : Mat (Fin M → n) × Mat (Fin M → n) | joint V p.1 p.2}.Nonempty := by
    refine ⟨(0, copies M _), PosSemidef.zero, copies_psd M hf.1, ?_⟩
    simpa only [zero_add] using hf.normalized M
  have hc : Continuous (fun p : Mat (Fin M → n) × Mat (Fin M → n) =>
      advantage p.1 X₀ X₁) := by
    have h (X : Mat n) : Continuous (fun p : Mat (Fin M → n) × Mat (Fin M → n) =>
        rp p.1 (copies M X)) :=
      Complex.continuous_re.comp (continuous_fst.matrix_mul continuous_const).matrix_trace
    exact ((h X₁).sub (h X₀)).abs
  obtain ⟨p,hp,hmax⟩ := (joint_compact M V).exists_isMaxOn hne hc.continuousOn
  have hg : IsGreatest (allAdvantages V M X₀ X₁) (advantage p.1 X₀ X₁) := by
    refine ⟨⟨p,hp,rfl⟩, ?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact isMaxOn_iff.mp hmax q hq
  rw [tAll, hg.csSup_eq]
  exact hg

theorem tAll_attained (M : ℕ) (hv : traceless V) (X₀ X₁ : Mat n) :
    ∃ H K : Mat (Fin M → n), joint V H K ∧ advantage H X₀ X₁ = tAll V M X₀ X₁ := by
  obtain ⟨⟨H,K⟩,hp,he⟩ := (tAll_greatest M hv X₀ X₁).1
  exact ⟨H,K,hp,he⟩

theorem joint.le_tAll (ht : joint V H K) (hv : traceless V) (X₀ X₁ : Mat n) :
    advantage H X₀ X₁ ≤ tAll V M X₀ X₁ :=
  (tAll_greatest M hv X₀ X₁).2 ⟨(H,K),ht,rfl⟩

/-- The rightmost inequality of the finite-budget sandwich. -/
theorem tAll_upper (hv : traceless V) (hm : 1 ≤ M) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    tAll V M X₀ X₁ ≤ min 1 (21/32 * kappa V M X₀ X₁) := by
  obtain ⟨H,K,ht,he⟩ := tAll_attained M hv X₀ X₁
  exact he ▸ ht.upper hv hm h₀ h₁


end Phase
end

end Papers.quantum_learning_and_measurement
