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

public import Papers.quantum_learning_and_measurement.StreamValues

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Attainment of the binary optimum for a heterogeneous list

The full set of independently normalized binary measurements is compact.
Taking two diagonal blocks of one positive matrix realizes the compact
trace slice. A product of local uniform testers supplies a feasible total.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase.Stream

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {T H K : Mat (∀ i, n i)}

omit [DecidableEq ι] [∀ i, Fintype (n i)] in
lemma tensor_one : tensor (fun i => (1 : Mat (n i))) = 1 := by
  ext i j
  rw [tensor_apply]
  by_cases h : i = j
  · subst j
    simp
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.one_apply_ne ht)

lemma normalized.trace (ht : normalized V T) : T.trace = 1 := by
  have h := ht _ (fun i => proc_one (V i))
  rwa [tensor_one, Matrix.mul_one] at h

lemma normalized_closed (V : Spaces n) :
    IsClosed {T : Mat (∀ i, n i) | normalized V T} := by
  unfold normalized
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro Y
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro _
  exact isClosed_eq (continuous_id.matrix_mul continuous_const).matrix_trace continuous_const

variable [∀ i, Nonempty (n i)]

theorem joint_compact (V : Spaces n) :
    IsCompact {p : Mat (∀ i, n i) × Mat (∀ i, n i) | joint V p.1 p.2} := by
  have hc := (psd_trace_two_compact (n := (∀ i, n i) ⊕ (∀ i, n i))).image
    splitEffects_continuous
  have he := (normalized_closed V).preimage
    (show Continuous (fun p : Mat (∀ i, n i) × Mat (∀ i, n i) => p.1 + p.2)
      from continuous_fst.add continuous_snd)
  convert hc.inter_right he using 1
  ext ⟨H,K⟩
  constructor
  · rintro ⟨hh,hk,ht⟩
    refine ⟨⟨(2 : ℝ) • fromBlocks H (0 : Mat (∀ i, n i)) (0 : Mat (∀ i, n i)) K,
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

theorem tAll_greatest (hv : ∀ i, traceless (V i)) (X Y : ∀ i, Mat (n i)) :
    IsGreatest {v | ∃ H K, joint V H K ∧ v = |rp H (tensor Y) - rp H (tensor X)|}
      (tAll V X Y) := by
  let F : ∀ i, Mat (n i) := fun i => ((Fintype.card (n i) : ℝ)⁻¹) • 1
  have hf : ∀ i, tester (V i) (F i) := fun i => uniform_tester (hv i)
  have hne : {p : Mat (∀ i, n i) × Mat (∀ i, n i) | joint V p.1 p.2}.Nonempty := by
    refine ⟨(0, tensor F), PosSemidef.zero, tensor_psd fun i => (hf i).1, ?_⟩
    simpa only [zero_add] using testers_normalized hf
  have hc : Continuous (fun p : Mat (∀ i, n i) × Mat (∀ i, n i) =>
      |rp p.1 (tensor Y) - rp p.1 (tensor X)|) := by
    have h (Z : ∀ i, Mat (n i)) : Continuous (fun p : Mat (∀ i, n i) × Mat (∀ i, n i) =>
        rp p.1 (tensor Z)) :=
      Complex.continuous_re.comp (continuous_fst.matrix_mul continuous_const).matrix_trace
    exact ((h Y).sub (h X)).abs
  obtain ⟨p,hp,hmax⟩ := (joint_compact V).exists_isMaxOn hne hc.continuousOn
  have hg : IsGreatest {v | ∃ H K, joint V H K ∧ v = |rp H (tensor Y) - rp H (tensor X)|}
      |rp p.1 (tensor Y) - rp p.1 (tensor X)| := by
    refine ⟨⟨p.1,p.2,hp,rfl⟩, ?_⟩
    rintro _ ⟨H,K,hq,rfl⟩
    exact isMaxOn_iff.mp hmax (H,K) hq
  rwa [tAll, hg.csSup_eq]

theorem tAll_attained (hv : ∀ i, traceless (V i)) (X Y : ∀ i, Mat (n i)) :
    ∃ H K, joint V H K ∧ |rp H (tensor Y) - rp H (tensor X)| = tAll V X Y := by
  obtain ⟨H,K,ht,he⟩ := (tAll_greatest hv X Y).1
  exact ⟨H,K,ht,he.symm⟩

theorem joint.le_tAll (ht : joint V H K) (hv : ∀ i, traceless (V i)) (X Y : ∀ i, Mat (n i)) :
    |rp H (tensor Y) - rp H (tensor X)| ≤ tAll V X Y :=
  (tAll_greatest hv X Y).2 ⟨H,K,ht,rfl⟩


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
