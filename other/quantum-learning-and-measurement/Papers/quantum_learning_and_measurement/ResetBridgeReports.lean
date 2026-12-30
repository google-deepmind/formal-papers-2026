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

public import Papers.quantum_learning_and_measurement.ResetBridgeSpectral

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The bounded single-copy experiment

An optimizer among all finite real reports exists with at most one
label per row.  The positive block formulation and the report optimum
give exactly the same value, including at a singular midpoint.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]
variable {V : Submodule ℝ (Mat n)} {F K Y C D : Mat n} {H : Ω → Mat n}
variable {f : Ω → ℝ} {M : ℕ}

/-- `moment` is given by `∑ i, f i • H i`. -/
def moment (H : Ω → Mat n) (f : Ω → ℝ) : Mat n := ∑ i, f i • H i
/-- `second` is given by `moment H (fun i => (f i)^2)`. -/
def second (H : Ω → Mat n) (f : Ω → ℝ) : Mat n := moment H (fun i => (f i)^2)

/-- `legal` is given by `(∀ i, (H i).PosSemidef) ∧ tester V (∑ i, H i) ∧ (∀ i, |f i| ≤ 1) ∧ rp C
(second H f) ≤ 1/M`. -/
def legal (V : Submodule ℝ (Mat n)) (C : Mat n) (M : ℕ)
    (H : Ω → Mat n) (f : Ω → ℝ) : Prop :=
  (∀ i, (H i).PosSemidef) ∧ tester V (∑ i, H i) ∧ (∀ i, |f i| ≤ 1) ∧
    rp C (second H f) ≤ 1/M

/-- `program` is given by `∃ F Y, tester V F ∧ (F+K).PosSemidef ∧ (F-K).PosSemidef ∧ (fromBlocks F
K K Y).PosSemidef ∧ rp C Y ≤ 1/M`. -/
def program (V : Submodule ℝ (Mat n)) (C : Mat n) (M : ℕ) (K : Mat n) : Prop :=
  ∃ F Y, tester V F ∧ (F+K).PosSemidef ∧ (F-K).PosSemidef ∧
    (fromBlocks F K K Y).PosSemidef ∧ rp C Y ≤ 1/M

lemma legal_program (h : legal V C M H f) : program V C M (moment H f) := by
  obtain ⟨hp,hT,hf,hc⟩ := h
  refine ⟨_,_,hT,?_,?_,reported_sum hp f,hc⟩
  · rw [moment,← Finset.sum_add_distrib]
    apply effects_psd
    intro i
    simpa only [add_smul,one_smul] using
      (hp i).smul (show 0 ≤ 1+f i by linarith [(abs_le.mp (hf i)).1])
  · rw [moment,← Finset.sum_sub_distrib]
    apply effects_psd
    intro i
    simpa only [sub_smul,one_smul] using
      (hp i).smul (sub_nonneg.mpr (abs_le.mp (hf i)).2)

theorem program_iff (hc : C.PosSemidef) :
    program V C M K ↔ ∃ (H : n → Mat n) (f : n → ℝ), legal V C M H f ∧ moment H f = K := by
  constructor
  · rintro ⟨F,Y,hF,h₁,h₂,hp,hy⟩
    obtain ⟨H,f,hH,hf,hs,hk,hl⟩ := spectral_report hp h₁ h₂
    refine ⟨H,f,⟨hH,hs.symm ▸ hF,hf,?_⟩,hk⟩
    have h := rp_nonneg hc hl
    rw [rp_sub] at h
    exact (sub_nonneg.mp h).trans hy
  · rintro ⟨H,f,h,rfl⟩
    exact legal_program h

lemma effect_cross (hH : ∀ i, (H i).PosSemidef) (hT : tester V (∑ i, H i)) (i : Ω) :
    cross V (H i) := by
  have hp : ((∑ j, H j) - H i).PosSemidef := by
    rw [← Matrix.le_iff]
    exact Finset.single_le_sum (f := H) (fun j _ => (hH j).nonneg) (Finset.mem_univ i)
  refine ⟨_,_,hT,hT,?_⟩
  simpa only [fromBlocks_add,add_zero,add_sub_cancel] using
    (repeated_block_psd (hH i)).add (block_diag_psd hp hp)

/-- `reportSet` is given by `{p | legal V C M p.1 p.2}`. -/
def reportSet (V : Submodule ℝ (Mat n)) (C : Mat n) (M : ℕ) :
    Set ((n → Mat n) × (n → ℝ)) := {p | legal V C M p.1 p.2}

/-- `reportCap` is given by `sSup ((fun p => |rp D (moment p.1 p.2)|) '' reportSet V C M)`. -/
def reportCap (V : Submodule ℝ (Mat n)) (C D : Mat n) (M : ℕ) : ℝ :=
  sSup ((fun p => |rp D (moment p.1 p.2)|) '' reportSet V C M)

/-- `reportValue` is given by `M * reportCap V C D M`. -/
def reportValue (V : Submodule ℝ (Mat n)) (C D : Mat n) (M : ℕ) : ℝ :=
  M * reportCap V C D M

variable [Nonempty n]

theorem reports_compact (V : Submodule ℝ (Mat n)) (C : Mat n) (M : ℕ) :
    IsCompact (reportSet V C M) := by
  have ha : IsCompact {H : n → Mat n | ∀ i, cross V (H i)} :=
    isCompact_pi_infinite (s := fun _ : n => {Z | cross V Z}) (fun _ => cross_compact V)
  have hb : IsCompact {f : n → ℝ | ∀ i, f i ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite (s := fun _ : n => Set.Icc (-1:ℝ) 1) (fun _ => isCompact_Icc)
  apply (ha.prod hb).of_isClosed_subset
  · have hc : Continuous fun p : (n → Mat n) × (n → ℝ) => second p.1 p.2 := by
      unfold second moment
      fun_prop
    unfold reportSet legal
    rw [Set.ofPred_and,Set.ofPred_and,Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (isClosed_le ((continuous_rp C).comp hc) continuous_const)))
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        (show IsClosed {A : Mat n | A.PosSemidef} from isClosed_setOfPred_posSemidef).preimage
          (show Continuous (fun p : (n → Mat n) × (n → ℝ) => p.1 i) by fun_prop)
    · exact (testers_compact V).isClosed.preimage (by fun_prop)
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le ((continuous_apply i).comp continuous_snd).abs continuous_const
  · rintro ⟨H,f⟩ ⟨hH,hT,hf,_⟩
    exact ⟨effect_cross hH hT,fun i => abs_le.mp (hf i)⟩

theorem reports_nonempty (hv : traceless V) (hc : C.PosSemidef) (M : ℕ) :
    (reportSet V C M).Nonempty := by
  have hf := uniform_tester hv
  have hp : program V C M 0 := by
    exact ⟨_,0,hf,by simpa using hf.1,by simpa using hf.1,block_diag_psd hf.1 PosSemidef.zero,
      by rw [rp_zero]; positivity⟩
  obtain ⟨H,f,h,_⟩ := (program_iff hc).mp hp
  exact ⟨(H,f),h⟩

theorem cap_greatest (hv : traceless V) (hc : C.PosSemidef) (D : Mat n) (M : ℕ) :
    IsGreatest ((fun p => |rp D (moment p.1 p.2)|) '' reportSet V C M)
      (reportCap V C D M) := by
  have h : Continuous (fun p : (n → Mat n) × (n → ℝ) => |rp D (moment p.1 p.2)|) := by
    exact ((continuous_rp D).comp (by unfold moment; fun_prop)).abs
  obtain ⟨p,hp,hm⟩ := (reports_compact V C M).exists_isMaxOn
    (reports_nonempty hv hc M) h.continuousOn
  have hg : IsGreatest ((fun p => |rp D (moment p.1 p.2)|) '' reportSet V C M)
      |rp D (moment p.1 p.2)| := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact isMaxOn_iff.mp hm _ hq
  rwa [reportCap,hg.csSup_eq]

theorem cap_program (hv : traceless V) (hc : C.PosSemidef) (D : Mat n) (M : ℕ) :
    IsGreatest ((fun K => |rp D K|) '' {K | program V C M K}) (reportCap V C D M) := by
  have h := cap_greatest hv hc D M
  constructor
  · obtain ⟨⟨H,f⟩,hp,he⟩ := h.1
    exact ⟨_,legal_program hp,he⟩
  · rintro _ ⟨K,hk,rfl⟩
    obtain ⟨H,f,hp,rfl⟩ := (program_iff hc).mp hk
    exact h.2 ⟨(H,f),hp,rfl⟩

theorem cap_bound (hv : traceless V) (hc : C.PosSemidef) (D : Mat n)
    (h : legal V C M H f) : |rp D (moment H f)| ≤ reportCap V C D M :=
  (cap_program hv hc D M).2 ⟨_,legal_program h,rfl⟩

theorem report_nonneg (hv : traceless V) (hc : C.PosSemidef) (D : Mat n) (M : ℕ) :
    0 ≤ reportValue V C D M := by
  obtain ⟨K,_,he⟩ := (cap_program hv hc D M).1
  exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans_eq he)

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
