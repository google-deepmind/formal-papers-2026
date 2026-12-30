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

public import Papers.quantum_learning_and_measurement.PhaseStrategy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact two-diagonal semidefinite completion

The common normalization constraints form a linear subspace containing the
identity. A support inequality is a positive real functional there. Extend it
using the positive trace representation, then read off both diagonals and the
off-diagonal. This gives an attained certificate at the claimed support value,
including singular cases, without assuming a generic SDP duality theorem.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

noncomputable section
namespace Phase

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {V : Submodule ℝ (Mat n)} {X Y A B C D E F G J Z : Mat n} {c : ℝ}

omit [DecidableEq n] in
lemma rp_blocks (A B C D E F G H : Mat n) :
    rp (fromBlocks A B C D) (fromBlocks E F G H) =
      rp A E + rp B G + (rp C F + rp D H) := by
  simp only [rp, fromBlocks_multiply, trace_fromBlocks, trace_add, Complex.add_re]

omit [DecidableEq n] in
lemma rp_dual (A B J F G Z : Mat n) :
    rp (fromBlocks A (-J)ᴴ (-J) B) (fromBlocks F Z Zᴴ G) =
      rp A F + rp B G - 2 * rp J Z := by
  rw [rp_blocks]
  unfold rp
  rw [← conjTranspose_mul,
    trace_conjTranspose, Complex.star_def, Complex.conj_re, trace_mul_comm Z,
    neg_mul, trace_neg, Complex.neg_re]
  ring

/-- Every deterministic choice on either diagonal sees the same real weight. -/
def calibrated (V : Submodule ℝ (Mat n)) : Submodule ℝ (Mat (n ⊕ n)) where
  carrier := {T | ∀ P, proc V P → ∀ Q, proc V Q → rp P T.toBlocks₁₁ = rp Q T.toBlocks₂₂}
  zero_mem' := by
    intro P _ Q _
    exact (rp_zero P).trans (rp_zero Q).symm
  add_mem' := by
    intro S T hS hT P hp Q hq
    change rp P (S.toBlocks₁₁ + T.toBlocks₁₁) = rp Q (S.toBlocks₂₂ + T.toBlocks₂₂)
    rw [rp_add, rp_add, hS P hp Q hq, hT P hp Q hq]
  smul_mem' := by
    intro r T hT P hp Q hq
    change rp P (r • T.toBlocks₁₁) = rp Q (r • T.toBlocks₂₂)
    rw [rp_smul, rp_smul, hT P hp Q hq]

lemma calibrated_iff :
    fromBlocks A B C D ∈ calibrated V ↔
      ∀ P, proc V P → ∀ Q, proc V Q → rp P A = rp Q D :=
  Iff.rfl

lemma calibrated_one (hv : traceless V) : (1 : Mat (n ⊕ n)) ∈ calibrated V := by
  rw [← fromBlocks_one, calibrated_iff]
  intro P hp Q hq
  rw [rp_one, rp_one, proc.trace_re hv hp, proc.trace_re hv hq]

lemma calibrated_adj {T : Mat (n ⊕ n)} (ht : T ∈ calibrated V) :
    Tᴴ ∈ calibrated V := by
  obtain ⟨A,B,C,D,rfl⟩ := choose_blocks T
  rw [calibrated_iff] at ht
  rw [fromBlocks_conjTranspose, calibrated_iff]
  intro P hp Q hq
  rw [rp_conj hp.1.isHermitian, rp_conj hq.1.isHermitian, ht P hp Q hq]

lemma calibrated_trace (h : fromBlocks A B C D ∈ calibrated V) :
    A.trace.re = D.trace.re := by
  simpa using calibrated_iff.mp h _ (proc_one V) _ (proc_one V)

lemma calibrated_testers (h : fromBlocks F Z Zᴴ G ∈ calibrated V)
    (hp : (fromBlocks F Z Zᴴ G).PosSemidef) (ht : 0 < F.trace.re) :
    cross V (F.trace.re⁻¹ • Z) := by
  have hh := calibrated_iff.mp h
  have hn := inv_nonneg.mpr ht.le
  refine ⟨F.trace.re⁻¹ • F, F.trace.re⁻¹ • G, ?_, ?_, ?_⟩
  · apply (tester_iff ((psd_corner_left hp).smul hn)).mpr
    intro P hP
    rw [rp_smul, hh _ hP _ (proc_one V), rp_one_left, ← calibrated_trace h,
      inv_mul_cancel₀ ht.ne']
  · apply (tester_iff ((psd_corner_right hp).smul hn)).mpr
    intro P hP
    rw [rp_smul, ← hh _ (proc_one V) _ hP, rp_one_left, inv_mul_cancel₀ ht.ne']
  · simpa only [fromBlocks_smul, conjTranspose_smul, star_trivial] using hp.smul hn

omit [Fintype n] in
/-- Block matrix with diagonal cost c and negative off-diagonal blocks. -/
def cost (c : ℝ) (J : Mat n) :=
  fromBlocks (c • (1 : Mat n)) (-J)ᴴ (-J) (c • (1 : Mat n))

omit [Fintype n] in
lemma cost_hermitian (c : ℝ) (J : Mat n) : (cost c J).IsHermitian := by
  unfold Matrix.IsHermitian cost
  rw [fromBlocks_conjTranspose, conjTranspose_smul, star_trivial, conjTranspose_one,
    conjTranspose_conjTranspose]

lemma rp_cost (F G J Z : Mat n) (c : ℝ) :
    rp (cost c J) (fromBlocks F Z Zᴴ G) =
      c * (F.trace.re + G.trace.re) - 2 * rp J Z := by
  rw [cost, rp_dual, rp_comm _ F, rp_comm _ G, rp_smul, rp_smul, rp_one, rp_one, mul_add]

lemma cost_positive (hs : ∀ Z, cross V Z → rp J Z ≤ c) {T : Mat (n ⊕ n)}
    (ht : T ∈ calibrated V) (hp : T.PosSemidef) : 0 ≤ rp (cost c J) T := by
  obtain ⟨F,Z,W,G,rfl⟩ := choose_blocks T
  have ht' := calibrated_trace ht
  have hn := (Complex.nonneg_iff.mp (psd_corner_left hp).trace_nonneg).1
  rcases hn.eq_or_lt with hzero | hpos
  · have h := trace_re_zero hp (by rw [trace_fromBlocks, Complex.add_re, ← ht', ← hzero,
      zero_add])
    rw [h, rp_zero]
  · have hw := psd_corner_adj hp
    subst W
    have h := hs _ (calibrated_testers ht hp hpos)
    rw [rp_smul, inv_mul_le_iff₀ hpos] at h
    rw [rp_cost, ← ht']
    linarith

theorem cost_completion (hv : traceless V) (hs : ∀ Z, cross V Z → rp J Z ≤ c) :
    ∃ R : Mat (n ⊕ n), R.PosSemidef ∧ ∀ T ∈ calibrated V, rp R T = rp (cost c J) T := by
  apply positive_trace_representation (calibrated V) (calibrated_one hv) (pairMap (cost c J))
  intro T ht hp
  have h := cost_positive hs ((calibrated V).add_mem ht (calibrated_adj ht)) hp
  rw [rp_add, rp_conj (cost_hermitian _ _)] at h
  change 0 ≤ rp (cost c J) T
  linarith

lemma span_proc (hv : traceless V) [Nonempty n]
    (h : X ∈ Submodule.span ℝ {P | proc V P}) :
    X - (X.trace.re / (Fintype.card n : ℝ)) • (1 : Mat n) ∈ V := by
  induction h using Submodule.span_induction with
  | mem P hP =>
    rw [proc.trace_re hv hP, div_self (by positivity), one_smul]
    exact hP.2
  | zero => simp
  | add P Q _ _ hp hq =>
    rw [trace_add, Complex.add_re, add_div, add_smul, add_sub_add_comm]
    exact V.add_mem hp hq
  | smul r P _ hp =>
    rw [trace_smul, Complex.smul_re, smul_eq_mul, mul_div_assoc, ← smul_smul, ← smul_sub]
    exact V.smul_mem r hp

theorem scaled_proc (hv : traceless V) [Nonempty n] (hp : X.PosSemidef)
    (h : X ∈ Submodule.span ℝ {P | proc V P}) :
    0 ≤ X.trace.re / (Fintype.card n : ℝ) ∧
    ∃ P, proc V P ∧ X = (X.trace.re / (Fintype.card n : ℝ)) • P := by
  have hcard : 0 < (Fintype.card n : ℝ) := by positivity
  have hn := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  refine ⟨div_nonneg hn hcard.le, ?_⟩
  rcases hn.eq_or_lt with hzero | hpos
  · refine ⟨1, proc_one V, ?_⟩
    rw [← hzero, zero_div, zero_smul]
    exact trace_re_zero hp hzero.symm
  · let r := X.trace.re / (Fintype.card n : ℝ)
    have hr : 0 < r := div_pos hpos hcard
    refine ⟨r⁻¹ • X, ⟨hp.smul (by positivity), ?_⟩, (smul_inv_smul₀ hr.ne' X).symm⟩
    have hm := V.smul_mem r⁻¹ (span_proc hv h)
    change r⁻¹ • (X - r • 1) ∈ V at hm
    rwa [smul_sub, inv_smul_smul₀ hr.ne'] at hm

/-- An exact dual certificate at value `c`. The two scale factors need not agree. -/
def dual (V : Submodule ℝ (Mat n)) (J : Mat n) (c : ℝ) : Prop :=
  ∃ (a b : ℝ) (P Q : Mat n), 0 ≤ a ∧ 0 ≤ b ∧ proc V P ∧ proc V Q ∧
    (fromBlocks (a • P) J Jᴴ (b • Q)).PosSemidef ∧ (a + b) / 2 = c

lemma completion_left
    (hr : ∀ T ∈ calibrated V, rp (fromBlocks A B C D) T = rp (cost c J) T) :
    A ∈ Submodule.span ℝ {P | proc V P} := by
  apply mem_span_of_rp
  intro X hx
  have hx' : fromBlocks X (0 : Mat n) (0 : Mat n) (0 : Mat n) ∈ calibrated V := by
    rw [calibrated_iff]
    exact fun P hp Q _ => (hx P hp).trans (rp_zero Q).symm
  have h := hr _ hx'
  rw [cost, rp_blocks, rp_blocks, rp_comm _ X, rp_comm _ X, rp_smul, rp_comm X 1,
    hx 1 (proc_one V), rp_comm X A] at h
  simpa using h

lemma completion_right
    (hr : ∀ T ∈ calibrated V, rp (fromBlocks A B C D) T = rp (cost c J) T) :
    D ∈ Submodule.span ℝ {P | proc V P} := by
  apply mem_span_of_rp
  intro X hx
  have hx' : fromBlocks (0 : Mat n) (0 : Mat n) (0 : Mat n) X ∈ calibrated V := by
    rw [calibrated_iff]
    exact fun P _ Q hq => (rp_zero P).trans (hx Q hq).symm
  have h := hr _ hx'
  rw [cost, rp_blocks, rp_blocks, rp_comm _ X, rp_comm _ X, rp_smul, rp_comm X 1,
    hx 1 (proc_one V), rp_comm X D] at h
  simpa using h

lemma completion_off
    (hr : ∀ T ∈ calibrated V, rp (fromBlocks A B C D) T = rp (cost c J) T) :
    C = -J := by
  apply rp_ext
  intro X
  have hx : fromBlocks (0 : Mat n) X (0 : Mat n) (0 : Mat n) ∈ calibrated V := by
    rw [calibrated_iff]
    exact fun P _ Q _ => (rp_zero P).trans (rp_zero Q).symm
  have h := hr _ hx
  rw [cost, rp_blocks, rp_blocks] at h
  simpa using h

lemma completion_value [Nonempty n] (hv : traceless V)
    (hr : ∀ T ∈ calibrated V, rp (fromBlocks A B C D) T = rp (cost c J) T) :
    (D.trace.re / (Fintype.card n : ℝ) + A.trace.re / (Fintype.card n : ℝ)) / 2 = c := by
  have h := hr _ (calibrated_one hv)
  simp only [rp_one, cost, trace_fromBlocks, trace_smul, trace_one, Complex.add_re,
    Complex.smul_re, smul_eq_mul, Complex.natCast_re] at h
  rw [← add_div, div_eq_iff (by positivity), div_eq_iff (by positivity)]
  linarith

/-- Strong duality at a given upper support value. -/
theorem dual_of_bound [Nonempty n] (hv : traceless V)
    (hs : ∀ Z, cross V Z → rp J Z ≤ c) : dual V J c := by
  obtain ⟨R, hp, hr⟩ := cost_completion hv hs
  obtain ⟨A,B,C,D,rfl⟩ := choose_blocks R
  obtain ⟨hb, Q, hQ, hB⟩ := scaled_proc hv (psd_corner_left hp) (completion_left hr)
  obtain ⟨ha, P, hP, hA⟩ := scaled_proc hv (psd_corner_right hp) (completion_right hr)
  refine ⟨_, _, P, Q, ha, hb, hP, hQ, ?_, completion_value hv hr⟩
  rw [← hA, ← hB]
  have hC := completion_off hr
  have hB' : B = (-J)ᴴ := by rw [← hC, psd_corner_adj hp, conjTranspose_conjTranspose]
  rw [hC, hB'] at hp
  exact psd_swap_neg hp

/-- Every feasible dual objective majorizes the phase support. -/
theorem dual.bound (h : dual V J c) (hz : cross V Z) : rp J Z ≤ c := by
  obtain ⟨a,b,P,Q,_,_,hp,hq,hb,rfl⟩ := h
  obtain ⟨F,G,hf,hg,ht⟩ := hz
  have hflip : (fromBlocks (b • Q) (-J)ᴴ (-J) (a • P)).PosSemidef := by
    have hh : (fromBlocks (a • P) (-(-J)ᴴ)ᴴ (-(-J)ᴴ) (b • Q)).PosSemidef := by
      simpa only [conjTranspose_neg, neg_neg, conjTranspose_conjTranspose] using hb
    simpa only [conjTranspose_neg, conjTranspose_conjTranspose] using psd_swap_neg hh
  have hs := rp_nonneg hflip ht
  rw [rp_dual, rp_comm _ F, rp_comm _ G, rp_smul, rp_smul, rp_comm F, rp_comm G,
    hf.rp_eq hq, hg.rp_eq hp] at hs
  linarith

theorem dual_iff [Nonempty n] (hv : traceless V) :
    dual V J c ↔ ∀ Z, cross V Z → rp J Z ≤ c :=
  ⟨fun h _ hz => h.bound hz, dual_of_bound hv⟩



end Phase
end

end Papers.quantum_learning_and_measurement
