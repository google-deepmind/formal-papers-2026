module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.hqc_dfr_lean.Cert192HeA
public import Papers.hqc_dfr_lean.Cert192HeB

/-!
# Papers.hqc_dfr_lean.CertData192: Certified `S_n`-Model DFR Bounds for NIST `HQC-192`

Machine-checked pure-kernel certificate (`prec = 40`, `qBits = 10`, `25` buckets)
for both worst-case tie-breaking and MDS uniform-message tie-breaking on `hqc192`.
Pure-kernel decision procedures only (no compiler-trust reflection, zero floating point,
zero coordinate-independence heuristics, zero `set_option` overrides).
-/

@[expose] public section

namespace Papers.hqc_dfr_lean.Cert192

private def prec : ℕ := 40
private def n1 : ℕ := 56
private def m : ℕ := 5
private def t : ℕ := 17

private lemma mem_psi_step {a : ℕ} {p q : DyadQ} {tauNum : ℕ} {tau : ℝ}
    {ht : t * (128 * m) ≤ n} {out : List (ℕ × DyadQ)}
    (htau : ((tauNum : ℕ) : ℝ) / 2 = tau)
    (hpsi : ∀ x ∈ out, 0 < x.1 ∧ x.1 ≤ n ∧
      psiBound n n1 m t ht ((tauNum : ℝ) / 2) (x.1 - 1) ≤ dyadEval x.2)
    (hmem : (a, q) ∈ out)
    (hhe : (∑ T ∈ Finset.Ico a (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval p) :
    0 < a ∧ a ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico a (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval p ∧
      psiBound n n1 m t ht tau (a - 1) ≤ dyadEval q := by
  have hp := hpsi (a, q) hmem
  rw [htau] at hp
  exact ⟨hp.1, by omega, hhe, hp.2.2⟩

/-! ### Part 1: Saddlepoint-Robbins `Psi` Batches & Abel Bound (`worst`) -/

private def psiSpecs_worst_0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (12950, 10, 344, 8389),
  (13113, 10, 350, 8535),
  (13235, 10, 354, 8632),
  (13316, 10, 357, 8706),
  (13357, 10, 358, 8730)
]

private def psiOut_worst_0 : List (ℕ × DyadQ) := [
  (a0, (1026493316676, 291)),
  (a1, (796911083695, 265)),
  (a2, (550851351714, 246)),
  (a3, (1065870875758, 235)),
  (a4, (1007172976672, 229))
]

private theorem psiBatch_worst_0 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_0 =
      some psiOut_worst_0 := by
  decide

private def psiSpecs_worst_1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (13398, 10, 359, 8754),
  (13438, 10, 361, 8803),
  (13479, 10, 362, 8827),
  (13520, 10, 364, 8876),
  (13560, 10, 365, 8901)
]

private def psiOut_worst_1 : List (ℕ × DyadQ) := [
  (a5, (926614359826, 223)),
  (a6, (732414471083, 217)),
  (a7, (606289667479, 211)),
  (a8, (973174007992, 206)),
  (a9, (659927849283, 200))
]

private theorem psiBatch_worst_1 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_1 =
      some psiOut_worst_1 := by
  decide

private def psiSpecs_worst_2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (13601, 10, 366, 8925),
  (13642, 10, 368, 8974),
  (13683, 10, 369, 8998),
  (13723, 10, 371, 9047),
  (13764, 10, 372, 9071)
]

private def psiOut_worst_2 : List (ℕ × DyadQ) := [
  (a10, (956114306972, 195)),
  (a11, (652025810180, 189)),
  (a12, (849093239043, 184)),
  (a13, (969380353954, 179)),
  (a14, (566507406204, 173))
]

private theorem psiBatch_worst_2 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_2 =
      some psiOut_worst_2 := by
  decide

private def psiSpecs_worst_3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (13805, 10, 373, 9096),
  (13845, 10, 375, 9145),
  (13886, 10, 376, 9169),
  (13927, 10, 378, 9218),
  (13967, 10, 379, 9242)
]

private def psiOut_worst_3 : List (ℕ × DyadQ) := [
  (a15, (644073478394, 168)),
  (a16, (621877411680, 163)),
  (a17, (633891318566, 158)),
  (a18, (607438983328, 153)),
  (a19, (1021937839140, 149))
]

private theorem psiBatch_worst_3 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_3 =
      some psiOut_worst_3 := by
  decide

private def psiSpecs_worst_4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (14008, 10, 381, 9291),
  (14049, 10, 382, 9315),
  (14130, 10, 385, 9388),
  (14252, 10, 389, 9486),
  (14415, 10, 395, 9632)
]

private def psiOut_worst_4 : List (ℕ × DyadQ) := [
  (a20, (890323811497, 144)),
  (a21, (728009145815, 139)),
  (a22, (776848040232, 130)),
  (a23, (853475122783, 117)),
  (a24, (574688958936, 100))
]

private theorem psiBatch_worst_4 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_4 =
      some psiOut_worst_4 := by
  decide

private def cbs_worst : List (ℕ × DyadQ × DyadQ) := [
  (a0, pDyad0, (1026493316676, 291)),
  (a1, pDyad1, (796911083695, 265)),
  (a2, pDyad2, (550851351714, 246)),
  (a3, pDyad3, (1065870875758, 235)),
  (a4, pDyad4, (1007172976672, 229)),
  (a5, pDyad5, (926614359826, 223)),
  (a6, pDyad6, (732414471083, 217)),
  (a7, pDyad7, (606289667479, 211)),
  (a8, pDyad8, (973174007992, 206)),
  (a9, pDyad9, (659927849283, 200)),
  (a10, pDyad10, (956114306972, 195)),
  (a11, pDyad11, (652025810180, 189)),
  (a12, pDyad12, (849093239043, 184)),
  (a13, pDyad13, (969380353954, 179)),
  (a14, pDyad14, (566507406204, 173)),
  (a15, pDyad15, (644073478394, 168)),
  (a16, pDyad16, (621877411680, 163)),
  (a17, pDyad17, (633891318566, 158)),
  (a18, pDyad18, (607438983328, 153)),
  (a19, pDyad19, (1021937839140, 149)),
  (a20, pDyad20, (890323811497, 144)),
  (a21, pDyad21, (728009145815, 139)),
  (a22, pDyad22, (776848040232, 130)),
  (a23, pDyad23, (853475122783, 117)),
  (a24, pDyad24, (574688958936, 100))
]

/-- Certified dyadic Abel-summation DFR upper bound under worst-case tie-breaking. -/
def abelResWorst : DyadQ := (20901879911270853558570606143026935368886275137910915528, 378)

private theorem abelCheck_worst :
    abelEvalDyad n 0 dyadOne dyadZero cbs_worst = some abelResWorst := by
  decide

private lemma cbs_worst_certs (ht : t * (128 * m) ≤ n) :
    ∀ c ∈ cbs_worst, 0 < c.1 ∧ c.1 ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico c.1 (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval c.2.1 ∧
      psiBound n n1 m t ht (1 : ℝ) (c.1 - 1) ≤ dyadEval c.2.2 := by
  have hpsi0 := certifyPsiBatchFast_sound (ht := ht) psiBatch_worst_0
  have hpsi1 := certifyPsiBatchFast_sound (ht := ht) psiBatch_worst_1
  have hpsi2 := certifyPsiBatchFast_sound (ht := ht) psiBatch_worst_2
  have hpsi3 := certifyPsiBatchFast_sound (ht := ht) psiBatch_worst_3
  have hpsi4 := certifyPsiBatchFast_sound (ht := ht) psiBatch_worst_4
  have htau : ((2 : ℕ) : ℝ) / 2 = (1 : ℝ) := by norm_num
  intro c hc
  simp only [cbs_worst, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_0
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_1
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_2
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_3
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_4
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_5
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_6
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_7
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_8
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_9
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_10
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_11
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_12
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_13
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_14
  · exact mem_psi_step htau hpsi3 (by decide) he_tail_15
  · exact mem_psi_step htau hpsi3 (by decide) he_tail_16
  · exact mem_psi_step htau hpsi3 (by decide) he_tail_17
  · exact mem_psi_step htau hpsi3 (by decide) he_tail_18
  · exact mem_psi_step htau hpsi3 (by decide) he_tail_19
  · exact mem_psi_step htau hpsi4 (by decide) he_tail_20
  · exact mem_psi_step htau hpsi4 (by decide) he_tail_21
  · exact mem_psi_step htau hpsi4 (by decide) he_tail_22
  · exact mem_psi_step htau hpsi4 (by decide) he_tail_23
  · exact mem_psi_step htau hpsi4 (by decide) he_tail_24

/-! ### Part 2: Saddlepoint-Robbins `Psi` Batches & Abel Bound (`mds`) -/

private def psiSpecs_mds_0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (12950, 10, 344, 8389),
  (13113, 10, 349, 8510),
  (13235, 10, 354, 8632),
  (13316, 10, 356, 8681),
  (13357, 10, 358, 8730)
]

private def psiOut_mds_0 : List (ℕ × DyadQ) := [
  (a0, (977799543102, 298)),
  (a1, (874652197661, 272)),
  (a2, (690146941689, 253)),
  (a3, (707151944035, 241)),
  (a4, (708711502893, 235))
]

private theorem psiBatch_mds_0 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_0 =
      some psiOut_mds_0 := by
  decide

private def psiSpecs_mds_1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (13398, 10, 359, 8754),
  (13438, 10, 360, 8779),
  (13479, 10, 362, 8827),
  (13520, 10, 363, 8852),
  (13560, 10, 365, 8901)
]

private def psiOut_mds_1 : List (ℕ × DyadQ) := [
  (a5, (671705093532, 229)),
  (a6, (560648622608, 223)),
  (a7, (962655119880, 218)),
  (a8, (800023806350, 212)),
  (a9, (575289157720, 206))
]

private theorem psiBatch_mds_1 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_1 =
      some psiOut_mds_1 := by
  decide

private def psiSpecs_mds_2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (13601, 10, 366, 8925),
  (13642, 10, 367, 8949),
  (13683, 10, 369, 8998),
  (13723, 10, 370, 9023),
  (13764, 10, 372, 9071)
]

private def psiOut_mds_2 : List (ℕ × DyadQ) := [
  (a10, (860409727689, 201)),
  (a11, (626356667336, 195)),
  (a12, (842117750894, 190)),
  (a13, (1006083433568, 185)),
  (a14, (620964860441, 179))
]

private theorem psiBatch_mds_2 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_2 =
      some psiOut_mds_2 := by
  decide

private def psiSpecs_mds_3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (13805, 10, 373, 9096),
  (13845, 10, 375, 9145),
  (13886, 10, 376, 9169),
  (13927, 10, 378, 9218),
  (13967, 10, 379, 9242)
]

private def psiOut_mds_3 : List (ℕ × DyadQ) := [
  (a15, (730384099333, 174)),
  (a16, (755507351429, 169)),
  (a17, (797464578414, 164)),
  (a18, (820216272355, 159)),
  (a19, (715129423199, 154))
]

private theorem psiBatch_mds_3 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_3 =
      some psiOut_mds_3 := by
  decide

private def psiSpecs_mds_4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (14008, 10, 380, 9266),
  (14049, 10, 382, 9315),
  (14130, 10, 385, 9388),
  (14252, 10, 389, 9486),
  (14415, 10, 395, 9632)
]

private def psiOut_mds_4 : List (ℕ × DyadQ) := [
  (a20, (658162895545, 149)),
  (a21, (568295355186, 144)),
  (a22, (678251129506, 135)),
  (a23, (868445134611, 122)),
  (a24, (741256992151, 105))
]

private theorem psiBatch_mds_4 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_4 =
      some psiOut_mds_4 := by
  decide

private def cbs_mds : List (ℕ × DyadQ × DyadQ) := [
  (a0, pDyad0, (977799543102, 298)),
  (a1, pDyad1, (874652197661, 272)),
  (a2, pDyad2, (690146941689, 253)),
  (a3, pDyad3, (707151944035, 241)),
  (a4, pDyad4, (708711502893, 235)),
  (a5, pDyad5, (671705093532, 229)),
  (a6, pDyad6, (560648622608, 223)),
  (a7, pDyad7, (962655119880, 218)),
  (a8, pDyad8, (800023806350, 212)),
  (a9, pDyad9, (575289157720, 206)),
  (a10, pDyad10, (860409727689, 201)),
  (a11, pDyad11, (626356667336, 195)),
  (a12, pDyad12, (842117750894, 190)),
  (a13, pDyad13, (1006083433568, 185)),
  (a14, pDyad14, (620964860441, 179)),
  (a15, pDyad15, (730384099333, 174)),
  (a16, pDyad16, (755507351429, 169)),
  (a17, pDyad17, (797464578414, 164)),
  (a18, pDyad18, (820216272355, 159)),
  (a19, pDyad19, (715129423199, 154)),
  (a20, pDyad20, (658162895545, 149)),
  (a21, pDyad21, (568295355186, 144)),
  (a22, pDyad22, (678251129506, 135)),
  (a23, pDyad23, (868445134611, 122)),
  (a24, pDyad24, (741256992151, 105))
]

/-- Certified dyadic Abel-summation DFR upper bound under MDS uniform-message tie-breaking. -/
def abelResMds : DyadQ := (9471914408921458261560203102481869838375005396211993581, 383)

private theorem abelCheck_mds :
    abelEvalDyad n 0 dyadOne dyadZero cbs_mds = some abelResMds := by
  decide

private lemma cbs_mds_certs (ht : t * (128 * m) ≤ n) :
    ∀ c ∈ cbs_mds, 0 < c.1 ∧ c.1 ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico c.1 (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval c.2.1 ∧
      psiBound n n1 m t ht (1 / 2 : ℝ) (c.1 - 1) ≤ dyadEval c.2.2 := by
  have hpsi0 := certifyPsiBatchFast_sound (ht := ht) psiBatch_mds_0
  have hpsi1 := certifyPsiBatchFast_sound (ht := ht) psiBatch_mds_1
  have hpsi2 := certifyPsiBatchFast_sound (ht := ht) psiBatch_mds_2
  have hpsi3 := certifyPsiBatchFast_sound (ht := ht) psiBatch_mds_3
  have hpsi4 := certifyPsiBatchFast_sound (ht := ht) psiBatch_mds_4
  have htau : ((1 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) := by norm_num
  intro c hc
  simp only [cbs_mds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_0
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_1
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_2
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_3
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_4
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_5
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_6
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_7
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_8
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_9
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_10
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_11
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_12
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_13
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_14
  · exact mem_psi_step htau hpsi3 (by decide) he_tail_15
  · exact mem_psi_step htau hpsi3 (by decide) he_tail_16
  · exact mem_psi_step htau hpsi3 (by decide) he_tail_17
  · exact mem_psi_step htau hpsi3 (by decide) he_tail_18
  · exact mem_psi_step htau hpsi3 (by decide) he_tail_19
  · exact mem_psi_step htau hpsi4 (by decide) he_tail_20
  · exact mem_psi_step htau hpsi4 (by decide) he_tail_21
  · exact mem_psi_step htau hpsi4 (by decide) he_tail_22
  · exact mem_psi_step htau hpsi4 (by decide) he_tail_23
  · exact mem_psi_step htau hpsi4 (by decide) he_tail_24

/-! ### Part 3: Headline Pure-Kernel Certified `S_n`-DFR Theorems for `HQC-192` -/

theorem hqc192_sn_dfr_worst_le_abel
    (h : 56 * (128 * 5) ≤ 35851)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 56 → RMBlockMsg) :
    snWalkExp 35851 100 114 228
      (fun e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank cw e then 1 else 0) ≤
      dyadEval abelResWorst := by
  exact sn_dfr_worst_le_of_buckets ⟨2, by decide⟩ (by decide) (by decide)
    h (by decide) tieRank cw (cbs_worst_certs (by decide)) abelCheck_worst

theorem hqc192_dfr_worst_lt_tight
    (h : 56 * (128 * 5) ≤ 35851)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 56 → RMBlockMsg) :
    snWalkExp 35851 100 114 228
      (fun e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-(194 : ℤ)) :=
  (hqc192_sn_dfr_worst_le_abel h tieRank cw).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResWorst 194 = true))

theorem hqc192_dfr_lt_two_pow_neg192
    (h : 56 * (128 * 5) ≤ 35851)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 56 → RMBlockMsg) :
    snWalkExp 35851 100 114 228
      (fun e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-(192 : ℤ)) :=
  (hqc192_sn_dfr_worst_le_abel h tieRank cw).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResWorst 192 = true))

theorem hqc192_sn_dfr_mds_le_abel
    (h : 56 * (128 * 5) ≤ 35851)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 24 → RMBlockMsg) → (Fin 56 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 24 → RMBlockMsg,
      snWalkExp 35851 100 114 228
        (fun e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 24 ≤ dyadEval abelResMds := by
  exact sn_dfr_mds_le_of_buckets ⟨2, by decide⟩ (by decide) (by decide)
    h (by decide) (by decide) hinj hmds (cbs_mds_certs (by decide)) abelCheck_mds

theorem hqc192_dfr_mds_lt_tight
    (h : 56 * (128 * 5) ≤ 35851)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 24 → RMBlockMsg) → (Fin 56 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 24 → RMBlockMsg,
      snWalkExp 35851 100 114 228
        (fun e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 24 < (2 : ℝ) ^ (-(200 : ℤ)) :=
  (hqc192_sn_dfr_mds_le_abel h hinj hmds).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResMds 200 = true))

theorem hqc192_dfr_mds_lt_two_pow_neg192
    (h : 56 * (128 * 5) ≤ 35851)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 24 → RMBlockMsg) → (Fin 56 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 24 → RMBlockMsg,
      snWalkExp 35851 100 114 228
        (fun e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 24 < (2 : ℝ) ^ (-(192 : ℤ)) :=
  (hqc192_sn_dfr_mds_le_abel h hinj hmds).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResMds 192 = true))

end Papers.hqc_dfr_lean.Cert192
