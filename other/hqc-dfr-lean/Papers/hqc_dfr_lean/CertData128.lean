module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.hqc_dfr_lean.Cert128He

/-!
# Papers.hqc_dfr_lean.CertData128: Certified `S_n`-Model DFR Bounds for NIST `HQC-128`

Machine-checked pure-kernel certificate (`prec = 40`, `qBits = 10`, `23` buckets)
for both worst-case tie-breaking and MDS uniform-message tie-breaking on `hqc128`.
Pure-kernel decision procedures only (no compiler-trust reflection, zero floating point,
zero coordinate-independence heuristics, zero `set_option` overrides).
-/

@[expose] public section

namespace Papers.hqc_dfr_lean.Cert128

private def prec : ℕ := 40
private def n1 : ℕ := 46
private def m : ℕ := 3
private def t : ℕ := 16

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
  (5990, 10, 312, 3511),
  (6102, 10, 320, 3601),
  (6187, 10, 326, 3669),
  (6243, 10, 330, 3714),
  (6271, 10, 333, 3748),
  (6299, 10, 335, 3770),
  (6327, 10, 337, 3793),
  (6356, 10, 339, 3815)
]

private def psiOut_worst_0 : List (ℕ × DyadQ) := [
  (a0, (851353877097, 223)),
  (a1, (659122371923, 198)),
  (a2, (552093302821, 180)),
  (a3, (650573337189, 169)),
  (a4, (909022267095, 164)),
  (a5, (593685319547, 158)),
  (a6, (727480705972, 153)),
  (a7, (948925165435, 148))
]

private theorem psiBatch_worst_0 :
    certifyPsiBatchFast prec n n1 m t 2 166 psiSpecs_worst_0 =
      some psiOut_worst_0 := by
  decide

private def psiSpecs_worst_1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (6384, 10, 341, 3838),
  (6412, 10, 343, 3860),
  (6440, 10, 345, 3883),
  (6468, 10, 347, 3905),
  (6496, 10, 349, 3928),
  (6524, 10, 351, 3950),
  (6552, 10, 354, 3984),
  (6581, 10, 356, 4007)
]

private def psiOut_worst_1 : List (ℕ × DyadQ) := [
  (a8, (1020632636528, 143)),
  (a9, (1029135730087, 138)),
  (a10, (972464669563, 133)),
  (a11, (861035746553, 128)),
  (a12, (714098710687, 123)),
  (a13, (554680953921, 118)),
  (a14, (805403322286, 114)),
  (a15, (606057590339, 109))
]

private theorem psiBatch_worst_1 :
    certifyPsiBatchFast prec n n1 m t 2 166 psiSpecs_worst_1 =
      some psiOut_worst_1 := by
  decide

private def psiSpecs_worst_2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (6609, 10, 358, 4029),
  (6637, 10, 360, 4052),
  (6665, 10, 362, 4074),
  (6693, 10, 364, 4097),
  (6721, 10, 366, 4119),
  (6749, 10, 369, 4153),
  (6806, 10, 373, 4198)
]

private def psiOut_worst_2 : List (ℕ × DyadQ) := [
  (a16, (765307541795, 105)),
  (a17, (904192732111, 101)),
  (a18, (999519127970, 97)),
  (a19, (1033572006726, 93)),
  (a20, (999843603061, 89)),
  (a21, (899136687096, 85)),
  (a22, (647170082441, 77))
]

private theorem psiBatch_worst_2 :
    certifyPsiBatchFast prec n n1 m t 2 166 psiSpecs_worst_2 =
      some psiOut_worst_2 := by
  decide

private def cbs_worst : List (ℕ × DyadQ × DyadQ) := [
  (a0, pDyad0, (851353877097, 223)),
  (a1, pDyad1, (659122371923, 198)),
  (a2, pDyad2, (552093302821, 180)),
  (a3, pDyad3, (650573337189, 169)),
  (a4, pDyad4, (909022267095, 164)),
  (a5, pDyad5, (593685319547, 158)),
  (a6, pDyad6, (727480705972, 153)),
  (a7, pDyad7, (948925165435, 148)),
  (a8, pDyad8, (1020632636528, 143)),
  (a9, pDyad9, (1029135730087, 138)),
  (a10, pDyad10, (972464669563, 133)),
  (a11, pDyad11, (861035746553, 128)),
  (a12, pDyad12, (714098710687, 123)),
  (a13, pDyad13, (554680953921, 118)),
  (a14, pDyad14, (805403322286, 114)),
  (a15, pDyad15, (606057590339, 109)),
  (a16, pDyad16, (765307541795, 105)),
  (a17, pDyad17, (904192732111, 101)),
  (a18, pDyad18, (999519127970, 97)),
  (a19, pDyad19, (1033572006726, 93)),
  (a20, pDyad20, (999843603061, 89)),
  (a21, pDyad21, (899136687096, 85)),
  (a22, pDyad22, (647170082441, 77))
]

/-- Certified dyadic Abel-summation DFR upper bound under worst-case tie-breaking. -/
def abelResWorst : DyadQ := (659749725186299965525885080677233161167011522, 283)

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
  have htau : ((2 : ℕ) : ℝ) / 2 = (1 : ℝ) := by norm_num
  intro c hc
  simp only [cbs_worst, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_0
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_1
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_2
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_3
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_4
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_5
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_6
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_7
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_8
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_9
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_10
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_11
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_12
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_13
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_14
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_15
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_16
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_17
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_18
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_19
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_20
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_21
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_22

/-! ### Part 2: Saddlepoint-Robbins `Psi` Batches & Abel Bound (`mds`) -/

private def psiSpecs_mds_0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (5990, 10, 312, 3511),
  (6102, 10, 320, 3601),
  (6187, 10, 326, 3669),
  (6243, 10, 330, 3714),
  (6271, 10, 332, 3736),
  (6299, 10, 334, 3759),
  (6327, 10, 336, 3781),
  (6356, 10, 338, 3804)
]

private def psiOut_mds_0 : List (ℕ × DyadQ) := [
  (a0, (1072481494284, 231)),
  (a1, (1031384521660, 206)),
  (a2, (1026605957900, 188)),
  (a3, (681953552729, 176)),
  (a4, (1013161731893, 171)),
  (a5, (707162760464, 165)),
  (a6, (927413730011, 160)),
  (a7, (650976597445, 154))
]

private theorem psiBatch_mds_0 :
    certifyPsiBatchFast prec n n1 m t 1 167 psiSpecs_mds_0 =
      some psiOut_mds_0 := by
  decide

private def psiSpecs_mds_1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (6384, 10, 340, 3826),
  (6412, 10, 342, 3849),
  (6440, 10, 345, 3883),
  (6468, 10, 347, 3905),
  (6496, 10, 349, 3928),
  (6524, 10, 351, 3950),
  (6552, 10, 353, 3973),
  (6581, 10, 355, 3995)
]

private def psiOut_mds_1 : List (ℕ × DyadQ) := [
  (a8, (751286744013, 149)),
  (a9, (813768076404, 144)),
  (a10, (827599284359, 139)),
  (a11, (784796279437, 134)),
  (a12, (697680905561, 129)),
  (a13, (581386403001, 124)),
  (a14, (907935981938, 120)),
  (a15, (742704837148, 115))
]

private theorem psiBatch_mds_1 :
    certifyPsiBatchFast prec n n1 m t 1 167 psiSpecs_mds_1 =
      some psiOut_mds_1 := by
  decide

private def psiSpecs_mds_2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (6609, 10, 357, 4018),
  (6637, 10, 359, 4040),
  (6665, 10, 362, 4074),
  (6693, 10, 364, 4097),
  (6721, 10, 366, 4119),
  (6749, 10, 368, 4142),
  (6806, 10, 372, 4187)
]

private def psiOut_mds_2 : List (ℕ × DyadQ) := [
  (a16, (1015981583178, 111)),
  (a17, (650833021848, 106)),
  (a18, (781301592415, 102)),
  (a19, (870659563924, 98)),
  (a20, (908142470264, 94)),
  (a21, (886449814027, 90)),
  (a22, (759902559130, 82))
]

private theorem psiBatch_mds_2 :
    certifyPsiBatchFast prec n n1 m t 1 167 psiSpecs_mds_2 =
      some psiOut_mds_2 := by
  decide

private def cbs_mds : List (ℕ × DyadQ × DyadQ) := [
  (a0, pDyad0, (1072481494284, 231)),
  (a1, pDyad1, (1031384521660, 206)),
  (a2, pDyad2, (1026605957900, 188)),
  (a3, pDyad3, (681953552729, 176)),
  (a4, pDyad4, (1013161731893, 171)),
  (a5, pDyad5, (707162760464, 165)),
  (a6, pDyad6, (927413730011, 160)),
  (a7, pDyad7, (650976597445, 154)),
  (a8, pDyad8, (751286744013, 149)),
  (a9, pDyad9, (813768076404, 144)),
  (a10, pDyad10, (827599284359, 139)),
  (a11, pDyad11, (784796279437, 134)),
  (a12, pDyad12, (697680905561, 129)),
  (a13, pDyad13, (581386403001, 124)),
  (a14, pDyad14, (907935981938, 120)),
  (a15, pDyad15, (742704837148, 115)),
  (a16, pDyad16, (1015981583178, 111)),
  (a17, pDyad17, (650833021848, 106)),
  (a18, pDyad18, (781301592415, 102)),
  (a19, pDyad19, (870659563924, 98)),
  (a20, pDyad20, (908142470264, 94)),
  (a21, pDyad21, (886449814027, 90)),
  (a22, pDyad22, (759902559130, 82))
]

/-- Certified dyadic Abel-summation DFR upper bound under MDS uniform-message tie-breaking. -/
def abelResMds : DyadQ := (242298213720859530262725853879710898444997652, 288)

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
  have htau : ((1 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) := by norm_num
  intro c hc
  simp only [cbs_mds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_0
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_1
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_2
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_3
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_4
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_5
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_6
  · exact mem_psi_step htau hpsi0 (by decide) he_tail_7
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_8
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_9
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_10
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_11
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_12
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_13
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_14
  · exact mem_psi_step htau hpsi1 (by decide) he_tail_15
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_16
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_17
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_18
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_19
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_20
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_21
  · exact mem_psi_step htau hpsi2 (by decide) he_tail_22

/-! ### Part 3: Headline Pure-Kernel Certified `S_n`-DFR Theorems for `HQC-128` -/

theorem hqc128_sn_dfr_worst_le_abel
    (h : 46 * (128 * 3) ≤ 17669)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 46 → RMBlockMsg) :
    snWalkExp 17669 66 75 150
      (fun e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank cw e then 1 else 0) ≤
      dyadEval abelResWorst := by
  exact sn_dfr_worst_le_of_buckets ⟨1, by decide⟩ (by decide) (by decide)
    h (by decide) tieRank cw (cbs_worst_certs (by decide)) abelCheck_worst

theorem hqc128_dfr_worst_lt_tight
    (h : 46 * (128 * 3) ≤ 17669)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 46 → RMBlockMsg) :
    snWalkExp 17669 66 75 150
      (fun e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-(134 : ℤ)) :=
  (hqc128_sn_dfr_worst_le_abel h tieRank cw).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResWorst 134 = true))

theorem hqc128_dfr_lt_two_pow_neg128
    (h : 46 * (128 * 3) ≤ 17669)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 46 → RMBlockMsg) :
    snWalkExp 17669 66 75 150
      (fun e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-(128 : ℤ)) :=
  (hqc128_sn_dfr_worst_le_abel h tieRank cw).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResWorst 128 = true))

theorem hqc128_sn_dfr_mds_le_abel
    (h : 46 * (128 * 3) ≤ 17669)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 16 → RMBlockMsg) → (Fin 46 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 16 → RMBlockMsg,
      snWalkExp 17669 66 75 150
        (fun e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 16 ≤ dyadEval abelResMds := by
  exact sn_dfr_mds_le_of_buckets ⟨1, by decide⟩ (by decide) (by decide)
    h (by decide) (by decide) hinj hmds (cbs_mds_certs (by decide)) abelCheck_mds

theorem hqc128_dfr_mds_lt_tight
    (h : 46 * (128 * 3) ≤ 17669)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 16 → RMBlockMsg) → (Fin 46 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 16 → RMBlockMsg,
      snWalkExp 17669 66 75 150
        (fun e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 16 < (2 : ℝ) ^ (-(140 : ℤ)) :=
  (hqc128_sn_dfr_mds_le_abel h hinj hmds).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResMds 140 = true))

theorem hqc128_dfr_mds_lt_two_pow_neg128
    (h : 46 * (128 * 3) ≤ 17669)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 16 → RMBlockMsg) → (Fin 46 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 16 → RMBlockMsg,
      snWalkExp 17669 66 75 150
        (fun e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 16 < (2 : ℝ) ^ (-(128 : ℤ)) :=
  (hqc128_sn_dfr_mds_le_abel h hinj hmds).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResMds 128 = true))

end Papers.hqc_dfr_lean.Cert128
