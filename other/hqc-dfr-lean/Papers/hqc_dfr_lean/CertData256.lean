module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.hqc_dfr_lean.Cert256HeA
public import Papers.hqc_dfr_lean.Cert256HeB

/-!
# Papers.hqc_dfr_lean.CertData256: Certified `S_n`-Model DFR Bounds for NIST `HQC-256`

Machine-checked pure-kernel certificate (`prec = 40`, `qBits = 10`, `26` buckets)
for both worst-case tie-breaking and MDS uniform-message tie-breaking on `hqc256`.
Pure-kernel decision procedures only (no compiler-trust reflection, zero floating point,
zero coordinate-independence heuristics, zero `set_option` overrides).
-/

@[expose] public section

namespace Papers.hqc_dfr_lean.Cert256

private def prec : ℕ := 40
private def n1 : ℕ := 90
private def m : ℕ := 5
private def t : ℕ := 30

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
  (21443, 10, 354, 13288),
  (21650, 10, 359, 13475),
  (21806, 10, 362, 13588),
  (21910, 10, 365, 13701),
  (21962, 10, 366, 13738)
]

private def psiOut_worst_0 : List (ℕ × DyadQ) := [
  (a0, (968610042199, 392)),
  (a1, (963780560913, 359)),
  (a2, (1028143560955, 335)),
  (a3, (812616808375, 319)),
  (a4, (660042537265, 311))
]

private theorem psiBatch_worst_0 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_0 =
      some psiOut_worst_0 := by
  decide

private def psiSpecs_worst_1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (22014, 10, 367, 13776),
  (22065, 10, 368, 13813),
  (22117, 10, 369, 13851),
  (22169, 10, 370, 13888),
  (22221, 10, 372, 13963)
]

private def psiOut_worst_1 : List (ℕ × DyadQ) := [
  (a5, (1018979347236, 304)),
  (a6, (675942857918, 296)),
  (a7, (942414260786, 289)),
  (a8, (624047390855, 281)),
  (a9, (779170645041, 274))
]

private theorem psiBatch_worst_1 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_1 =
      some psiOut_worst_1 := by
  decide

private def psiSpecs_worst_2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (22273, 10, 373, 14001),
  (22325, 10, 374, 14038),
  (22377, 10, 375, 14076),
  (22429, 10, 376, 14113),
  (22481, 10, 377, 14151)
]

private def psiOut_worst_2 : List (ℕ × DyadQ) := [
  (a10, (902691052415, 267)),
  (a11, (992614349663, 260)),
  (a12, (1035778004841, 253)),
  (a13, (1025495523688, 246)),
  (a14, (963145676459, 239))
]

private theorem psiBatch_worst_2 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_2 =
      some psiOut_worst_2 := by
  decide

private def psiSpecs_worst_3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (22533, 10, 379, 14226),
  (22584, 10, 380, 14264),
  (22636, 10, 381, 14301),
  (22688, 10, 382, 14339),
  (22740, 10, 383, 14376)
]

private def psiOut_worst_3 : List (ℕ × DyadQ) := [
  (a15, (851519953858, 232)),
  (a16, (637785147088, 225)),
  (a17, (989219176191, 219)),
  (a18, (727051249023, 212)),
  (a19, (1012728263514, 206))
]

private theorem psiBatch_worst_3 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_3 =
      some psiOut_worst_3 := by
  decide

private def psiSpecs_worst_4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (22792, 10, 384, 14414),
  (22844, 10, 386, 14489),
  (22948, 10, 388, 14564),
  (23103, 10, 392, 14714),
  (23311, 10, 396, 14864)
]

private def psiOut_worst_4 : List (ℕ × DyadQ) := [
  (a20, (668242706932, 199)),
  (a21, (819653978373, 193)),
  (a22, (1015916945307, 181)),
  (a23, (850572572047, 163)),
  (a24, (604800600732, 140))
]

private theorem psiBatch_worst_4 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_4 =
      some psiOut_worst_4 := by
  decide

private def psiSpecs_worst_5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (23519, 10, 401, 15052)
]

private def psiOut_worst_5 : List (ℕ × DyadQ) := [
  (a25, (624551830613, 119))
]

private theorem psiBatch_worst_5 :
    certifyPsiBatchFast prec n n1 m t 2 286 psiSpecs_worst_5 =
      some psiOut_worst_5 := by
  decide

private def cbs_worst : List (ℕ × DyadQ × DyadQ) := [
  (a0, pDyad0, (968610042199, 392)),
  (a1, pDyad1, (963780560913, 359)),
  (a2, pDyad2, (1028143560955, 335)),
  (a3, pDyad3, (812616808375, 319)),
  (a4, pDyad4, (660042537265, 311)),
  (a5, pDyad5, (1018979347236, 304)),
  (a6, pDyad6, (675942857918, 296)),
  (a7, pDyad7, (942414260786, 289)),
  (a8, pDyad8, (624047390855, 281)),
  (a9, pDyad9, (779170645041, 274)),
  (a10, pDyad10, (902691052415, 267)),
  (a11, pDyad11, (992614349663, 260)),
  (a12, pDyad12, (1035778004841, 253)),
  (a13, pDyad13, (1025495523688, 246)),
  (a14, pDyad14, (963145676459, 239)),
  (a15, pDyad15, (851519953858, 232)),
  (a16, pDyad16, (637785147088, 225)),
  (a17, pDyad17, (989219176191, 219)),
  (a18, pDyad18, (727051249023, 212)),
  (a19, pDyad19, (1012728263514, 206)),
  (a20, pDyad20, (668242706932, 199)),
  (a21, pDyad21, (819653978373, 193)),
  (a22, pDyad22, (1015916945307, 181)),
  (a23, pDyad23, (850572572047, 163)),
  (a24, pDyad24, (604800600732, 140)),
  (a25, pDyad25, (624551830613, 119))
]

/-- Certified dyadic Abel-summation DFR upper bound under worst-case tie-breaking. -/
def abelResWorst : DyadQ := (9831566600959408034918787522714527176017936413336825160, 444)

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
  have hpsi5 := certifyPsiBatchFast_sound (ht := ht) psiBatch_worst_5
  have htau : ((2 : ℕ) : ℝ) / 2 = (1 : ℝ) := by norm_num
  intro c hc
  simp only [cbs_worst, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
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
  · exact mem_psi_step htau hpsi5 (by decide) he_tail_25

/-! ### Part 2: Saddlepoint-Robbins `Psi` Batches & Abel Bound (`mds`) -/

private def psiSpecs_mds_0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (21443, 10, 354, 13288),
  (21650, 10, 359, 13475),
  (21806, 10, 362, 13588),
  (21910, 10, 364, 13663),
  (21962, 10, 366, 13738)
]

private def psiOut_mds_0 : List (ℕ × DyadQ) := [
  (a0, (564482407558, 403)),
  (a1, (726718649464, 370)),
  (a2, (910152491527, 346)),
  (a3, (824963052443, 330)),
  (a4, (728943677108, 322))
]

private theorem psiBatch_mds_0 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_0 =
      some psiOut_mds_0 := by
  decide

private def psiSpecs_mds_1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (22014, 10, 367, 13776),
  (22065, 10, 368, 13813),
  (22117, 10, 369, 13851),
  (22169, 10, 370, 13888),
  (22221, 10, 371, 13926)
]

private def psiOut_mds_1 : List (ℕ × DyadQ) := [
  (a5, (595464790394, 314)),
  (a6, (836501343320, 307)),
  (a7, (617793329757, 299)),
  (a8, (867288279615, 292)),
  (a9, (578468588231, 284))
]

private theorem psiBatch_mds_1 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_1 =
      some psiOut_mds_1 := by
  decide

private def psiSpecs_mds_2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (22273, 10, 372, 13963),
  (22325, 10, 374, 14038),
  (22377, 10, 375, 14076),
  (22429, 10, 376, 14113),
  (22481, 10, 377, 14151)
]

private def psiOut_mds_2 : List (ℕ × DyadQ) := [
  (a10, (733146132586, 277)),
  (a11, (875715826923, 270)),
  (a12, (971332026808, 263)),
  (a13, (1022804131378, 256)),
  (a14, (1022224765083, 249))
]

private theorem psiBatch_mds_2 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_2 =
      some psiOut_mds_2 := by
  decide

private def psiSpecs_mds_3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (22533, 10, 378, 14189),
  (22584, 10, 379, 14226),
  (22636, 10, 381, 14301),
  (22688, 10, 382, 14339),
  (22740, 10, 383, 14376)
]

private def psiOut_mds_3 : List (ℕ × DyadQ) := [
  (a15, (969523304403, 242)),
  (a16, (795742256911, 235)),
  (a17, (676773513966, 228)),
  (a18, (1061454495415, 222)),
  (a19, (789184520441, 215))
]

private theorem psiBatch_mds_3 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_3 =
      some psiOut_mds_3 := by
  decide

private def psiSpecs_mds_4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (22792, 10, 384, 14414),
  (22844, 10, 385, 14451),
  (22948, 10, 388, 14564),
  (23103, 10, 391, 14677),
  (23311, 10, 396, 14864)
]

private def psiOut_mds_4 : List (ℕ × DyadQ) := [
  (a20, (556185201915, 208)),
  (a21, (743009191193, 202)),
  (a22, (552887642581, 189)),
  (a23, (573718971825, 171)),
  (a24, (574982636777, 148))
]

private theorem psiBatch_mds_4 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_4 =
      some psiOut_mds_4 := by
  decide

private def psiSpecs_mds_5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (23519, 10, 401, 15052)
]

private def psiOut_mds_5 : List (ℕ × DyadQ) := [
  (a25, (851584716585, 127))
]

private theorem psiBatch_mds_5 :
    certifyPsiBatchFast prec n n1 m t 1 287 psiSpecs_mds_5 =
      some psiOut_mds_5 := by
  decide

private def cbs_mds : List (ℕ × DyadQ × DyadQ) := [
  (a0, pDyad0, (564482407558, 403)),
  (a1, pDyad1, (726718649464, 370)),
  (a2, pDyad2, (910152491527, 346)),
  (a3, pDyad3, (824963052443, 330)),
  (a4, pDyad4, (728943677108, 322)),
  (a5, pDyad5, (595464790394, 314)),
  (a6, pDyad6, (836501343320, 307)),
  (a7, pDyad7, (617793329757, 299)),
  (a8, pDyad8, (867288279615, 292)),
  (a9, pDyad9, (578468588231, 284)),
  (a10, pDyad10, (733146132586, 277)),
  (a11, pDyad11, (875715826923, 270)),
  (a12, pDyad12, (971332026808, 263)),
  (a13, pDyad13, (1022804131378, 256)),
  (a14, pDyad14, (1022224765083, 249)),
  (a15, pDyad15, (969523304403, 242)),
  (a16, pDyad16, (795742256911, 235)),
  (a17, pDyad17, (676773513966, 228)),
  (a18, pDyad18, (1061454495415, 222)),
  (a19, pDyad19, (789184520441, 215)),
  (a20, pDyad20, (556185201915, 208)),
  (a21, pDyad21, (743009191193, 202)),
  (a22, pDyad22, (552887642581, 189)),
  (a23, pDyad23, (573718971825, 171)),
  (a24, pDyad24, (574982636777, 148)),
  (a25, pDyad25, (851584716585, 127))
]

/-- Certified dyadic Abel-summation DFR upper bound under MDS uniform-message tie-breaking. -/
def abelResMds : DyadQ := (2694617315467330476548368748552954243121108543686319720, 452)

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
  have hpsi5 := certifyPsiBatchFast_sound (ht := ht) psiBatch_mds_5
  have htau : ((1 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) := by norm_num
  intro c hc
  simp only [cbs_mds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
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
  · exact mem_psi_step htau hpsi5 (by decide) he_tail_25

/-! ### Part 3: Headline Pure-Kernel Certified `S_n`-DFR Theorems for `HQC-256` -/

theorem hqc256_sn_dfr_worst_le_abel
    (h : 90 * (128 * 5) ≤ 57637)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 90 → RMBlockMsg) :
    snWalkExp 57637 131 149 298
      (fun e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank cw e then 1 else 0) ≤
      dyadEval abelResWorst := by
  exact sn_dfr_worst_le_of_buckets ⟨2, by decide⟩ (by decide) (by decide)
    h (by decide) tieRank cw (cbs_worst_certs (by decide)) abelCheck_worst

theorem hqc256_dfr_worst_lt_tight
    (h : 90 * (128 * 5) ≤ 57637)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 90 → RMBlockMsg) :
    snWalkExp 57637 131 149 298
      (fun e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-(261 : ℤ)) :=
  (hqc256_sn_dfr_worst_le_abel h tieRank cw).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResWorst 261 = true))

theorem hqc256_dfr_lt_two_pow_neg256
    (h : 90 * (128 * 5) ≤ 57637)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 90 → RMBlockMsg) :
    snWalkExp 57637 131 149 298
      (fun e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-(256 : ℤ)) :=
  (hqc256_sn_dfr_worst_le_abel h tieRank cw).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResWorst 256 = true))

theorem hqc256_sn_dfr_mds_le_abel
    (h : 90 * (128 * 5) ≤ 57637)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 32 → RMBlockMsg) → (Fin 90 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 32 → RMBlockMsg,
      snWalkExp 57637 131 149 298
        (fun e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 32 ≤ dyadEval abelResMds := by
  exact sn_dfr_mds_le_of_buckets ⟨2, by decide⟩ (by decide) (by decide)
    h (by decide) (by decide) hinj hmds (cbs_mds_certs (by decide)) abelCheck_mds

theorem hqc256_dfr_mds_lt_tight
    (h : 90 * (128 * 5) ≤ 57637)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 32 → RMBlockMsg) → (Fin 90 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 32 → RMBlockMsg,
      snWalkExp 57637 131 149 298
        (fun e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 32 < (2 : ℝ) ^ (-(271 : ℤ)) :=
  (hqc256_sn_dfr_mds_le_abel h hinj hmds).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResMds 271 = true))

theorem hqc256_dfr_mds_lt_two_pow_neg256
    (h : 90 * (128 * 5) ≤ 57637)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 32 → RMBlockMsg) → (Fin 90 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 32 → RMBlockMsg,
      snWalkExp 57637 131 149 298
        (fun e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 32 < (2 : ℝ) ^ (-(256 : ℤ)) :=
  (hqc256_sn_dfr_mds_le_abel h hinj hmds).trans_lt
    (dyadLtPow2Neg_sound (by decide : dyadLtPow2Neg abelResMds 256 = true))

end Papers.hqc_dfr_lean.Cert256
