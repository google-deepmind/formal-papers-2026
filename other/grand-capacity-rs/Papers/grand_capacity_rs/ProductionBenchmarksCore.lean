module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.LosslessMcaLift

import Mathlib.Tactic

/-!
# Table 2 Certificate Engine and 186-bit KoalaBear^6 Benchmarks (14 Rows)

Provides structural unrolling for `B_1 = 3`, the exact bit-security certification engine
`certify_verR_row`, exact integer certificates for all 14 benchmark parameter rows, and all
14 kernel-checked `KoalaBear^6` theorems.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 1: Concrete Field-Size Thresholds -/

/-- KoalaBear 31-bit prime `p_KB = 2^31 - 2^24 + 1 = 2130706433`. -/
@[expose] def pKoalaBear : ℕ := 2 ^ 31 - 2 ^ 24 + 1

/-- 186-bit KoalaBear sextic extension cardinality `q_KB6 = (2^31 - 2^24 + 1)^6`. -/
@[expose] def qKoala6 : ℕ := pKoalaBear ^ 6

/-- Goldilocks 64-bit prime `p_GL = 2^64 - 2^32 + 1 = 18446744069414584321`. -/
@[expose] def pGoldilocks : ℕ := 2 ^ 64 - 2 ^ 32 + 1

/-- 192-bit Goldilocks cubic extension cardinality `q_GL3 = (2^64 - 2^32 + 1)^3`. -/
@[expose] def qGoldilocks3 : ℕ := pGoldilocks ^ 3

/-- Standard 256-bit prime lower bound `q_256 = 2^256 - 2^32 - 977` (secp256k1 prime). -/
@[expose] def qSecp256 : ℕ := 2 ^ 256 - 2 ^ 32 - 977

/-- Standard 384-bit prime lower bound `q_384 = 2^384 - 2^128 - 2^96 + 2^32 - 1` (NIST P-384). -/
@[expose] def qP384 : ℕ := 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1

/-- Rewrites `qSecp256` with exponents below Lean's default `256` threshold. -/
lemma qSecp256_rewrite : qSecp256 = (2 ^ 128) ^ 2 - 2 ^ 32 - 977 := by
  unfold qSecp256; rw [← pow_mul]

/-- Rewrites `qP384` with exponents below Lean's default `256` threshold. -/
lemma qP384_rewrite : qP384 = (2 ^ 128) ^ 3 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 := by
  unfold qP384; rw [← pow_mul]

/-- Splits a large power of two `2 ^ b = 2 ^ a * 2 ^ c` for kernel `norm_num`. -/
lemma pow_two_split_le (P b a c Q : ℕ) (hbc : b = a + c)
    (hle : P * (2 ^ a * 2 ^ c) ≤ Q) : P * 2 ^ b ≤ Q := by
  rwa [hbc, pow_add]

/-! ## Section 2: Structural Unrolling for `B_1 = 3` (Pure Kernel-Checked Arithmetic) -/

/-- Single `i_1`-term of `gu1Dim`. -/
def gu1DimTerm (K T m i₁ : ℕ) : ℕ :=
  if (K - 2) * i₁ ≤ m * T - 1 then
    let i0m := (m * T - 1 - (K - 2) * i₁) / (K - 1)
    let base := m * T - (K - 2) * i₁
    (i0m + 1) * base - (K - 1) * (i0m * (i0m + 1) / 2)
  else 0

/-- Single `i_1`-term of `gu1SN`. -/
def gu1SNTerm (K T m i₁ : ℕ) : ℕ :=
  if (K - 2) * i₁ ≤ m * T - 1 then
    let i0m := (m * T - 1 - (K - 2) * i₁) / (K - 1)
    let base := m * T - (K - 2) * i₁
    (base * (i0m * (i0m + 1) / 2) - (K - 1) * (i0m * (i0m + 1) * (2 * i0m + 1) / 6)) +
      i₁ * ((i0m + 1) * base - (K - 1) * (i0m * (i0m + 1) / 2))
  else 0

/-- Single `i_1`-term of `gu1L0`. -/
def gu1L0Term (K T m i₁ : ℕ) : ℕ :=
  if (K - 2) * i₁ ≤ m * T - 1 then gu1I0Max K T m i₁ + i₁ else 0

lemma gu1Dim_B3 (K T m : ℕ) :
    gu1Dim K T m 3 =
      gu1DimTerm K T m 0 + gu1DimTerm K T m 1 + gu1DimTerm K T m 2 + gu1DimTerm K T m 3 := by
  change ∑ i₁ ∈ Finset.range 4, gu1DimTerm K T m i₁ = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

lemma gu1SN_B3 (K T m : ℕ) :
    gu1SN K T m 3 =
      gu1SNTerm K T m 0 + gu1SNTerm K T m 1 + gu1SNTerm K T m 2 + gu1SNTerm K T m 3 := by
  change ∑ i₁ ∈ Finset.range 4, gu1SNTerm K T m i₁ = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

lemma gu1L0_B3 (K T m : ℕ) :
    gu1L0 K T m 3 =
      max (max (max (gu1L0Term K T m 0) (gu1L0Term K T m 1)) (gu1L0Term K T m 2))
        (gu1L0Term K T m 3) := by
  change (Finset.range 4).sup (gu1L0Term K T m) = _
  have h4 : Finset.range 4 = insert 3 (insert 2 (insert 1 ({0} : Finset ℕ))) := by decide
  rw [h4, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
  simp [max_comm, max_assoc]

/-- Truncating the inner `i_0`-sum of `gu1LocalRank` at `m` when `m <= i0m`. -/
private lemma sum_localRank_inner_eq (m B₁ i₁ i0m : ℕ) (hge : m ≤ i0m) :
    (∑ i₀ ∈ Finset.range (i0m + 1), (m - gu1Ord B₁ i₀ i₁)) =
      ∑ i₀ ∈ Finset.range (m + 1), (m - gu1Ord B₁ i₀ i₁) := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hge)) ?_
  intro i₀ _ hi₀_not
  have hgt : m < i₀ := by
    rw [Finset.mem_range] at hi₀_not; omega
  unfold gu1Ord
  omega

/-- Truncating the inner `i_0`-sum of `gu1SC` at `m` when `m <= i0m`. -/
private lemma sum_localSC_inner_eq (m B₁ i₁ i0m : ℕ) (hge : m ≤ i0m) :
    (∑ i₀ ∈ Finset.range (i0m + 1), (i₀ + i₁) * (m - gu1Ord B₁ i₀ i₁)) =
      ∑ i₀ ∈ Finset.range (m + 1), (i₀ + i₁) * (m - gu1Ord B₁ i₀ i₁) := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hge)) ?_
  intro i₀ _ hi₀_not
  have hgt : m < i₀ := by
    rw [Finset.mem_range] at hi₀_not; omega
  have h0 : m - gu1Ord B₁ i₀ i₁ = 0 := by unfold gu1Ord; omega
  simp [h0]

/-- Exact unrolling of `gu1LocalRank` at `B_1 = 3`. -/
lemma gu1LocalRank_B3_eq (K T m : ℕ)
    (hle3 : (K - 2) * 3 ≤ m * T - 1)
    (hm0 : m ≤ gu1I0Max K T m 0) (hm1 : m ≤ gu1I0Max K T m 1)
    (hm2 : m ≤ gu1I0Max K T m 2) (hm3 : m ≤ gu1I0Max K T m 3) :
    gu1LocalRank K T m 3 =
      ∑ i₁ ∈ Finset.range 4, ∑ i₀ ∈ Finset.range (m + 1), (m - gu1Ord 3 i₀ i₁) := by
  unfold gu1LocalRank
  refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
  have hi₁4 : i₁ < 4 := Finset.mem_range.mp hi₁
  have hle : (K - 2) * i₁ ≤ m * T - 1 :=
    le_trans (Nat.mul_le_mul_left _ (by omega : i₁ ≤ 3)) hle3
  rw [ite_eq_left hle]
  refine sum_localRank_inner_eq m 3 i₁ _ ?_
  interval_cases i₁ <;> assumption

/-- Exact unrolling of `gu1SC` at `B_1 = 3`. -/
lemma gu1SC_B3_eq (K T m : ℕ)
    (hle3 : (K - 2) * 3 ≤ m * T - 1)
    (hm0 : m ≤ gu1I0Max K T m 0) (hm1 : m ≤ gu1I0Max K T m 1)
    (hm2 : m ≤ gu1I0Max K T m 2) (hm3 : m ≤ gu1I0Max K T m 3) :
    gu1SC K T m 3 =
      ∑ i₁ ∈ Finset.range 4, ∑ i₀ ∈ Finset.range (m + 1), (i₀ + i₁) * (m - gu1Ord 3 i₀ i₁) := by
  unfold gu1SC
  refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
  have hi₁4 : i₁ < 4 := Finset.mem_range.mp hi₁
  have hle : (K - 2) * i₁ ≤ m * T - 1 :=
    le_trans (Nat.mul_le_mul_left _ (by omega : i₁ ≤ 3)) hle3
  rw [ite_eq_left hle]
  refine sum_localSC_inner_eq m 3 i₁ _ ?_
  interval_cases i₁ <;> assumption

private lemma localRank_B3_m14 :
    (∑ i₁ ∈ Finset.range 4, ∑ i₀ ∈ Finset.range 15, (14 - gu1Ord 3 i₀ i₁)) = 350 := by decide

private lemma localRank_B3_m10 :
    (∑ i₁ ∈ Finset.range 4, ∑ i₀ ∈ Finset.range 11, (10 - gu1Ord 3 i₀ i₁)) = 174 := by decide

private lemma localRank_B3_m8 :
    (∑ i₁ ∈ Finset.range 4, ∑ i₀ ∈ Finset.range 9, (8 - gu1Ord 3 i₀ i₁)) = 110 := by decide

private lemma localRank_B3_m7 :
    (∑ i₁ ∈ Finset.range 4, ∑ i₀ ∈ Finset.range 8, (7 - gu1Ord 3 i₀ i₁)) = 84 := by decide

private lemma localSC_B3_m14 :
    (∑ i₁ ∈ Finset.range 4, ∑ i₀ ∈ Finset.range 15, (i₀ + i₁) * (14 - gu1Ord 3 i₀ i₁)) = 1910 := by
      decide

private lemma localSC_B3_m10 :
    (∑ i₁ ∈ Finset.range 4, ∑ i₀ ∈ Finset.range 11, (i₀ + i₁) * (10 - gu1Ord 3 i₀ i₁)) = 726 := by
      decide

private lemma localSC_B3_m8 :
    (∑ i₁ ∈ Finset.range 4, ∑ i₀ ∈ Finset.range 9, (i₀ + i₁) * (8 - gu1Ord 3 i₀ i₁)) = 390 := by
      decide

private lemma localSC_B3_m7 :
    (∑ i₁ ∈ Finset.range 4, ∑ i₀ ∈ Finset.range 8, (i₀ + i₁) * (7 - gu1Ord 3 i₀ i₁)) = 272 := by
      decide

/-! ## Section 3: Generic Row-to-Soundness Bridge (`certify_verR_row`) -/

/-- Exact certified soundness bundle for a concrete order-1 parameter tuple `(n, K, T, m, B_1)`
with exact bounds `(L, P)` (`P = verRPStar`) over ANY finite field `F` of size `q >= q_min` with
`CharGt F K`, guaranteeing `sec_bits` bits of security (`Pr_lin <= 2^(-sec_bits)` and
`Pr_aff <= 2^(-sec_bits)`) using only `L * P <= q_min` and `P * 2^sec_bits <= q_min`. -/
theorem certify_verR_row
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (n K T m_gu B₁ L P q_min sec_bits : ℕ)
    (hD : D.card = n) (hchar : CharGt F K) (hq_min : q_min ≤ Fintype.card F)
    (hK : 2 ≤ K) (hKT : K ≤ T) (hTn : T ≤ n)
    (hm_gu : 1 ≤ m_gu) (hB1 : 1 ≤ B₁)
    (h2B : 2 * B₁ ≤ gu1L0 K T m_gu B₁)
    (hchar_r0 : (2 * B₁ - 1) * gu1L0 K T m_gu B₁ < K)
    (hsurplus : n * gu1LocalRank K T m_gu B₁ < gu1Dim K T m_gu B₁)
    (hL_eq : verRL n K T m_gu B₁ = L)
    (hP_eq : verRPStar n K T m_gu B₁ = P)
    (hLP : L * P ≤ q_min)
    (hsec : P * 2 ^ sec_bits ≤ q_min) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < K) ∧
        T ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ L) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D K T u →
      (badLinearShifts D K T u).card * q ≤ P * q ^ m ∧
      (1 ≤ m → (badLinearShifts D K T u).card ≤ P * q ^ (m - 1)) ∧
      (badLinearShifts D K T u).card * 2 ^ sec_bits ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D K T (Fin.cons u₀ u) →
      (badAffineCombShifts D K T u₀ u).card * q ≤ P * q ^ k ∧
      (badAffineCombShifts D K T u₀ u).card * 2 ^ sec_bits ≤ q ^ k) := by
  subst hD
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hLP_q : verRL D.card K T m_gu B₁ * verRPStar D.card K T m_gu B₁ ≤ q := by
    rw [hL_eq, hP_eq]; exact le_trans hLP hq_min
  obtain ⟨hlist, hlin, haff⟩ := grandCapacity_full_mRow_mca_verR D K T m_gu B₁
    hchar hK hKT hTn hm_gu hB1 h2B hchar_r0 hsurplus hLP_q
  rw [hL_eq] at hlist
  rw [hP_eq] at hlin haff
  have hPsec_q : P * 2 ^ sec_bits ≤ q := le_trans hsec hq_min
  refine ⟨hlist, ?_, ?_⟩
  · intro m u hnoCA
    obtain ⟨h1, hpred⟩ := hlin u hnoCA
    refine ⟨h1, hpred, ?_⟩
    have hmul : ((badLinearShifts D K T u).card * 2 ^ sec_bits) * q ≤ q ^ m * q := by
      calc ((badLinearShifts D K T u).card * 2 ^ sec_bits) * q
          = ((badLinearShifts D K T u).card * q) * 2 ^ sec_bits := by ring
        _ ≤ (P * q ^ m) * 2 ^ sec_bits := Nat.mul_le_mul_right _ h1
        _ = (P * 2 ^ sec_bits) * q ^ m := by ring
        _ ≤ q * q ^ m := Nat.mul_le_mul_right _ hPsec_q
        _ = q ^ m * q := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul hq_pos
  · intro k u₀ u hnoCA
    have h1 := haff u₀ u hnoCA
    refine ⟨h1, ?_⟩
    have hmul : ((badAffineCombShifts D K T u₀ u).card * 2 ^ sec_bits) * q ≤ q ^ k * q := by
      calc ((badAffineCombShifts D K T u₀ u).card * 2 ^ sec_bits) * q
          = ((badAffineCombShifts D K T u₀ u).card * q) * 2 ^ sec_bits := by ring
        _ ≤ (P * q ^ k) * 2 ^ sec_bits := Nat.mul_le_mul_right _ h1
        _ = (P * 2 ^ sec_bits) * q ^ k := by ring
        _ ≤ q * q ^ k := Nat.mul_le_mul_right _ hPsec_q
        _ = q ^ k * q := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul hq_pos

/-- Generic proof builder turning the 5 unrolled `B_1 = 3` identities into the exact certified
tuple `(L_0, C, N, A_*, L, P_*)`. -/
private lemma mkVerRRowCert {n K T m N C SN SC L0 A L P : ℕ}
    (hdim : gu1Dim K T m 3 = N)
    (hrank : gu1LocalRank K T m 3 = C)
    (hSN : gu1SN K T m 3 = SN)
    (hSC : gu1SC K T m 3 = SC)
    (hL0 : gu1L0 K T m 3 = L0)
    (hA_val : max L0 ((SN - n * SC) / (N - n * C)) = A)
    (hL_val : 2 * 3 * L0 +
        cdiv (n * (L0 * min ((2 * K - 5) * (L0 - 1) + 1) ((2 * K - 5) * (3 - 1) + (K - 1)) +
          3 * ((2 * K - 5) * (L0 - 1) + 1) -
          3 * min ((2 * K - 5) * (L0 - 1) + 1) ((2 * K - 5) * (3 - 1) + (K - 1))))
          (T - K + 1) = L)
    (hP_val :
      let ry := L0 * min ((2 * K - 5) * (L0 - 1) + 1) ((2 * K - 5) * (3 - 1) + (K - 1)) +
        3 * ((2 * K - 5) * (L0 - 1) + 1) -
        3 * min ((2 * K - 5) * (L0 - 1) + 1) ((2 * K - 5) * (3 - 1) + (K - 1))
      let rz := A * min ((2 * K - 5) * (L0 - 1) + 1) ((2 * K - 5) * (3 - 1) + (K - 1)) +
        3 * ((2 * K - 5) * A + 1)
      r0Bound n K T A L0 + r0Bound n K T (5 * A) (5 * L0)
        + cdiv ((n - K + 1) * ((rz + (n - T + 1) * 3 * ry) * (T - K + 1) + 2 * n * rz * ry))
            ((T - K + 1) * (T - K + 1)) = P) :
    gu1L0 K T m 3 = L0 ∧
    gu1LocalRank K T m 3 = C ∧
    gu1Dim K T m 3 = N ∧
    gu1ParamAStar n K T m 3 = A ∧
    verRL n K T m 3 = L ∧
    verRPStar n K T m 3 = P := by
  have hA : gu1ParamAStar n K T m 3 = A := by
    unfold gu1ParamAStar
    dsimp only
    rw [hdim, hrank, hL0, hSN, hSC]
    exact hA_val
  have hry : verRRy K T m 3 =
      L0 * min ((2 * K - 5) * (L0 - 1) + 1) ((2 * K - 5) * (3 - 1) + (K - 1)) +
        3 * ((2 * K - 5) * (L0 - 1) + 1) -
        3 * min ((2 * K - 5) * (L0 - 1) + 1) ((2 * K - 5) * (3 - 1) + (K - 1)) := by
    unfold verRRy ckBP1 ckTP1 ckDS1
    dsimp only
    rw [hL0]
  have hrz : verRRzStar n K T m 3 =
      A * min ((2 * K - 5) * (L0 - 1) + 1) ((2 * K - 5) * (3 - 1) + (K - 1)) +
        3 * ((2 * K - 5) * A + 1) := by
    unfold verRRzStar ckBP1 ckTP1 ckDS1
    dsimp only
    rw [hA, hL0]
  have hL : verRL n K T m 3 = L := by
    unfold verRL
    rw [hL0, hry]
    exact hL_val
  have hP : verRPStar n K T m 3 = P := by
    unfold verRPStar
    dsimp only
    rw [hA, hL0, hrz, hry]
    exact hP_val
  exact ⟨hL0, hrank, hdim, hA, hL, hP⟩

/-! ## Section 4: Exact Numerical Certifications for All 14 Production Rows -/

-- Row 1: `n = 2^18`, `rho = 1/2`, `delta = 0.2940 (e = 77070)`, `m = 14`, `B_1 = 3`
lemma cert_n18_r2_d2940 :
    gu1L0 131072 185074 14 3 = 19 ∧
    gu1LocalRank 131072 185074 14 3 = 350 ∧
    gu1Dim 131072 185074 14 3 = 92647094 ∧
    gu1ParamAStar 262144 131072 185074 14 3 = 182 ∧
    verRL 262144 131072 185074 14 3 = 119614112 ∧
    verRPStar 262144 131072 185074 14 3 = 152374954626661915 :=
  mkVerRRowCert (N := 92647094) (C := 350) (SN := 664629291) (SC := 1910) (L0 := 19)
    (A := 182) (L := 119614112) (P := 152374954626661915)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m14)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m14)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 2: `n = 2^18`, `rho = 1/2`, `delta = 0.2950 (e = 77332)`, `m = 14`, `B_1 = 3`
lemma cert_n18_r2_d2950 :
    gu1L0 131072 184812 14 3 = 19 ∧
    gu1LocalRank 131072 184812 14 3 = 350 ∧
    gu1Dim 131072 184812 14 3 = 92375662 ∧
    gu1ParamAStar 262144 131072 184812 14 3 = 257 ∧
    verRL 262144 131072 184812 14 3 = 120197258 ∧
    verRPStar 262144 131072 184812 14 3 = 217264146332658344 :=
  mkVerRRowCert (N := 92375662) (C := 350) (SN := 661856283) (SC := 1910) (L0 := 19)
    (A := 257) (L := 120197258) (P := 217264146332658344)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m14)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m14)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 3: `n = 2^18`, `rho = 1/2`, `e = 77459 (delta = 0.29548)`, `m = 14`, `B_1 = 3`
lemma cert_n18_r2_e77459 :
    gu1L0 131072 184685 14 3 = 19 ∧
    gu1LocalRank 131072 184685 14 3 = 350 ∧
    gu1Dim 131072 184685 14 3 = 92244090 ∧
    gu1ParamAStar 262144 131072 184685 14 3 = 323 ∧
    verRL 262144 131072 184685 14 3 = 120481979 ∧
    verRPStar 262144 131072 184685 14 3 = 274351169591829452 :=
  mkVerRRowCert (N := 92244090) (C := 350) (SN := 660512115) (SC := 1910) (L0 := 19)
    (A := 323) (L := 120481979) (P := 274351169591829452)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m14)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m14)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 4: `n = 2^18`, `rho = 1/4`, `delta = 0.5050`, `m = 10`, `B_1 = 3`
lemma cert_n18_r4_d5050 :
    gu1L0 65536 129762 10 3 = 19 ∧
    gu1LocalRank 65536 129762 10 3 = 174 ∧
    gu1Dim 65536 129762 10 3 = 46479526 ∧
    gu1ParamAStar 262144 65536 129762 10 3 = 165 ∧
    verRL 262144 65536 129762 10 3 = 50285809 ∧
    verRPStar 262144 65536 129762 10 3 = 36633612484261470 :=
  mkVerRRowCert (N := 46479526) (C := 174) (SN := 333909259) (SC := 726) (L0 := 19)
    (A := 165) (L := 50285809) (P := 36633612484261470)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m10)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m10)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 5: `n = 2^18`, `rho = 1/8`, `delta = 0.6520`, `m = 8`, `B_1 = 3`
lemma cert_n18_r8_d6520 :
    gu1L0 32768 91227 8 3 = 22 ∧
    gu1LocalRank 32768 91227 8 3 = 110 ∧
    gu1Dim 32768 91227 8 3 = 29735164 ∧
    gu1ParamAStar 262144 32768 91227 8 3 = 151 ∧
    verRL 262144 32768 91227 8 3 = 32470864 ∧
    verRPStar 262144 32768 91227 8 3 = 13882221779074418 :=
  mkVerRRowCert (N := 29735164) (C := 110) (SN := 238449577) (SC := 390) (L0 := 22)
    (A := 151) (L := 32470864) (P := 13882221779074418)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m8)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m8)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 6: `n = 2^18`, `rho = 1/16`, `delta = 0.7550`, `m = 7`, `B_1 = 3`
lemma cert_n18_r16_d7550 :
    gu1L0 16384 64226 7 3 = 27 ∧
    gu1LocalRank 16384 64226 7 3 = 84 ∧
    gu1Dim 16384 64226 7 3 = 22950282 ∧
    gu1ParamAStar 262144 16384 64226 7 3 = 164 ∧
    verRL 262144 16384 64226 7 3 = 24773699 ∧
    verRPStar 262144 16384 64226 7 3 = 7535365597659749 :=
  mkVerRRowCert (N := 22950282) (C := 84) (SN := 223933451) (SC := 272) (L0 := 27)
    (A := 164) (L := 24773699) (P := 7535365597659749)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m7)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m7)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 7: `n = 2^20`, `rho = 1/2`, `delta = 0.2950`, `m = 14`, `B_1 = 3`
lemma cert_n20_r2_d2950 :
    gu1L0 524288 739247 14 3 = 19 ∧
    gu1LocalRank 524288 739247 14 3 = 350 ∧
    gu1Dim 524288 739247 14 3 = 369499026 ∧
    gu1ParamAStar 1048576 524288 739247 14 3 = 258 ∧
    verRL 1048576 524288 739247 14 3 = 480804118 ∧
    verRPStar 1048576 524288 739247 14 3 = 3489951881703852933 :=
  mkVerRRowCert (N := 369499026) (C := 350) (SN := 2647381539) (SC := 1910) (L0 := 19)
    (A := 258) (L := 480804118) (P := 3489951881703852933)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m14)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m14)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 8: `n = 2^20`, `rho = 1/4`, `delta = 0.5050`, `m = 10`, `B_1 = 3`
lemma cert_n20_r4_d5050 :
    gu1L0 262144 519046 10 3 = 19 ∧
    gu1LocalRank 262144 519046 10 3 = 174 ∧
    gu1Dim 262144 519046 10 3 = 185914038 ∧
    gu1ParamAStar 1048576 262144 519046 10 3 = 165 ∧
    verRL 1048576 262144 519046 10 3 = 201152230 ∧
    verRPStar 1048576 262144 519046 10 3 = 586188975675042859 :=
  mkVerRRowCert (N := 185914038) (C := 174) (SN := 1335588907) (SC := 726) (L0 := 19)
    (A := 165) (L := 201152230) (P := 586188975675042859)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m10)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m10)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 9: `n = 2^20`, `rho = 1/8`, `delta = 0.6520`, `m = 8`, `B_1 = 3`
lemma cert_n20_r8_d6520 :
    gu1L0 131072 364905 8 3 = 22 ∧
    gu1LocalRank 131072 364905 8 3 = 110 ∧
    gu1Dim 131072 364905 8 3 = 118935196 ∧
    gu1ParamAStar 1048576 131072 364905 8 3 = 151 ∧
    verRL 1048576 131072 364905 8 3 = 129893400 ∧
    verRPStar 1048576 131072 364905 8 3 = 222149589041279145 :=
  mkVerRRowCert (N := 118935196) (C := 110) (SN := 953724073) (SC := 390) (L0 := 22)
    (A := 151) (L := 129893400) (P := 222149589041279145)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m8)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m8)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 10: `n = 2^20`, `rho = 1/16`, `delta = 0.7550`, `m = 7`, `B_1 = 3`
lemma cert_n20_r16_d7550 :
    gu1L0 65536 256902 7 3 = 27 ∧
    gu1LocalRank 65536 256902 7 3 = 84 ∧
    gu1Dim 65536 256902 7 3 = 91794658 ∧
    gu1ParamAStar 1048576 65536 256902 7 3 = 164 ∧
    verRL 1048576 65536 256902 7 3 = 99107600 ∧
    verRPStar 1048576 65536 256902 7 3 = 120597315856462105 :=
  mkVerRRowCert (N := 91794658) (C := 84) (SN := 895622779) (SC := 272) (L0 := 27)
    (A := 164) (L := 99107600) (P := 120597315856462105)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m7)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m7)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 11: `n = 2^24`, `rho = 1/2`, `delta = 0.2950`, `m = 14`, `B_1 = 3`
lemma cert_n24_r2_d2950 :
    gu1L0 8388608 11827938 14 3 = 19 ∧
    gu1LocalRank 8388608 11827938 14 3 = 350 ∧
    gu1Dim 8388608 11827938 14 3 = 5911956982 ∧
    gu1ParamAStar 16777216 8388608 11827938 14 3 = 258 ∧
    verRL 16777216 8388608 11827938 14 3 = 7692961443 ∧
    verRPStar 16777216 8388608 11827938 14 3 = 893448377132114745949 :=
  mkVerRRowCert (N := 5911956982) (C := 350) (SN := 42357791403) (SC := 1910) (L0 := 19)
    (A := 258) (L := 7692961443) (P := 893448377132114745949)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m14)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m14)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 12: `n = 2^24`, `rho = 1/4`, `delta = 0.5050`, `m = 10`, `B_1 = 3`
lemma cert_n24_r4_d5050 :
    gu1L0 4194304 8304722 10 3 = 19 ∧
    gu1LocalRank 4194304 8304722 10 3 = 174 ∧
    gu1Dim 4194304 8304722 10 3 = 2974601318 ∧
    gu1ParamAStar 16777216 4194304 8304722 10 3 = 165 ∧
    verRL 16777216 4194304 8304722 10 3 = 3218483795 ∧
    verRPStar 16777216 4194304 8304722 10 3 = 150068764109085309216 :=
  mkVerRRowCert (N := 2974601318) (C := 174) (SN := 21369151627) (SC := 726) (L0 := 19)
    (A := 165) (L := 3218483795) (P := 150068764109085309216)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m10)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m10)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 13: `n = 2^24`, `rho = 1/8`, `delta = 0.6520`, `m = 8`, `B_1 = 3`
lemma cert_n24_r8_d6520 :
    gu1L0 2097152 5838472 8 3 = 22 ∧
    gu1LocalRank 2097152 5838472 8 3 = 110 ∧
    gu1Dim 2097152 5838472 8 3 = 1902940652 ∧
    gu1ParamAStar 16777216 2097152 5838472 8 3 = 151 ∧
    verRL 16777216 2097152 5838472 8 3 = 2078340240 ∧
    verRPStar 16777216 2097152 5838472 8 3 = 56872805523233196888 :=
  mkVerRRowCert (N := 1902940652) (C := 110) (SN := 15259270441) (SC := 390) (L0 := 22)
    (A := 151) (L := 2078340240) (P := 56872805523233196888)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m8)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m8)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)
-- Row 14: `n = 2^24`, `rho = 1/16`, `delta = 0.7550`, `m = 7`, `B_1 = 3`
lemma cert_n24_r16_d7550 :
    gu1L0 1048576 4110418 7 3 = 27 ∧
    gu1LocalRank 1048576 4110418 7 3 = 84 ∧
    gu1Dim 1048576 4110418 7 3 = 1468679210 ∧
    gu1ParamAStar 16777216 1048576 4110418 7 3 = 164 ∧
    verRL 16777216 1048576 4110418 7 3 = 1585787685 ∧
    verRPStar 16777216 1048576 4110418 7 3 = 30875511079520810786 :=
  mkVerRRowCert (N := 1468679210) (C := 84) (SN := 14329367115) (SC := 272) (L0 := 27)
    (A := 164) (L := 1585787685) (P := 30875511079520810786)
    (by rw [gu1Dim_B3]; unfold gu1DimTerm; norm_num)
    (by rw [gu1LocalRank_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localRank_B3_m7)
    (by rw [gu1SN_B3]; unfold gu1SNTerm; norm_num)
    (by rw [gu1SC_B3_eq _ _ _ (by norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num) (by unfold gu1I0Max; norm_num)
          (by unfold gu1I0Max; norm_num)]; exact localSC_B3_m7)
    (by rw [gu1L0_B3]; unfold gu1L0Term gu1I0Max; norm_num)
    (by norm_num)
    (by unfold cdiv; norm_num)
    (by unfold r0Bound ckDS0 cdiv; norm_num)

/-! ## Section 5: 186-bit KoalaBear^6 Certified Full `m`-Row MCA Theorems (All 14 Rows) -/

section Koala6Benchmarks

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **186-bit KoalaBear^6 (`n = 2^18`, `rho = 1/2`, `delta = 0.2940 (e = 77070)`):** 128-bit full
`m`-row linear
and affine correlated agreement (`L = 119614112`, `P_* = 152374954626661915`). -/
theorem benchmark_koala6_n18_rate2_delta2940
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        185074 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 119614112) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 185074 u →
      (badLinearShifts D 131072 185074 u).card * q ≤ 152374954626661915 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 185074 u).card ≤ 152374954626661915 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 185074 u).card * 2 ^ 128 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 185074 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 185074 u₀ u).card * q ≤ 152374954626661915 * q ^ k ∧
      (badAffineCombShifts D 131072 185074 u₀ u).card * 2 ^ 128 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_d2940
  exact certify_verR_row D 262144 131072 185074 14 3 119614112 152374954626661915
    qKoala6 128 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^18`, `rho = 1/2`, `delta = 0.2950 (e = 77332)`):** 128-bit full
`m`-row linear
and affine correlated agreement (`L = 120197258`, `P_* = 217264146332658344`). -/
theorem benchmark_koala6_n18_rate2_delta2950
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        184812 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 120197258) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 184812 u →
      (badLinearShifts D 131072 184812 u).card * q ≤ 217264146332658344 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 184812 u).card ≤ 217264146332658344 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 184812 u).card * 2 ^ 128 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 184812 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 184812 u₀ u).card * q ≤ 217264146332658344 * q ^ k ∧
      (badAffineCombShifts D 131072 184812 u₀ u).card * 2 ^ 128 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_d2950
  exact certify_verR_row D 262144 131072 184812 14 3 120197258 217264146332658344
    qKoala6 128 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^18`, `rho = 1/2`, `e = 77459 (delta = 0.29548)`):** 128-bit full
`m`-row linear
and affine correlated agreement (`L = 120481979`, `P_* = 274351169591829452`). -/
theorem benchmark_koala6_n18_rate2_e77459
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        184685 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 120481979) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 184685 u →
      (badLinearShifts D 131072 184685 u).card * q ≤ 274351169591829452 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 184685 u).card ≤ 274351169591829452 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 184685 u).card * 2 ^ 128 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 184685 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 184685 u₀ u).card * q ≤ 274351169591829452 * q ^ k ∧
      (badAffineCombShifts D 131072 184685 u₀ u).card * 2 ^ 128 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_e77459
  exact certify_verR_row D 262144 131072 184685 14 3 120481979 274351169591829452
    qKoala6 128 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^18`, `rho = 1/4`, `delta = 0.5050`):** 130-bit full `m`-row linear
and affine correlated agreement (`L = 50285809`, `P_* = 36633612484261470`). -/
theorem benchmark_koala6_n18_rate4_delta5050
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 65536)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 65536) ∧
        129762 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 50285809) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 65536 129762 u →
      (badLinearShifts D 65536 129762 u).card * q ≤ 36633612484261470 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 65536 129762 u).card ≤ 36633612484261470 * q ^ (m - 1)) ∧
      (badLinearShifts D 65536 129762 u).card * 2 ^ 130 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 65536 129762 (Fin.cons u₀ u) →
      (badAffineCombShifts D 65536 129762 u₀ u).card * q ≤ 36633612484261470 * q ^ k ∧
      (badAffineCombShifts D 65536 129762 u₀ u).card * 2 ^ 130 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r4_d5050
  exact certify_verR_row D 262144 65536 129762 10 3 50285809 36633612484261470
    qKoala6 130 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^18`, `rho = 1/8`, `delta = 0.6520`):** 132-bit full `m`-row linear
and affine correlated agreement (`L = 32470864`, `P_* = 13882221779074418`). -/
theorem benchmark_koala6_n18_rate8_delta6520
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 32768)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 32768) ∧
        91227 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 32470864) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 32768 91227 u →
      (badLinearShifts D 32768 91227 u).card * q ≤ 13882221779074418 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 32768 91227 u).card ≤ 13882221779074418 * q ^ (m - 1)) ∧
      (badLinearShifts D 32768 91227 u).card * 2 ^ 132 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 32768 91227 (Fin.cons u₀ u) →
      (badAffineCombShifts D 32768 91227 u₀ u).card * q ≤ 13882221779074418 * q ^ k ∧
      (badAffineCombShifts D 32768 91227 u₀ u).card * 2 ^ 132 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r8_d6520
  exact certify_verR_row D 262144 32768 91227 8 3 32470864 13882221779074418
    qKoala6 132 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^18`, `rho = 1/16`, `delta = 0.7550`):** 133-bit full `m`-row
linear
and affine correlated agreement (`L = 24773699`, `P_* = 7535365597659749`). -/
theorem benchmark_koala6_n18_rate16_delta7550
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 16384)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 16384) ∧
        64226 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 24773699) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 16384 64226 u →
      (badLinearShifts D 16384 64226 u).card * q ≤ 7535365597659749 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 16384 64226 u).card ≤ 7535365597659749 * q ^ (m - 1)) ∧
      (badLinearShifts D 16384 64226 u).card * 2 ^ 133 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 16384 64226 (Fin.cons u₀ u) →
      (badAffineCombShifts D 16384 64226 u₀ u).card * q ≤ 7535365597659749 * q ^ k ∧
      (badAffineCombShifts D 16384 64226 u₀ u).card * 2 ^ 133 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r16_d7550
  exact certify_verR_row D 262144 16384 64226 7 3 24773699 7535365597659749
    qKoala6 133 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^20`, `rho = 1/2`, `delta = 0.2950`):** 124-bit full `m`-row linear
and affine correlated agreement (`L = 480804118`, `P_* = 3489951881703852933`). -/
theorem benchmark_koala6_n20_rate2_delta2950
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 524288)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 524288) ∧
        739247 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 480804118) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 524288 739247 u →
      (badLinearShifts D 524288 739247 u).card * q ≤ 3489951881703852933 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 524288 739247 u).card ≤ 3489951881703852933 * q ^ (m - 1)) ∧
      (badLinearShifts D 524288 739247 u).card * 2 ^ 124 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 524288 739247 (Fin.cons u₀ u) →
      (badAffineCombShifts D 524288 739247 u₀ u).card * q ≤ 3489951881703852933 * q ^ k ∧
      (badAffineCombShifts D 524288 739247 u₀ u).card * 2 ^ 124 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r2_d2950
  exact certify_verR_row D 1048576 524288 739247 14 3 480804118 3489951881703852933
    qKoala6 124 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^20`, `rho = 1/4`, `delta = 0.5050`):** 126-bit full `m`-row linear
and affine correlated agreement (`L = 201152230`, `P_* = 586188975675042859`). -/
theorem benchmark_koala6_n20_rate4_delta5050
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 262144)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 262144) ∧
        519046 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 201152230) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 262144 519046 u →
      (badLinearShifts D 262144 519046 u).card * q ≤ 586188975675042859 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 262144 519046 u).card ≤ 586188975675042859 * q ^ (m - 1)) ∧
      (badLinearShifts D 262144 519046 u).card * 2 ^ 126 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 262144 519046 (Fin.cons u₀ u) →
      (badAffineCombShifts D 262144 519046 u₀ u).card * q ≤ 586188975675042859 * q ^ k ∧
      (badAffineCombShifts D 262144 519046 u₀ u).card * 2 ^ 126 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r4_d5050
  exact certify_verR_row D 1048576 262144 519046 10 3 201152230 586188975675042859
    qKoala6 126 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^20`, `rho = 1/8`, `delta = 0.6520`):** 128-bit full `m`-row linear
and affine correlated agreement (`L = 129893400`, `P_* = 222149589041279145`). -/
theorem benchmark_koala6_n20_rate8_delta6520
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 131072)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        364905 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 129893400) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 364905 u →
      (badLinearShifts D 131072 364905 u).card * q ≤ 222149589041279145 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 364905 u).card ≤ 222149589041279145 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 364905 u).card * 2 ^ 128 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 364905 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 364905 u₀ u).card * q ≤ 222149589041279145 * q ^ k ∧
      (badAffineCombShifts D 131072 364905 u₀ u).card * 2 ^ 128 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r8_d6520
  exact certify_verR_row D 1048576 131072 364905 8 3 129893400 222149589041279145
    qKoala6 128 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^20`, `rho = 1/16`, `delta = 0.7550`):** 129-bit full `m`-row
linear
and affine correlated agreement (`L = 99107600`, `P_* = 120597315856462105`). -/
theorem benchmark_koala6_n20_rate16_delta7550
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 65536)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 65536) ∧
        256902 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 99107600) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 65536 256902 u →
      (badLinearShifts D 65536 256902 u).card * q ≤ 120597315856462105 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 65536 256902 u).card ≤ 120597315856462105 * q ^ (m - 1)) ∧
      (badLinearShifts D 65536 256902 u).card * 2 ^ 129 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 65536 256902 (Fin.cons u₀ u) →
      (badAffineCombShifts D 65536 256902 u₀ u).card * q ≤ 120597315856462105 * q ^ k ∧
      (badAffineCombShifts D 65536 256902 u₀ u).card * 2 ^ 129 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r16_d7550
  exact certify_verR_row D 1048576 65536 256902 7 3 99107600 120597315856462105
    qKoala6 129 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^24`, `rho = 1/2`, `delta = 0.2950`):** 116-bit full `m`-row linear
and affine correlated agreement (`L = 7692961443`, `P_* = 893448377132114745949`). -/
theorem benchmark_koala6_n24_rate2_delta2950
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 8388608)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 8388608) ∧
        11827938 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 7692961443) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 8388608 11827938 u →
      (badLinearShifts D 8388608 11827938 u).card * q ≤ 893448377132114745949 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 8388608 11827938 u).card ≤ 893448377132114745949 * q ^ (m - 1)) ∧
      (badLinearShifts D 8388608 11827938 u).card * 2 ^ 116 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 8388608 11827938 (Fin.cons u₀ u) →
      (badAffineCombShifts D 8388608 11827938 u₀ u).card * q ≤ 893448377132114745949 * q ^ k ∧
      (badAffineCombShifts D 8388608 11827938 u₀ u).card * 2 ^ 116 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r2_d2950
  exact certify_verR_row D 16777216 8388608 11827938 14 3 7692961443 893448377132114745949
    qKoala6 116 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^24`, `rho = 1/4`, `delta = 0.5050`):** 118-bit full `m`-row linear
and affine correlated agreement (`L = 3218483795`, `P_* = 150068764109085309216`). -/
theorem benchmark_koala6_n24_rate4_delta5050
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 4194304)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 4194304) ∧
        8304722 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 3218483795) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 4194304 8304722 u →
      (badLinearShifts D 4194304 8304722 u).card * q ≤ 150068764109085309216 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 4194304 8304722 u).card ≤ 150068764109085309216 * q ^ (m - 1)) ∧
      (badLinearShifts D 4194304 8304722 u).card * 2 ^ 118 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 4194304 8304722 (Fin.cons u₀ u) →
      (badAffineCombShifts D 4194304 8304722 u₀ u).card * q ≤ 150068764109085309216 * q ^ k ∧
      (badAffineCombShifts D 4194304 8304722 u₀ u).card * 2 ^ 118 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r4_d5050
  exact certify_verR_row D 16777216 4194304 8304722 10 3 3218483795 150068764109085309216
    qKoala6 118 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^24`, `rho = 1/8`, `delta = 0.6520`):** 120-bit full `m`-row linear
and affine correlated agreement (`L = 2078340240`, `P_* = 56872805523233196888`). -/
theorem benchmark_koala6_n24_rate8_delta6520
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 2097152)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 2097152) ∧
        5838472 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 2078340240) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 2097152 5838472 u →
      (badLinearShifts D 2097152 5838472 u).card * q ≤ 56872805523233196888 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 2097152 5838472 u).card ≤ 56872805523233196888 * q ^ (m - 1)) ∧
      (badLinearShifts D 2097152 5838472 u).card * 2 ^ 120 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 2097152 5838472 (Fin.cons u₀ u) →
      (badAffineCombShifts D 2097152 5838472 u₀ u).card * q ≤ 56872805523233196888 * q ^ k ∧
      (badAffineCombShifts D 2097152 5838472 u₀ u).card * 2 ^ 120 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r8_d6520
  exact certify_verR_row D 16777216 2097152 5838472 8 3 2078340240 56872805523233196888
    qKoala6 120 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

/-- **186-bit KoalaBear^6 (`n = 2^24`, `rho = 1/16`, `delta = 0.7550`):** 121-bit full `m`-row
linear
and affine correlated agreement (`L = 1585787685`, `P_* = 30875511079520810786`). -/
theorem benchmark_koala6_n24_rate16_delta7550
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 1048576)
    (hq : qKoala6 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 1048576) ∧
        4110418 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 1585787685) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 1048576 4110418 u →
      (badLinearShifts D 1048576 4110418 u).card * q ≤ 30875511079520810786 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 1048576 4110418 u).card ≤ 30875511079520810786 * q ^ (m - 1)) ∧
      (badLinearShifts D 1048576 4110418 u).card * 2 ^ 121 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 1048576 4110418 (Fin.cons u₀ u) →
      (badAffineCombShifts D 1048576 4110418 u₀ u).card * q ≤ 30875511079520810786 * q ^ k ∧
      (badAffineCombShifts D 1048576 4110418 u₀ u).card * 2 ^ 121 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r16_d7550
  exact certify_verR_row D 16777216 1048576 4110418 7 3 1585787685 30875511079520810786
    qKoala6 121 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qKoala6 pKoalaBear; norm_num) (by unfold qKoala6 pKoalaBear; norm_num)

end Koala6Benchmarks

end Papers.grand_capacity_rs
