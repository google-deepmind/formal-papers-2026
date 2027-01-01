module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.ProductionBenchmarksCore

import Mathlib.Tactic

/-!
# Table 2 Benchmarks for Goldilocks^3, 256-bit Primes, and 384-bit Primes (42 Rows)

Completes the 56-cell kernel-checked certification of Table 2 with all 14 rows each for
`Goldilocks^3`, `secp256k1` (256-bit primes), and `P-384` (384-bit primes).
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 6: 192-bit Goldilocks^3 Certified Full `m`-Row MCA Theorems (All 14 Rows) -/

section Goldilocks3Benchmarks

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **192-bit Goldilocks^3 (`n = 2^18`, `rho = 1/2`, `delta = 0.2940 (e = 77070)`):** 134-bit full
`m`-row linear
and affine correlated agreement (`L = 119614112`, `P_* = 152374954626661915`). -/
theorem benchmark_goldilocks3_n18_rate2_delta2940
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        185074 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 119614112) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 185074 u →
      (badLinearShifts D 131072 185074 u).card * q ≤ 152374954626661915 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 185074 u).card ≤ 152374954626661915 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 185074 u).card * 2 ^ 134 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 185074 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 185074 u₀ u).card * q ≤ 152374954626661915 * q ^ k ∧
      (badAffineCombShifts D 131072 185074 u₀ u).card * 2 ^ 134 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_d2940
  exact certify_verR_row D 262144 131072 185074 14 3 119614112 152374954626661915
    qGoldilocks3 134 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^18`, `rho = 1/2`, `delta = 0.2950 (e = 77332)`):** 134-bit full
`m`-row linear
and affine correlated agreement (`L = 120197258`, `P_* = 217264146332658344`). -/
theorem benchmark_goldilocks3_n18_rate2_delta2950
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        184812 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 120197258) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 184812 u →
      (badLinearShifts D 131072 184812 u).card * q ≤ 217264146332658344 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 184812 u).card ≤ 217264146332658344 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 184812 u).card * 2 ^ 134 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 184812 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 184812 u₀ u).card * q ≤ 217264146332658344 * q ^ k ∧
      (badAffineCombShifts D 131072 184812 u₀ u).card * 2 ^ 134 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_d2950
  exact certify_verR_row D 262144 131072 184812 14 3 120197258 217264146332658344
    qGoldilocks3 134 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^18`, `rho = 1/2`, `e = 77459 (delta = 0.29548)`):** 134-bit full
`m`-row linear
and affine correlated agreement (`L = 120481979`, `P_* = 274351169591829452`). -/
theorem benchmark_goldilocks3_n18_rate2_e77459
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        184685 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 120481979) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 184685 u →
      (badLinearShifts D 131072 184685 u).card * q ≤ 274351169591829452 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 184685 u).card ≤ 274351169591829452 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 184685 u).card * 2 ^ 134 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 184685 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 184685 u₀ u).card * q ≤ 274351169591829452 * q ^ k ∧
      (badAffineCombShifts D 131072 184685 u₀ u).card * 2 ^ 134 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_e77459
  exact certify_verR_row D 262144 131072 184685 14 3 120481979 274351169591829452
    qGoldilocks3 134 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^18`, `rho = 1/4`, `delta = 0.5050`):** 136-bit full `m`-row
linear
and affine correlated agreement (`L = 50285809`, `P_* = 36633612484261470`). -/
theorem benchmark_goldilocks3_n18_rate4_delta5050
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 65536)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 65536) ∧
        129762 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 50285809) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 65536 129762 u →
      (badLinearShifts D 65536 129762 u).card * q ≤ 36633612484261470 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 65536 129762 u).card ≤ 36633612484261470 * q ^ (m - 1)) ∧
      (badLinearShifts D 65536 129762 u).card * 2 ^ 136 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 65536 129762 (Fin.cons u₀ u) →
      (badAffineCombShifts D 65536 129762 u₀ u).card * q ≤ 36633612484261470 * q ^ k ∧
      (badAffineCombShifts D 65536 129762 u₀ u).card * 2 ^ 136 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r4_d5050
  exact certify_verR_row D 262144 65536 129762 10 3 50285809 36633612484261470
    qGoldilocks3 136 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^18`, `rho = 1/8`, `delta = 0.6520`):** 138-bit full `m`-row
linear
and affine correlated agreement (`L = 32470864`, `P_* = 13882221779074418`). -/
theorem benchmark_goldilocks3_n18_rate8_delta6520
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 32768)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 32768) ∧
        91227 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 32470864) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 32768 91227 u →
      (badLinearShifts D 32768 91227 u).card * q ≤ 13882221779074418 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 32768 91227 u).card ≤ 13882221779074418 * q ^ (m - 1)) ∧
      (badLinearShifts D 32768 91227 u).card * 2 ^ 138 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 32768 91227 (Fin.cons u₀ u) →
      (badAffineCombShifts D 32768 91227 u₀ u).card * q ≤ 13882221779074418 * q ^ k ∧
      (badAffineCombShifts D 32768 91227 u₀ u).card * 2 ^ 138 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r8_d6520
  exact certify_verR_row D 262144 32768 91227 8 3 32470864 13882221779074418
    qGoldilocks3 138 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^18`, `rho = 1/16`, `delta = 0.7550`):** 139-bit full `m`-row
linear
and affine correlated agreement (`L = 24773699`, `P_* = 7535365597659749`). -/
theorem benchmark_goldilocks3_n18_rate16_delta7550
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 16384)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 16384) ∧
        64226 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 24773699) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 16384 64226 u →
      (badLinearShifts D 16384 64226 u).card * q ≤ 7535365597659749 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 16384 64226 u).card ≤ 7535365597659749 * q ^ (m - 1)) ∧
      (badLinearShifts D 16384 64226 u).card * 2 ^ 139 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 16384 64226 (Fin.cons u₀ u) →
      (badAffineCombShifts D 16384 64226 u₀ u).card * q ≤ 7535365597659749 * q ^ k ∧
      (badAffineCombShifts D 16384 64226 u₀ u).card * 2 ^ 139 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r16_d7550
  exact certify_verR_row D 262144 16384 64226 7 3 24773699 7535365597659749
    qGoldilocks3 139 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^20`, `rho = 1/2`, `delta = 0.2950`):** 130-bit full `m`-row
linear
and affine correlated agreement (`L = 480804118`, `P_* = 3489951881703852933`). -/
theorem benchmark_goldilocks3_n20_rate2_delta2950
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 524288)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 524288) ∧
        739247 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 480804118) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 524288 739247 u →
      (badLinearShifts D 524288 739247 u).card * q ≤ 3489951881703852933 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 524288 739247 u).card ≤ 3489951881703852933 * q ^ (m - 1)) ∧
      (badLinearShifts D 524288 739247 u).card * 2 ^ 130 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 524288 739247 (Fin.cons u₀ u) →
      (badAffineCombShifts D 524288 739247 u₀ u).card * q ≤ 3489951881703852933 * q ^ k ∧
      (badAffineCombShifts D 524288 739247 u₀ u).card * 2 ^ 130 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r2_d2950
  exact certify_verR_row D 1048576 524288 739247 14 3 480804118 3489951881703852933
    qGoldilocks3 130 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^20`, `rho = 1/4`, `delta = 0.5050`):** 132-bit full `m`-row
linear
and affine correlated agreement (`L = 201152230`, `P_* = 586188975675042859`). -/
theorem benchmark_goldilocks3_n20_rate4_delta5050
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 262144)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 262144) ∧
        519046 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 201152230) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 262144 519046 u →
      (badLinearShifts D 262144 519046 u).card * q ≤ 586188975675042859 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 262144 519046 u).card ≤ 586188975675042859 * q ^ (m - 1)) ∧
      (badLinearShifts D 262144 519046 u).card * 2 ^ 132 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 262144 519046 (Fin.cons u₀ u) →
      (badAffineCombShifts D 262144 519046 u₀ u).card * q ≤ 586188975675042859 * q ^ k ∧
      (badAffineCombShifts D 262144 519046 u₀ u).card * 2 ^ 132 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r4_d5050
  exact certify_verR_row D 1048576 262144 519046 10 3 201152230 586188975675042859
    qGoldilocks3 132 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^20`, `rho = 1/8`, `delta = 0.6520`):** 134-bit full `m`-row
linear
and affine correlated agreement (`L = 129893400`, `P_* = 222149589041279145`). -/
theorem benchmark_goldilocks3_n20_rate8_delta6520
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 131072)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        364905 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 129893400) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 364905 u →
      (badLinearShifts D 131072 364905 u).card * q ≤ 222149589041279145 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 364905 u).card ≤ 222149589041279145 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 364905 u).card * 2 ^ 134 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 364905 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 364905 u₀ u).card * q ≤ 222149589041279145 * q ^ k ∧
      (badAffineCombShifts D 131072 364905 u₀ u).card * 2 ^ 134 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r8_d6520
  exact certify_verR_row D 1048576 131072 364905 8 3 129893400 222149589041279145
    qGoldilocks3 134 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^20`, `rho = 1/16`, `delta = 0.7550`):** 135-bit full `m`-row
linear
and affine correlated agreement (`L = 99107600`, `P_* = 120597315856462105`). -/
theorem benchmark_goldilocks3_n20_rate16_delta7550
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 65536)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 65536) ∧
        256902 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 99107600) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 65536 256902 u →
      (badLinearShifts D 65536 256902 u).card * q ≤ 120597315856462105 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 65536 256902 u).card ≤ 120597315856462105 * q ^ (m - 1)) ∧
      (badLinearShifts D 65536 256902 u).card * 2 ^ 135 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 65536 256902 (Fin.cons u₀ u) →
      (badAffineCombShifts D 65536 256902 u₀ u).card * q ≤ 120597315856462105 * q ^ k ∧
      (badAffineCombShifts D 65536 256902 u₀ u).card * 2 ^ 135 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r16_d7550
  exact certify_verR_row D 1048576 65536 256902 7 3 99107600 120597315856462105
    qGoldilocks3 135 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^24`, `rho = 1/2`, `delta = 0.2950`):** 122-bit full `m`-row
linear
and affine correlated agreement (`L = 7692961443`, `P_* = 893448377132114745949`). -/
theorem benchmark_goldilocks3_n24_rate2_delta2950
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 8388608)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 8388608) ∧
        11827938 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 7692961443) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 8388608 11827938 u →
      (badLinearShifts D 8388608 11827938 u).card * q ≤ 893448377132114745949 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 8388608 11827938 u).card ≤ 893448377132114745949 * q ^ (m - 1)) ∧
      (badLinearShifts D 8388608 11827938 u).card * 2 ^ 122 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 8388608 11827938 (Fin.cons u₀ u) →
      (badAffineCombShifts D 8388608 11827938 u₀ u).card * q ≤ 893448377132114745949 * q ^ k ∧
      (badAffineCombShifts D 8388608 11827938 u₀ u).card * 2 ^ 122 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r2_d2950
  exact certify_verR_row D 16777216 8388608 11827938 14 3 7692961443 893448377132114745949
    qGoldilocks3 122 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^24`, `rho = 1/4`, `delta = 0.5050`):** 124-bit full `m`-row
linear
and affine correlated agreement (`L = 3218483795`, `P_* = 150068764109085309216`). -/
theorem benchmark_goldilocks3_n24_rate4_delta5050
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 4194304)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 4194304) ∧
        8304722 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 3218483795) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 4194304 8304722 u →
      (badLinearShifts D 4194304 8304722 u).card * q ≤ 150068764109085309216 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 4194304 8304722 u).card ≤ 150068764109085309216 * q ^ (m - 1)) ∧
      (badLinearShifts D 4194304 8304722 u).card * 2 ^ 124 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 4194304 8304722 (Fin.cons u₀ u) →
      (badAffineCombShifts D 4194304 8304722 u₀ u).card * q ≤ 150068764109085309216 * q ^ k ∧
      (badAffineCombShifts D 4194304 8304722 u₀ u).card * 2 ^ 124 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r4_d5050
  exact certify_verR_row D 16777216 4194304 8304722 10 3 3218483795 150068764109085309216
    qGoldilocks3 124 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^24`, `rho = 1/8`, `delta = 0.6520`):** 126-bit full `m`-row
linear
and affine correlated agreement (`L = 2078340240`, `P_* = 56872805523233196888`). -/
theorem benchmark_goldilocks3_n24_rate8_delta6520
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 2097152)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 2097152) ∧
        5838472 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 2078340240) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 2097152 5838472 u →
      (badLinearShifts D 2097152 5838472 u).card * q ≤ 56872805523233196888 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 2097152 5838472 u).card ≤ 56872805523233196888 * q ^ (m - 1)) ∧
      (badLinearShifts D 2097152 5838472 u).card * 2 ^ 126 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 2097152 5838472 (Fin.cons u₀ u) →
      (badAffineCombShifts D 2097152 5838472 u₀ u).card * q ≤ 56872805523233196888 * q ^ k ∧
      (badAffineCombShifts D 2097152 5838472 u₀ u).card * 2 ^ 126 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r8_d6520
  exact certify_verR_row D 16777216 2097152 5838472 8 3 2078340240 56872805523233196888
    qGoldilocks3 126 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

/-- **192-bit Goldilocks^3 (`n = 2^24`, `rho = 1/16`, `delta = 0.7550`):** 127-bit full `m`-row
linear
and affine correlated agreement (`L = 1585787685`, `P_* = 30875511079520810786`). -/
theorem benchmark_goldilocks3_n24_rate16_delta7550
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 1048576)
    (hq : qGoldilocks3 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 1048576) ∧
        4110418 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 1585787685) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 1048576 4110418 u →
      (badLinearShifts D 1048576 4110418 u).card * q ≤ 30875511079520810786 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 1048576 4110418 u).card ≤ 30875511079520810786 * q ^ (m - 1)) ∧
      (badLinearShifts D 1048576 4110418 u).card * 2 ^ 127 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 1048576 4110418 (Fin.cons u₀ u) →
      (badAffineCombShifts D 1048576 4110418 u₀ u).card * q ≤ 30875511079520810786 * q ^ k ∧
      (badAffineCombShifts D 1048576 4110418 u₀ u).card * 2 ^ 127 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r16_d7550
  exact certify_verR_row D 16777216 1048576 4110418 7 3 1585787685 30875511079520810786
    qGoldilocks3 127 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by unfold qGoldilocks3 pGoldilocks; norm_num) (by unfold qGoldilocks3 pGoldilocks; norm_num)

end Goldilocks3Benchmarks

/-! ## Section 7: 256-bit Prime Certified Full `m`-Row MCA Theorems (All 14 Rows) -/

section Prime256Benchmarks

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **256-bit Prime (`n = 2^18`, `rho = 1/2`, `delta = 0.2940 (e = 77070)`):** 198-bit full `m`-row
linear
and affine correlated agreement (`L = 119614112`, `P_* = 152374954626661915`). -/
theorem benchmark_prime256_n18_rate2_delta2940
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        185074 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 119614112) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 185074 u →
      (badLinearShifts D 131072 185074 u).card * q ≤ 152374954626661915 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 185074 u).card ≤ 152374954626661915 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 185074 u).card * 2 ^ 198 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 185074 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 185074 u₀ u).card * q ≤ 152374954626661915 * q ^ k ∧
      (badAffineCombShifts D 131072 185074 u₀ u).card * 2 ^ 198 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_d2940
  exact certify_verR_row D 262144 131072 185074 14 3 119614112 152374954626661915
    qSecp256 198 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^18`, `rho = 1/2`, `delta = 0.2950 (e = 77332)`):** 198-bit full `m`-row
linear
and affine correlated agreement (`L = 120197258`, `P_* = 217264146332658344`). -/
theorem benchmark_prime256_n18_rate2_delta2950
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        184812 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 120197258) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 184812 u →
      (badLinearShifts D 131072 184812 u).card * q ≤ 217264146332658344 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 184812 u).card ≤ 217264146332658344 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 184812 u).card * 2 ^ 198 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 184812 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 184812 u₀ u).card * q ≤ 217264146332658344 * q ^ k ∧
      (badAffineCombShifts D 131072 184812 u₀ u).card * 2 ^ 198 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_d2950
  exact certify_verR_row D 262144 131072 184812 14 3 120197258 217264146332658344
    qSecp256 198 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^18`, `rho = 1/2`, `e = 77459 (delta = 0.29548)`):** 198-bit full `m`-row
linear
and affine correlated agreement (`L = 120481979`, `P_* = 274351169591829452`). -/
theorem benchmark_prime256_n18_rate2_e77459
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        184685 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 120481979) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 184685 u →
      (badLinearShifts D 131072 184685 u).card * q ≤ 274351169591829452 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 184685 u).card ≤ 274351169591829452 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 184685 u).card * 2 ^ 198 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 184685 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 184685 u₀ u).card * q ≤ 274351169591829452 * q ^ k ∧
      (badAffineCombShifts D 131072 184685 u₀ u).card * 2 ^ 198 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_e77459
  exact certify_verR_row D 262144 131072 184685 14 3 120481979 274351169591829452
    qSecp256 198 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^18`, `rho = 1/4`, `delta = 0.5050`):** 200-bit full `m`-row linear
and affine correlated agreement (`L = 50285809`, `P_* = 36633612484261470`). -/
theorem benchmark_prime256_n18_rate4_delta5050
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 65536)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 65536) ∧
        129762 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 50285809) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 65536 129762 u →
      (badLinearShifts D 65536 129762 u).card * q ≤ 36633612484261470 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 65536 129762 u).card ≤ 36633612484261470 * q ^ (m - 1)) ∧
      (badLinearShifts D 65536 129762 u).card * 2 ^ 200 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 65536 129762 (Fin.cons u₀ u) →
      (badAffineCombShifts D 65536 129762 u₀ u).card * q ≤ 36633612484261470 * q ^ k ∧
      (badAffineCombShifts D 65536 129762 u₀ u).card * 2 ^ 200 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r4_d5050
  exact certify_verR_row D 262144 65536 129762 10 3 50285809 36633612484261470
    qSecp256 200 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^18`, `rho = 1/8`, `delta = 0.6520`):** 202-bit full `m`-row linear
and affine correlated agreement (`L = 32470864`, `P_* = 13882221779074418`). -/
theorem benchmark_prime256_n18_rate8_delta6520
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 32768)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 32768) ∧
        91227 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 32470864) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 32768 91227 u →
      (badLinearShifts D 32768 91227 u).card * q ≤ 13882221779074418 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 32768 91227 u).card ≤ 13882221779074418 * q ^ (m - 1)) ∧
      (badLinearShifts D 32768 91227 u).card * 2 ^ 202 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 32768 91227 (Fin.cons u₀ u) →
      (badAffineCombShifts D 32768 91227 u₀ u).card * q ≤ 13882221779074418 * q ^ k ∧
      (badAffineCombShifts D 32768 91227 u₀ u).card * 2 ^ 202 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r8_d6520
  exact certify_verR_row D 262144 32768 91227 8 3 32470864 13882221779074418
    qSecp256 202 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^18`, `rho = 1/16`, `delta = 0.7550`):** 203-bit full `m`-row linear
and affine correlated agreement (`L = 24773699`, `P_* = 7535365597659749`). -/
theorem benchmark_prime256_n18_rate16_delta7550
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 16384)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 16384) ∧
        64226 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 24773699) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 16384 64226 u →
      (badLinearShifts D 16384 64226 u).card * q ≤ 7535365597659749 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 16384 64226 u).card ≤ 7535365597659749 * q ^ (m - 1)) ∧
      (badLinearShifts D 16384 64226 u).card * 2 ^ 203 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 16384 64226 (Fin.cons u₀ u) →
      (badAffineCombShifts D 16384 64226 u₀ u).card * q ≤ 7535365597659749 * q ^ k ∧
      (badAffineCombShifts D 16384 64226 u₀ u).card * 2 ^ 203 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r16_d7550
  exact certify_verR_row D 262144 16384 64226 7 3 24773699 7535365597659749
    qSecp256 203 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^20`, `rho = 1/2`, `delta = 0.2950`):** 194-bit full `m`-row linear
and affine correlated agreement (`L = 480804118`, `P_* = 3489951881703852933`). -/
theorem benchmark_prime256_n20_rate2_delta2950
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 524288)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 524288) ∧
        739247 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 480804118) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 524288 739247 u →
      (badLinearShifts D 524288 739247 u).card * q ≤ 3489951881703852933 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 524288 739247 u).card ≤ 3489951881703852933 * q ^ (m - 1)) ∧
      (badLinearShifts D 524288 739247 u).card * 2 ^ 194 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 524288 739247 (Fin.cons u₀ u) →
      (badAffineCombShifts D 524288 739247 u₀ u).card * q ≤ 3489951881703852933 * q ^ k ∧
      (badAffineCombShifts D 524288 739247 u₀ u).card * 2 ^ 194 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r2_d2950
  exact certify_verR_row D 1048576 524288 739247 14 3 480804118 3489951881703852933
    qSecp256 194 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^20`, `rho = 1/4`, `delta = 0.5050`):** 196-bit full `m`-row linear
and affine correlated agreement (`L = 201152230`, `P_* = 586188975675042859`). -/
theorem benchmark_prime256_n20_rate4_delta5050
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 262144)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 262144) ∧
        519046 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 201152230) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 262144 519046 u →
      (badLinearShifts D 262144 519046 u).card * q ≤ 586188975675042859 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 262144 519046 u).card ≤ 586188975675042859 * q ^ (m - 1)) ∧
      (badLinearShifts D 262144 519046 u).card * 2 ^ 196 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 262144 519046 (Fin.cons u₀ u) →
      (badAffineCombShifts D 262144 519046 u₀ u).card * q ≤ 586188975675042859 * q ^ k ∧
      (badAffineCombShifts D 262144 519046 u₀ u).card * 2 ^ 196 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r4_d5050
  exact certify_verR_row D 1048576 262144 519046 10 3 201152230 586188975675042859
    qSecp256 196 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^20`, `rho = 1/8`, `delta = 0.6520`):** 198-bit full `m`-row linear
and affine correlated agreement (`L = 129893400`, `P_* = 222149589041279145`). -/
theorem benchmark_prime256_n20_rate8_delta6520
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 131072)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        364905 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 129893400) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 364905 u →
      (badLinearShifts D 131072 364905 u).card * q ≤ 222149589041279145 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 364905 u).card ≤ 222149589041279145 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 364905 u).card * 2 ^ 198 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 364905 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 364905 u₀ u).card * q ≤ 222149589041279145 * q ^ k ∧
      (badAffineCombShifts D 131072 364905 u₀ u).card * 2 ^ 198 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r8_d6520
  exact certify_verR_row D 1048576 131072 364905 8 3 129893400 222149589041279145
    qSecp256 198 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^20`, `rho = 1/16`, `delta = 0.7550`):** 199-bit full `m`-row linear
and affine correlated agreement (`L = 99107600`, `P_* = 120597315856462105`). -/
theorem benchmark_prime256_n20_rate16_delta7550
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 65536)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 65536) ∧
        256902 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 99107600) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 65536 256902 u →
      (badLinearShifts D 65536 256902 u).card * q ≤ 120597315856462105 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 65536 256902 u).card ≤ 120597315856462105 * q ^ (m - 1)) ∧
      (badLinearShifts D 65536 256902 u).card * 2 ^ 199 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 65536 256902 (Fin.cons u₀ u) →
      (badAffineCombShifts D 65536 256902 u₀ u).card * q ≤ 120597315856462105 * q ^ k ∧
      (badAffineCombShifts D 65536 256902 u₀ u).card * 2 ^ 199 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r16_d7550
  exact certify_verR_row D 1048576 65536 256902 7 3 99107600 120597315856462105
    qSecp256 199 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^24`, `rho = 1/2`, `delta = 0.2950`):** 186-bit full `m`-row linear
and affine correlated agreement (`L = 7692961443`, `P_* = 893448377132114745949`). -/
theorem benchmark_prime256_n24_rate2_delta2950
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 8388608)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 8388608) ∧
        11827938 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 7692961443) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 8388608 11827938 u →
      (badLinearShifts D 8388608 11827938 u).card * q ≤ 893448377132114745949 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 8388608 11827938 u).card ≤ 893448377132114745949 * q ^ (m - 1)) ∧
      (badLinearShifts D 8388608 11827938 u).card * 2 ^ 186 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 8388608 11827938 (Fin.cons u₀ u) →
      (badAffineCombShifts D 8388608 11827938 u₀ u).card * q ≤ 893448377132114745949 * q ^ k ∧
      (badAffineCombShifts D 8388608 11827938 u₀ u).card * 2 ^ 186 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r2_d2950
  exact certify_verR_row D 16777216 8388608 11827938 14 3 7692961443 893448377132114745949
    qSecp256 186 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^24`, `rho = 1/4`, `delta = 0.5050`):** 188-bit full `m`-row linear
and affine correlated agreement (`L = 3218483795`, `P_* = 150068764109085309216`). -/
theorem benchmark_prime256_n24_rate4_delta5050
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 4194304)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 4194304) ∧
        8304722 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 3218483795) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 4194304 8304722 u →
      (badLinearShifts D 4194304 8304722 u).card * q ≤ 150068764109085309216 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 4194304 8304722 u).card ≤ 150068764109085309216 * q ^ (m - 1)) ∧
      (badLinearShifts D 4194304 8304722 u).card * 2 ^ 188 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 4194304 8304722 (Fin.cons u₀ u) →
      (badAffineCombShifts D 4194304 8304722 u₀ u).card * q ≤ 150068764109085309216 * q ^ k ∧
      (badAffineCombShifts D 4194304 8304722 u₀ u).card * 2 ^ 188 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r4_d5050
  exact certify_verR_row D 16777216 4194304 8304722 10 3 3218483795 150068764109085309216
    qSecp256 188 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^24`, `rho = 1/8`, `delta = 0.6520`):** 190-bit full `m`-row linear
and affine correlated agreement (`L = 2078340240`, `P_* = 56872805523233196888`). -/
theorem benchmark_prime256_n24_rate8_delta6520
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 2097152)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 2097152) ∧
        5838472 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 2078340240) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 2097152 5838472 u →
      (badLinearShifts D 2097152 5838472 u).card * q ≤ 56872805523233196888 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 2097152 5838472 u).card ≤ 56872805523233196888 * q ^ (m - 1)) ∧
      (badLinearShifts D 2097152 5838472 u).card * 2 ^ 190 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 2097152 5838472 (Fin.cons u₀ u) →
      (badAffineCombShifts D 2097152 5838472 u₀ u).card * q ≤ 56872805523233196888 * q ^ k ∧
      (badAffineCombShifts D 2097152 5838472 u₀ u).card * 2 ^ 190 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r8_d6520
  exact certify_verR_row D 16777216 2097152 5838472 8 3 2078340240 56872805523233196888
    qSecp256 190 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

/-- **256-bit Prime (`n = 2^24`, `rho = 1/16`, `delta = 0.7550`):** 191-bit full `m`-row linear
and affine correlated agreement (`L = 1585787685`, `P_* = 30875511079520810786`). -/
theorem benchmark_prime256_n24_rate16_delta7550
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 1048576)
    (hq : qSecp256 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 1048576) ∧
        4110418 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 1585787685) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 1048576 4110418 u →
      (badLinearShifts D 1048576 4110418 u).card * q ≤ 30875511079520810786 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 1048576 4110418 u).card ≤ 30875511079520810786 * q ^ (m - 1)) ∧
      (badLinearShifts D 1048576 4110418 u).card * 2 ^ 191 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 1048576 4110418 (Fin.cons u₀ u) →
      (badAffineCombShifts D 1048576 4110418 u₀ u).card * q ≤ 30875511079520810786 * q ^ k ∧
      (badAffineCombShifts D 1048576 4110418 u₀ u).card * 2 ^ 191 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r16_d7550
  exact certify_verR_row D 16777216 1048576 4110418 7 3 1585787685 30875511079520810786
    qSecp256 191 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qSecp256_rewrite]; norm_num) (by rw [qSecp256_rewrite]; norm_num)

end Prime256Benchmarks

/-! ## Section 8: 384-bit Prime Certified Full `m`-Row MCA Theorems (All 14 Rows) -/

section Prime384Benchmarks

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **384-bit Prime (`n = 2^18`, `rho = 1/2`, `delta = 0.2940 (e = 77070)`):** 326-bit full `m`-row
linear
and affine correlated agreement (`L = 119614112`, `P_* = 152374954626661915`). -/
theorem benchmark_prime384_n18_rate2_delta2940
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        185074 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 119614112) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 185074 u →
      (badLinearShifts D 131072 185074 u).card * q ≤ 152374954626661915 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 185074 u).card ≤ 152374954626661915 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 185074 u).card * 2 ^ 326 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 185074 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 185074 u₀ u).card * q ≤ 152374954626661915 * q ^ k ∧
      (badAffineCombShifts D 131072 185074 u₀ u).card * 2 ^ 326 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_d2940
  exact certify_verR_row D 262144 131072 185074 14 3 119614112 152374954626661915
    qP384 326 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 126 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^18`, `rho = 1/2`, `delta = 0.2950 (e = 77332)`):** 326-bit full `m`-row
linear
and affine correlated agreement (`L = 120197258`, `P_* = 217264146332658344`). -/
theorem benchmark_prime384_n18_rate2_delta2950
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        184812 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 120197258) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 184812 u →
      (badLinearShifts D 131072 184812 u).card * q ≤ 217264146332658344 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 184812 u).card ≤ 217264146332658344 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 184812 u).card * 2 ^ 326 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 184812 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 184812 u₀ u).card * q ≤ 217264146332658344 * q ^ k ∧
      (badAffineCombShifts D 131072 184812 u₀ u).card * 2 ^ 326 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_d2950
  exact certify_verR_row D 262144 131072 184812 14 3 120197258 217264146332658344
    qP384 326 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 126 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^18`, `rho = 1/2`, `e = 77459 (delta = 0.29548)`):** 326-bit full `m`-row
linear
and affine correlated agreement (`L = 120481979`, `P_* = 274351169591829452`). -/
theorem benchmark_prime384_n18_rate2_e77459
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 131072)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        184685 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 120481979) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 184685 u →
      (badLinearShifts D 131072 184685 u).card * q ≤ 274351169591829452 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 184685 u).card ≤ 274351169591829452 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 184685 u).card * 2 ^ 326 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 184685 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 184685 u₀ u).card * q ≤ 274351169591829452 * q ^ k ∧
      (badAffineCombShifts D 131072 184685 u₀ u).card * 2 ^ 326 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r2_e77459
  exact certify_verR_row D 262144 131072 184685 14 3 120481979 274351169591829452
    qP384 326 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 126 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^18`, `rho = 1/4`, `delta = 0.5050`):** 328-bit full `m`-row linear
and affine correlated agreement (`L = 50285809`, `P_* = 36633612484261470`). -/
theorem benchmark_prime384_n18_rate4_delta5050
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 65536)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 65536) ∧
        129762 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 50285809) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 65536 129762 u →
      (badLinearShifts D 65536 129762 u).card * q ≤ 36633612484261470 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 65536 129762 u).card ≤ 36633612484261470 * q ^ (m - 1)) ∧
      (badLinearShifts D 65536 129762 u).card * 2 ^ 328 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 65536 129762 (Fin.cons u₀ u) →
      (badAffineCombShifts D 65536 129762 u₀ u).card * q ≤ 36633612484261470 * q ^ k ∧
      (badAffineCombShifts D 65536 129762 u₀ u).card * 2 ^ 328 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r4_d5050
  exact certify_verR_row D 262144 65536 129762 10 3 50285809 36633612484261470
    qP384 328 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 128 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^18`, `rho = 1/8`, `delta = 0.6520`):** 330-bit full `m`-row linear
and affine correlated agreement (`L = 32470864`, `P_* = 13882221779074418`). -/
theorem benchmark_prime384_n18_rate8_delta6520
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 32768)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 32768) ∧
        91227 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 32470864) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 32768 91227 u →
      (badLinearShifts D 32768 91227 u).card * q ≤ 13882221779074418 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 32768 91227 u).card ≤ 13882221779074418 * q ^ (m - 1)) ∧
      (badLinearShifts D 32768 91227 u).card * 2 ^ 330 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 32768 91227 (Fin.cons u₀ u) →
      (badAffineCombShifts D 32768 91227 u₀ u).card * q ≤ 13882221779074418 * q ^ k ∧
      (badAffineCombShifts D 32768 91227 u₀ u).card * 2 ^ 330 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r8_d6520
  exact certify_verR_row D 262144 32768 91227 8 3 32470864 13882221779074418
    qP384 330 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 130 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^18`, `rho = 1/16`, `delta = 0.7550`):** 331-bit full `m`-row linear
and affine correlated agreement (`L = 24773699`, `P_* = 7535365597659749`). -/
theorem benchmark_prime384_n18_rate16_delta7550
    (D : Finset F) (hD : D.card = 262144) (hchar : CharGt F 16384)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 16384) ∧
        64226 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 24773699) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 16384 64226 u →
      (badLinearShifts D 16384 64226 u).card * q ≤ 7535365597659749 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 16384 64226 u).card ≤ 7535365597659749 * q ^ (m - 1)) ∧
      (badLinearShifts D 16384 64226 u).card * 2 ^ 331 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 16384 64226 (Fin.cons u₀ u) →
      (badAffineCombShifts D 16384 64226 u₀ u).card * q ≤ 7535365597659749 * q ^ k ∧
      (badAffineCombShifts D 16384 64226 u₀ u).card * 2 ^ 331 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n18_r16_d7550
  exact certify_verR_row D 262144 16384 64226 7 3 24773699 7535365597659749
    qP384 331 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 131 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^20`, `rho = 1/2`, `delta = 0.2950`):** 322-bit full `m`-row linear
and affine correlated agreement (`L = 480804118`, `P_* = 3489951881703852933`). -/
theorem benchmark_prime384_n20_rate2_delta2950
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 524288)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 524288) ∧
        739247 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 480804118) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 524288 739247 u →
      (badLinearShifts D 524288 739247 u).card * q ≤ 3489951881703852933 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 524288 739247 u).card ≤ 3489951881703852933 * q ^ (m - 1)) ∧
      (badLinearShifts D 524288 739247 u).card * 2 ^ 322 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 524288 739247 (Fin.cons u₀ u) →
      (badAffineCombShifts D 524288 739247 u₀ u).card * q ≤ 3489951881703852933 * q ^ k ∧
      (badAffineCombShifts D 524288 739247 u₀ u).card * 2 ^ 322 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r2_d2950
  exact certify_verR_row D 1048576 524288 739247 14 3 480804118 3489951881703852933
    qP384 322 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 122 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^20`, `rho = 1/4`, `delta = 0.5050`):** 324-bit full `m`-row linear
and affine correlated agreement (`L = 201152230`, `P_* = 586188975675042859`). -/
theorem benchmark_prime384_n20_rate4_delta5050
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 262144)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 262144) ∧
        519046 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 201152230) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 262144 519046 u →
      (badLinearShifts D 262144 519046 u).card * q ≤ 586188975675042859 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 262144 519046 u).card ≤ 586188975675042859 * q ^ (m - 1)) ∧
      (badLinearShifts D 262144 519046 u).card * 2 ^ 324 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 262144 519046 (Fin.cons u₀ u) →
      (badAffineCombShifts D 262144 519046 u₀ u).card * q ≤ 586188975675042859 * q ^ k ∧
      (badAffineCombShifts D 262144 519046 u₀ u).card * 2 ^ 324 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r4_d5050
  exact certify_verR_row D 1048576 262144 519046 10 3 201152230 586188975675042859
    qP384 324 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 124 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^20`, `rho = 1/8`, `delta = 0.6520`):** 326-bit full `m`-row linear
and affine correlated agreement (`L = 129893400`, `P_* = 222149589041279145`). -/
theorem benchmark_prime384_n20_rate8_delta6520
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 131072)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 131072) ∧
        364905 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 129893400) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 131072 364905 u →
      (badLinearShifts D 131072 364905 u).card * q ≤ 222149589041279145 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 131072 364905 u).card ≤ 222149589041279145 * q ^ (m - 1)) ∧
      (badLinearShifts D 131072 364905 u).card * 2 ^ 326 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 131072 364905 (Fin.cons u₀ u) →
      (badAffineCombShifts D 131072 364905 u₀ u).card * q ≤ 222149589041279145 * q ^ k ∧
      (badAffineCombShifts D 131072 364905 u₀ u).card * 2 ^ 326 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r8_d6520
  exact certify_verR_row D 1048576 131072 364905 8 3 129893400 222149589041279145
    qP384 326 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 126 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^20`, `rho = 1/16`, `delta = 0.7550`):** 327-bit full `m`-row linear
and affine correlated agreement (`L = 99107600`, `P_* = 120597315856462105`). -/
theorem benchmark_prime384_n20_rate16_delta7550
    (D : Finset F) (hD : D.card = 1048576) (hchar : CharGt F 65536)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 65536) ∧
        256902 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 99107600) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 65536 256902 u →
      (badLinearShifts D 65536 256902 u).card * q ≤ 120597315856462105 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 65536 256902 u).card ≤ 120597315856462105 * q ^ (m - 1)) ∧
      (badLinearShifts D 65536 256902 u).card * 2 ^ 327 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 65536 256902 (Fin.cons u₀ u) →
      (badAffineCombShifts D 65536 256902 u₀ u).card * q ≤ 120597315856462105 * q ^ k ∧
      (badAffineCombShifts D 65536 256902 u₀ u).card * 2 ^ 327 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n20_r16_d7550
  exact certify_verR_row D 1048576 65536 256902 7 3 99107600 120597315856462105
    qP384 327 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 127 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^24`, `rho = 1/2`, `delta = 0.2950`):** 314-bit full `m`-row linear
and affine correlated agreement (`L = 7692961443`, `P_* = 893448377132114745949`). -/
theorem benchmark_prime384_n24_rate2_delta2950
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 8388608)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 8388608) ∧
        11827938 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 7692961443) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 8388608 11827938 u →
      (badLinearShifts D 8388608 11827938 u).card * q ≤ 893448377132114745949 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 8388608 11827938 u).card ≤ 893448377132114745949 * q ^ (m - 1)) ∧
      (badLinearShifts D 8388608 11827938 u).card * 2 ^ 314 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 8388608 11827938 (Fin.cons u₀ u) →
      (badAffineCombShifts D 8388608 11827938 u₀ u).card * q ≤ 893448377132114745949 * q ^ k ∧
      (badAffineCombShifts D 8388608 11827938 u₀ u).card * 2 ^ 314 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r2_d2950
  exact certify_verR_row D 16777216 8388608 11827938 14 3 7692961443 893448377132114745949
    qP384 314 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 114 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^24`, `rho = 1/4`, `delta = 0.5050`):** 316-bit full `m`-row linear
and affine correlated agreement (`L = 3218483795`, `P_* = 150068764109085309216`). -/
theorem benchmark_prime384_n24_rate4_delta5050
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 4194304)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 4194304) ∧
        8304722 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 3218483795) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 4194304 8304722 u →
      (badLinearShifts D 4194304 8304722 u).card * q ≤ 150068764109085309216 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 4194304 8304722 u).card ≤ 150068764109085309216 * q ^ (m - 1)) ∧
      (badLinearShifts D 4194304 8304722 u).card * 2 ^ 316 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 4194304 8304722 (Fin.cons u₀ u) →
      (badAffineCombShifts D 4194304 8304722 u₀ u).card * q ≤ 150068764109085309216 * q ^ k ∧
      (badAffineCombShifts D 4194304 8304722 u₀ u).card * 2 ^ 316 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r4_d5050
  exact certify_verR_row D 16777216 4194304 8304722 10 3 3218483795 150068764109085309216
    qP384 316 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 116 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^24`, `rho = 1/8`, `delta = 0.6520`):** 318-bit full `m`-row linear
and affine correlated agreement (`L = 2078340240`, `P_* = 56872805523233196888`). -/
theorem benchmark_prime384_n24_rate8_delta6520
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 2097152)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 2097152) ∧
        5838472 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 2078340240) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 2097152 5838472 u →
      (badLinearShifts D 2097152 5838472 u).card * q ≤ 56872805523233196888 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 2097152 5838472 u).card ≤ 56872805523233196888 * q ^ (m - 1)) ∧
      (badLinearShifts D 2097152 5838472 u).card * 2 ^ 318 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 2097152 5838472 (Fin.cons u₀ u) →
      (badAffineCombShifts D 2097152 5838472 u₀ u).card * q ≤ 56872805523233196888 * q ^ k ∧
      (badAffineCombShifts D 2097152 5838472 u₀ u).card * 2 ^ 318 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r8_d6520
  exact certify_verR_row D 16777216 2097152 5838472 8 3 2078340240 56872805523233196888
    qP384 318 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 118 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

/-- **384-bit Prime (`n = 2^24`, `rho = 1/16`, `delta = 0.7550`):** 319-bit full `m`-row linear
and affine correlated agreement (`L = 1585787685`, `P_* = 30875511079520810786`). -/
theorem benchmark_prime384_n24_rate16_delta7550
    (D : Finset F) (hD : D.card = 16777216) (hchar : CharGt F 1048576)
    (hq : qP384 ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < 1048576) ∧
        4110418 ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ 1585787685) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D 1048576 4110418 u →
      (badLinearShifts D 1048576 4110418 u).card * q ≤ 30875511079520810786 * q ^ m ∧
      (1 ≤ m → (badLinearShifts D 1048576 4110418 u).card ≤ 30875511079520810786 * q ^ (m - 1)) ∧
      (badLinearShifts D 1048576 4110418 u).card * 2 ^ 319 ≤ q ^ m) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D 1048576 4110418 (Fin.cons u₀ u) →
      (badAffineCombShifts D 1048576 4110418 u₀ u).card * q ≤ 30875511079520810786 * q ^ k ∧
      (badAffineCombShifts D 1048576 4110418 u₀ u).card * 2 ^ 319 ≤ q ^ k) := by
  obtain ⟨hL0, hrk, hdim, _, hL, hP⟩ := cert_n24_r16_d7550
  exact certify_verR_row D 16777216 1048576 4110418 7 3 1585787685 30875511079520810786
    qP384 319 hD hchar hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hL0]; norm_num) (by rw [hL0]; norm_num)
    (by rw [hrk, hdim]; norm_num) hL hP
    (by rw [qP384_rewrite]; norm_num)
    (by refine pow_two_split_le _ _ 200 119 _ (by omega) ?_; rw [qP384_rewrite]; norm_num)

end Prime384Benchmarks

end Papers.grand_capacity_rs
