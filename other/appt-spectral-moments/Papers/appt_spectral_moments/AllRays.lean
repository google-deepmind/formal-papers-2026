module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Sharp Spectral Moments for Absolutely PPT Qutrit-Qudit States",
Hexagon 2612.05292v1 (2026), https://hexagonmath.org/2612.05292v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9
-/

public import Papers.appt_spectral_moments.Defs
public import Papers.appt_spectral_moments.ConeGen
public import Papers.appt_spectral_moments.Ray5
public import Papers.appt_spectral_moments.AllRaysEngine
public import Papers.appt_spectral_moments.AllRaysData
public import Papers.appt_spectral_moments.AllRaysChecks1
public import Papers.appt_spectral_moments.AllRaysChecks2
public import Papers.appt_spectral_moments.AllRaysChecks3

/-!
# AllRays

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators
open ConeGenData AllRaysData

/-! ### Complete All-131-Rays Verification & Main Universal All-`p` (`p ≥ 2`) APPT Theorems

Proves end-to-end in the Lean 4.31.0 kernel:
1. `all_C6_rays_dominated_all_p`: every one of the 131 extreme rays of `C₆` is dominated by
   `apptThreshold n hn p` for ALL `n ≥ 3`, ALL `3 ≤ k ≤ 3n - 6`, and ALL real `p ≥ 2`.
2. `K6_spectrum_moment_bound_all_p`: every ordered trace-one spectrum in `K₆(3n)` satisfies
   `∑ j, (lam j)^p ≤ apptThreshold n hn p` for ALL real `p ≥ 2`.
3. `L1_psd_spectrum_moment_bound_all_p`: every ordered trace-one spectrum on `ℂ³ ⊗ ℂⁿ` (`n ≥ 3`)
   satisfying Hildebrand's boundary LMI `L₁(b) ≽ 0` obeys `∑ j, (lam j)^p ≤ apptThreshold n hn p`
   for ALL real `p ≥ 2`.
4. `L1_psd_renyi_entropy_lower_bound_all_p`: sharp Rényi-`p` entropy lower bound for ALL real `p ≥
2`.
5. `firstFamily_L1_L2_psd` and `ratioFamily_L1_L2_psd`: exact attainability of `apptThreshold n hn
p`
   by ordered trace-one spectra satisfying BOTH `L₁ ≽ 0` AND `L₂ ≽ 0`.
-/

/-- The sharp two-family APPT spectral-moment threshold on `ℂ³ ⊗ ℂⁿ` (`n ≥ 3`) for real `p ≥ 2`. -/
noncomputable def apptThreshold (n : ℕ) (hn : 3 ≤ n) (p : ℝ) : ℝ :=
  max (firstMoment (3 * n) p)
    ((Finset.Icc 3 (3 * n - 6)).sup'
      ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun k => ratioMoment (3 * n) k p))

theorem firstMoment_le_apptThreshold (n : ℕ) (hn : 3 ≤ n) (p : ℝ) :
    firstMoment (3 * n) p ≤ apptThreshold n hn p :=
  le_max_left _ _

theorem ratioMoment_le_apptThreshold (n k : ℕ) (hn : 3 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤
  3 * n - 6) (p : ℝ) :
    ratioMoment (3 * n) k p ≤ apptThreshold n hn p :=
  le_trans
    (Finset.le_sup' (f := fun j => ratioMoment (3 * n) j p) (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))
    (le_max_right _ _)

theorem max_first_ratio_le_apptThreshold (n k : ℕ) (hn : 3 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤
  3 * n - 6) (p : ℝ) :
    max (firstMoment (3 * n) p) (ratioMoment (3 * n) k p) ≤ apptThreshold n hn p :=
  max_le (firstMoment_le_apptThreshold n hn p) (ratioMoment_le_apptThreshold n k hn hk1 hk2 p)

/-! #### 1. Exact Identity of the Three Distinguished Rays (`RAY1`, `RAY2`, `R₅`) -/

private theorem ray98_eq : rays6[98]! = ⟨2, 0, 0, 0, 0, 0, 0, 0, 1⟩ := by decide
private theorem ray34_eq : rays6[34]! = ⟨0, 0, 1, 0, 0, 0, 0, 0, 1⟩ := by decide
private theorem ray115_eq : rays6[115]! = ⟨5, 1, 0, 0, 0, 0, 0, 0, 3⟩ := by decide

private theorem rayMoment_RAY1 {d k : ℕ} (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6) (p : ℝ) :
    rayMoment (⟨2, 0, 0, 0, 0, 0, 0, 0, 1⟩ : Z9).toNatVec d k p = firstMoment d p := by
  let z : Z9 := ⟨2, 0, 0, 0, 0, 0, 0, 0, 1⟩
  change rayMoment z.toNatVec d k p = firstMoment d p
  have hz : z.isNonneg = true := by decide
  have htr : ((rayTrace z.toNatVec d k : ℕ) : ℝ) = (d : ℝ) + 2 := by
    rw [z.rayTrace_eq hz hd hk1 hk2]; dsimp [z, Z9.A, Z9.B, Z9.C, Z9.s3, Z9.s4, Z9.s5, Z9.s6,
      Z9.s7, Z9.s8]; norm_num
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  dsimp only [rayMoment, firstMoment]
  rw [htr]
  simp_rw [z.raySuf_eq hz]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_one]
  dsimp [blockMult, Z9.sufAt, z, Z9.s0, Z9.s1, Z9.s2, Z9.s3, Z9.s4, Z9.s5, Z9.s6, Z9.s7, Z9.s8]
  have hk2' : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hdk' : ((d - 5 - k : ℕ) : ℝ) = (d : ℝ) - 5 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hk2', hdk']
  norm_num
  rw [Real.div_rpow (by norm_num) hd2.le, Real.inv_rpow hd2.le, inv_eq_one_div]
  ring

private theorem rayMoment_RAY2 {d k : ℕ} (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6) (p : ℝ) :
    rayMoment (⟨0, 0, 1, 0, 0, 0, 0, 0, 1⟩ : Z9).toNatVec d k p = ratioMoment d k p := by
  let z : Z9 := ⟨0, 0, 1, 0, 0, 0, 0, 0, 1⟩
  change rayMoment z.toNatVec d k p = ratioMoment d k p
  have hz : z.isNonneg = true := by decide
  have htr : ((rayTrace z.toNatVec d k : ℕ) : ℝ) = (d : ℝ) + (k : ℝ) := by
    rw [z.rayTrace_eq hz hd hk1 hk2]; dsimp [z, Z9.A, Z9.B, Z9.C, Z9.s3, Z9.s4, Z9.s5, Z9.s6,
      Z9.s7, Z9.s8]; norm_num
  have hdk : (0 : ℝ) < (d : ℝ) + (k : ℝ) := by positivity
  dsimp only [rayMoment, ratioMoment]
  rw [htr]
  simp_rw [z.raySuf_eq hz]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_one]
  dsimp [blockMult, Z9.sufAt, z, Z9.s0, Z9.s1, Z9.s2, Z9.s3, Z9.s4, Z9.s5, Z9.s6, Z9.s7, Z9.s8]
  have hk2' : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hdk' : ((d - 5 - k : ℕ) : ℝ) = (d : ℝ) - 5 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hk2', hdk']
  norm_num
  rw [Real.div_rpow (by norm_num) hdk.le, Real.inv_rpow hdk.le, inv_eq_one_div]
  ring

private theorem ray115_toNatVec_eq : (⟨5, 1, 0, 0, 0, 0, 0, 0, 3⟩ : Z9).toNatVec = rayR5 := by
  funext r; fin_cases r <;> rfl

/-! #### 2. Complete 131-Index Partition Check -/

private def g3Idxs : List ℕ :=
  [38, 47, 51, 52, 53, 54, 60, 61, 70, 73, 74, 84, 96, 97, 107, 108,
   113, 114, 116, 118, 119, 122, 124, 126, 128, 129, 130]

private theorem all_131_covered :
    (List.range 131).all (fun i =>
      (i == 98) || (i == 34) || (i == 115) ||
      group2ACerts.any (fun p => p.1 == i) ||
      group2BIdxs.any (fun j => j == i) ||
      g3Idxs.any (fun j => j == i)) = true := by decide

/-! #### 3. Universal All-`p` (`p ≥ 2`) Ray Domination Across ALL 131 Extreme Rays of `C₆` -/

theorem rays6_mem_basic {z : Z9} (hz : z ∈ rays6) : checkRayBasic z = true :=
  List.all_eq_true.mp rays6_all_basic_ok z hz

private theorem max_first_ratio_kp_le (n k : ℕ) (hn : 3 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    (b : Bool) (p : ℝ) :
    max (firstMoment (3 * n) p) (ratioMoment (3 * n) (if b then k else n) p) ≤
      apptThreshold n hn p := by
  cases b
  · exact max_first_ratio_le_apptThreshold n n hn hn (by omega) p
  · exact max_first_ratio_le_apptThreshold n k hn hk1 hk2 p

/-- **Universal All-`p` Ray Domination Theorem (All 131 Extreme Rays of `C₆`):**
For EVERY real `p ≥ 2`, EVERY integer `n ≥ 3`, EVERY extreme ray `z ∈ rays6`, and EVERY
middle jump index `3 ≤ k ≤ 3n - 6`: `rayMoment z.toNatVec (3n) k p ≤ apptThreshold n hn p`! -/
theorem all_C6_rays_dominated_all_p (p : ℝ) (hp : 2 ≤ p) (n : ℕ) (hn : 3 ≤ n)
    (z : Z9) (hz : z ∈ rays6) (k : ℕ) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6) :
    rayMoment z.toNatVec (3 * n) k p ≤ apptThreshold n hn p := by
  -- Small dimensions `n ∈ {3, 4, 5, 6, 7, 8}`: single uniform check against `firstMoment`!
  by_cases hn8 : n ≤ 8
  · have hsm := List.all_eq_true.mp rays6_all_smallDims_ok z hz
    simp only [checkSmallOrRay1, Bool.or_eq_true, beq_iff_eq] at hsm
    rcases hsm with rfl | hchk
    · rw [rayMoment_RAY1 (by omega) hk1 hk2 p]
      exact firstMoment_le_apptThreshold n hn p
    · exact (rayMoment_le_first_of_smallDims hchk hn hn8 hk1 hk2 hp).trans
        (firstMoment_le_apptThreshold n hn p)
  · -- Large dimensions `n ≥ 9` (`d = 3*n ≥ 27`): dispatch via complete 131-index partition!
    push Not at hn8
    have hn9 : 9 ≤ n := by omega
    obtain ⟨i, hi_lt, hz_eq⟩ := List.mem_iff_getElem.mp hz
    have hi131 : i < 131 := by rw [rays6_length] at hi_lt; exact hi_lt
    have hbas : checkRayBasic z = true := rays6_mem_basic hz
    have hbang : rays6[i]! = z := by rw [← hz_eq]; simp [hi_lt]
    have hopt : rays6[i]? = some z := by rw [← hz_eq]; simp [hi_lt]
    have hcov := List.all_eq_true.mp all_131_covered i (List.mem_range.mpr hi131)
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcov
    rcases hcov with ((((rfl | rfl) | rfl) | ⟨⟨idx, c⟩, hmem, hidx⟩) | ⟨j2B, hmem2B,
      hj2B⟩) | ⟨j3, hmem3, hj3⟩
    · -- Index 98: `RAY1`
      rw [← hbang, ray98_eq, rayMoment_RAY1 (by omega) hk1 hk2 p]
      exact firstMoment_le_apptThreshold n hn p
    · -- Index 34: `RAY2`
      rw [← hbang, ray34_eq, rayMoment_RAY2 (by omega) hk1 hk2 p]
      exact ratioMoment_le_apptThreshold n k hn hk1 hk2 p
    · -- Index 115: `RAY_R5`
      rw [← hbang, ray115_eq, ray115_toNatVec_eq]
      exact (rayR5_dominated_all_p n k hn hk1 hk2 p hp).trans
        (max_first_ratio_le_apptThreshold n n hn hn (by omega) p)
    · -- Group 2A (73 rays)
      have hchk := List.all_eq_true.mp group2A_all_ok (idx, c) hmem
      rw [hidx, hopt] at hchk; dsimp only at hchk
      exact (rayMoment_le_ratioN_of_group2A hchk hn9 hk1 hk2 hp).trans
        (ratioMoment_le_apptThreshold n n hn hn (by omega) p)
    · -- Group 2B (28 rays)
      rw [hj2B] at hmem2B
      have hchk := List.all_eq_true.mp group2B_all_ok i hmem2B
      rw [hopt] at hchk; dsimp only at hchk
      exact (rayMoment_le_first_of_group2B hchk hn9 hk1 hk2 hp).trans
        (firstMoment_le_apptThreshold n hn p)
    · -- Group 3 (27 rays)
      rw [hj3] at hmem3
      simp only [g3Idxs, List.mem_cons, List.not_mem_nil, or_false] at hmem3
      rw [← hbang] at hbas ⊢
      rcases hmem3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_38_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_47_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_51_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_52_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_53_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_54_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_60_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_61_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Ray70 hbas g3_70_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_le_apptThreshold n k hn hk1 hk2 p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_73_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_74_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3B0 hbas g3_84_ok hn9 (by dsimp [g3R84Dim0]; omega)
          hk1 hk2 hp).trans (max_first_ratio_le_apptThreshold n n hn hn (by omega) p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_96_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_97_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_107_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · -- Index 108 (`B0_split36`): `n = 9, 10, 11` fixed + `n ≥ 12` (`d ≥ 36`) univariate!
        by_cases hn12 : 12 ≤ n
        · exact (rayMoment_le_max_of_g3B0 hbas g3_108_36_ok hn9 (by omega) hk1 hk2 hp).trans
            (max_first_ratio_le_apptThreshold n n hn hn (by omega) p)
        · have hn_cases : n = 9 ∨ n = 10 ∨ n = 11 := by omega
          rcases hn_cases with rfl | rfl | rfl
          · exact (rayMoment_le_max_of_g3B0Fixed hbas g3_108_27_ok hn9 rfl hk1 hk2 hp).trans
              (max_first_ratio_le_apptThreshold 9 9 hn hn (by omega) p)
          · exact (rayMoment_le_max_of_g3B0Fixed hbas g3_108_30_ok hn9 rfl hk1 hk2 hp).trans
              (max_first_ratio_le_apptThreshold 10 10 hn hn (by omega) p)
          · exact (rayMoment_le_max_of_g3B0Fixed hbas g3_108_33_ok hn9 rfl hk1 hk2 hp).trans
              (max_first_ratio_le_apptThreshold 11 11 hn hn (by omega) p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_113_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_114_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3B0 hbas g3_116_ok hn9 (by dsimp [g3R116Dim0]; omega)
          hk1 hk2 hp).trans (max_first_ratio_le_apptThreshold n n hn hn (by omega) p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_118_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_119_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_122_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_124_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_126_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_128_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_129_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)
      · exact (rayMoment_le_max_of_g3Bpos hbas g3_130_ok hn9 hk1 hk2 hp).trans
          (max_first_ratio_kp_le n k hn hk1 hk2 _ p)

/-! #### 4. Main Universal All-`p` (`p ≥ 2`) Spectral-Moment & Rényi-Entropy Theorems -/

/-- **Universal All-`p` Spectral-Moment Theorem on the 6-Cut Polytope `K₆(3n)`:**
For EVERY integer `n ≥ 3`, EVERY real `p ≥ 2`, and EVERY ordered trace-one spectrum `lam : Fin
(3n) → ℝ`
whose boundary gap vector lies in the 6-cut cone `C₆`,
`∑ j, (lam j)^p ≤ apptThreshold n hn p`! -/
theorem K6_spectrum_moment_bound_all_p (n : ℕ) (hn : 3 ≤ n)
    (lam : Fin (3 * n) → ℝ) (hanti : Antitone lam) (hnn : ∀ j, 0 ≤ lam j)
    (htr : ∑ j, lam j = 1)
    (h1 : 0 ≤ cutEval cut1 (nineDiff (boundary9 (by omega) lam)))
    (h2 : 0 ≤ cutEval cut2 (nineDiff (boundary9 (by omega) lam)))
    (h3 : 0 ≤ cutEval cut3 (nineDiff (boundary9 (by omega) lam)))
    (h4 : 0 ≤ cutEval cut4 (nineDiff (boundary9 (by omega) lam)))
    (h5 : 0 ≤ cutEval cut5 (nineDiff (boundary9 (by omega) lam)))
    (h6 : 0 ≤ cutEval cut6 (nineDiff (boundary9 (by omega) lam)))
    (p : ℝ) (hp : 2 ≤ p) :
    ∑ j : Fin (3 * n), (lam j) ^ p ≤ apptThreshold n hn p := by
  have hd : 9 ≤ 3 * n := by omega
  have hdiff_nn : ∀ r : Fin 9, 0 ≤ nineDiff (boundary9 hd lam) r := fun r => by
    fin_cases r <;> dsimp [nineDiff, boundary9]
    · linarith [hanti (show (⟨0, by omega⟩ : Fin (3 * n)) ≤ ⟨1, by omega⟩ by simp [Fin.le_def])]
    · linarith [hanti (show (⟨1, by omega⟩ : Fin (3 * n)) ≤ ⟨2, by omega⟩ by simp [Fin.le_def])]
    · linarith [hanti (show (⟨2, by omega⟩ : Fin (3 * n)) ≤ ⟨3 * n - 6,
      by omega⟩ by simp [Fin.le_def]; omega)]
    · linarith [hanti (show (⟨3 * n - 6, by omega⟩ : Fin (3 * n)) ≤ ⟨3 * n - 5,
      by omega⟩ by simp [Fin.le_def]; omega)]
    · linarith [hanti (show (⟨3 * n - 5, by omega⟩ : Fin (3 * n)) ≤ ⟨3 * n - 4,
      by omega⟩ by simp [Fin.le_def]; omega)]
    · linarith [hanti (show (⟨3 * n - 4, by omega⟩ : Fin (3 * n)) ≤ ⟨3 * n - 3,
      by omega⟩ by simp [Fin.le_def]; omega)]
    · linarith [hanti (show (⟨3 * n - 3, by omega⟩ : Fin (3 * n)) ≤ ⟨3 * n - 2,
      by omega⟩ by simp [Fin.le_def]; omega)]
    · linarith [hanti (show (⟨3 * n - 2, by omega⟩ : Fin (3 * n)) ≤ ⟨3 * n - 1,
      by omega⟩ by simp [Fin.le_def]; omega)]
    · exact hnn ⟨3 * n - 1, by omega⟩
  have hcone : nineDiff (boundary9 hd lam) ∈ listCone rays6 :=
    six_cut_cone_generated _ hdiff_nn h1 h2 h3 h4 h5 h6
  apply spectrum_moment_bound_of_listCone hd rays6
    (fun z hz => (rayBasic_sound (rays6_mem_basic hz) hd le_rfl (by omega)).1)
    (fun z hz k hk1 hk2 => (rayBasic_sound (rays6_mem_basic hz) hd hk1 hk2).2.1)
    lam hanti hnn htr hcone (by linarith : (1 : ℝ) ≤ p)
  exact fun z hz k hk1 hk2 => all_C6_rays_dominated_all_p p hp n hn z hz k hk1 hk2

/-- **Main Universal All-`p` APPT Spectral-Moment Theorem (`L₁ ≽ 0` → Exact Two-Family Bound):**
For EVERY integer `n ≥ 3`, EVERY real `p ≥ 2`, and EVERY ordered trace-one spectrum `lam : Fin
(3n) → ℝ`
satisfying Hildebrand's APPT boundary matrix inequality `L₁(boundary9 lam) ≽ 0`:
`∑ j, (lam j)^p ≤ apptThreshold n hn p`! -/
theorem L1_psd_spectrum_moment_bound_all_p (n : ℕ) (hn : 3 ≤ n)
    (lam : Fin (3 * n) → ℝ) (hanti : Antitone lam) (hnn : ∀ j, 0 ≤ lam j)
    (htr : ∑ j, lam j = 1)
    (hL1 : (L1 (boundary9 (by omega) lam)).PosSemidef)
    (p : ℝ) (hp : 2 ≤ p) :
    ∑ j : Fin (3 * n), (lam j) ^ p ≤ apptThreshold n hn p := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lmi_implies_six_cuts (boundary9 (by omega) lam) hL1
  exact K6_spectrum_moment_bound_all_p n hn lam hanti hnn htr h1 h2 h3 h4 h5 h6 p hp

/-- **Main Universal All-`p` APPT Rényi-`p` Entropy Lower Bound (`p ≥ 2`):**
For EVERY integer `n ≥ 3`, EVERY real `p ≥ 2`, and EVERY ordered trace-one spectrum `lam` with
`L₁(b) ≽ 0`:
`H_p(lam) = (1 / (1 - p)) * log (∑ j, (lam j)^p) ≥ (1 / (1 - p)) * log (apptThreshold n hn p)`! -/
theorem L1_psd_renyi_entropy_lower_bound_all_p (n : ℕ) (hn : 3 ≤ n)
    (lam : Fin (3 * n) → ℝ) (hanti : Antitone lam) (hnn : ∀ j, 0 ≤ lam j)
    (htr : ∑ j, lam j = 1)
    (hL1 : (L1 (boundary9 (by omega) lam)).PosSemidef)
    (p : ℝ) (hp : 2 ≤ p) :
    (1 / (1 - p)) * Real.log (apptThreshold n hn p) ≤
      (1 / (1 - p)) * Real.log (∑ j : Fin (3 * n), (lam j) ^ p) := by
  have hmom := L1_psd_spectrum_moment_bound_all_p n hn lam hanti hnn htr hL1 p hp
  have hpos : 0 < ∑ j : Fin (3 * n), (lam j) ^ p := by
    have hex : ∃ j : Fin (3 * n), 0 < lam j := by
      by_contra hall
      push Not at hall
      have hzero : ∑ j : Fin (3 * n), lam j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hnn j)
      linarith
    obtain ⟨j0, hj0⟩ := hex
    exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (hnn j) p) ⟨j0, Finset.mem_univ j0,
      Real.rpow_pos_of_pos hj0 p⟩
  have hlog : Real.log (∑ j : Fin (3 * n), (lam j) ^ p) ≤ Real.log (apptThreshold n hn p) :=
    Real.log_le_log hpos hmom
  have hneg : 1 / (1 - p) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
  exact mul_le_mul_of_nonpos_left hlog hneg

/-! #### 5. Exact Attainability: Both Extremal Families Satisfy `L₁ ≽ 0` AND `L₂ ≽ 0` -/

/-- Explicit single-spike spectrum `λ^(1)(d) = (3, 1^{d-1}) / (d + 2)`. -/
noncomputable def firstSpec (d : ℕ) (j : Fin d) : ℝ :=
  if j.val = 0 then 3 / ((d : ℝ) + 2) else 1 / ((d : ℝ) + 2)

/-- Explicit ratio-two spectrum `λ^(2)(d, k) = (2^k, 1^{d-k}) / (d + k)`. -/
noncomputable def ratioSpec (d k : ℕ) (j : Fin d) : ℝ :=
  if j.val < k then 2 / ((d : ℝ) + (k : ℝ)) else 1 / ((d : ℝ) + (k : ℝ))

/-- `firstSpec (3n)` is an ordered trace-one spectrum satisfying BOTH `L₁ ≽ 0` and `L₂ ≽ 0`,
whose `p`-th spectral moment equals `firstMoment (3n) p`! -/
theorem firstSpec_valid_and_L1_L2_psd (n : ℕ) (hn : 3 ≤ n) (p : ℝ) :
    Antitone (firstSpec (3 * n)) ∧
    (∀ j, 0 ≤ firstSpec (3 * n) j) ∧
    (∑ j : Fin (3 * n), firstSpec (3 * n) j = 1) ∧
    (L1 (boundary9 (by omega) (firstSpec (3 * n)))).PosSemidef ∧
    (L2 (boundary9 (by omega) (firstSpec (3 * n)))).PosSemidef ∧
    (∑ j : Fin (3 * n), (firstSpec (3 * n) j) ^ p = firstMoment (3 * n) p) := by
  set d : ℕ := 3 * n
  have hd : 9 ≤ d := by omega
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [firstSpec]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exfalso; have : i.val ≤ j.val := hij; omega
    · rw [div_le_div_iff₀ hd2 hd2]; linarith
    · exact le_rfl
  · intro j; dsimp only [firstSpec]; split_ifs <;> positivity
  · have hsplit : ∑ j : Fin d, firstSpec d j =
        firstSpec d ⟨0, by omega⟩ + ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, firstSpec d j :=
      (Finset.add_sum_erase Finset.univ (firstSpec d) (Finset.mem_univ _)).symm
    rw [hsplit]
    have hrest : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), firstSpec d j =
        ((d - 1 : ℕ) : ℝ) * (1 / ((d : ℝ) + 2)) := by
      have hc : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
        firstSpec d j = 1 / ((d : ℝ) + 2) := by
        intro j hj; rw [Finset.mem_erase] at hj
        dsimp only [firstSpec]; rw [ite_eq_right (fun h => hj.1 (Fin.ext h))]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, nsmul_eq_mul]
    rw [hrest, show firstSpec d ⟨0, by omega⟩ = 3 / ((d : ℝ) + 2) by simp [firstSpec],
        Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hd2.ne']; ring
  · have hb0 : boundary9 hd (firstSpec d) 0 = 3 / ((d : ℝ) + 2) := by simp [boundary9, firstSpec]
    have hb1 : ∀ r : Fin 9, r ≠ 0 → boundary9 hd (firstSpec d) r = 1 / ((d : ℝ) + 2) :=
      fun r hr => by
      fin_cases r
      · exact absurd rfl hr
      all_goals dsimp [boundary9, firstSpec]
      all_goals rw [ite_eq_right (by omega)]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [L1], fun x => ?_⟩
    have hqf : star x ⬝ᵥ (L1 (boundary9 hd (firstSpec d))).mulVec x =
        (2 / ((d : ℝ) + 2)) * ((x 0 - x 1) ^ 2 + (x 2) ^ 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L1,
        hb0, hb1 1 (by decide), hb1 2 (by decide), hb1 3 (by decide),
        hb1 4 (by decide), hb1 5 (by decide), hb1 6 (by decide), hb1 7 (by decide),
          hb1 8 (by decide)]
      ring
    rw [hqf]; positivity
  · have hb0 : boundary9 hd (firstSpec d) 0 = 3 / ((d : ℝ) + 2) := by simp [boundary9, firstSpec]
    have hb1 : ∀ r : Fin 9, r ≠ 0 → boundary9 hd (firstSpec d) r = 1 / ((d : ℝ) + 2) :=
      fun r hr => by
      fin_cases r
      · exact absurd rfl hr
      all_goals dsimp [boundary9, firstSpec]
      all_goals rw [ite_eq_right (by omega)]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [L2], fun x => ?_⟩
    have hqf : star x ⬝ᵥ (L2 (boundary9 hd (firstSpec d))).mulVec x =
        (2 / ((d : ℝ) + 2)) * ((x 0 - x 1) ^ 2 + (x 2) ^ 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L2,
        hb0, hb1 1 (by decide), hb1 2 (by decide), hb1 3 (by decide),
        hb1 4 (by decide), hb1 5 (by decide), hb1 6 (by decide), hb1 7 (by decide),
          hb1 8 (by decide)]
      ring
    rw [hqf]; positivity
  · have hsplit : ∑ j : Fin d, (firstSpec d j) ^ p =
        (firstSpec d ⟨0, by omega⟩) ^ p + ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
          (firstSpec d j) ^ p :=
      (Finset.add_sum_erase Finset.univ (fun j => (firstSpec d j) ^ p) (Finset.mem_univ _)).symm
    rw [hsplit]
    have hrest : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), (firstSpec d j) ^ p =
        ((d - 1 : ℕ) : ℝ) * (1 / ((d : ℝ) + 2)) ^ p := by
      have hc : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
        (firstSpec d j) ^ p = (1 / ((d : ℝ) + 2)) ^ p := by
        intro j hj; rw [Finset.mem_erase] at hj
        dsimp only [firstSpec]; rw [ite_eq_right (fun h => hj.1 (Fin.ext h))]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, nsmul_eq_mul]
    rw [hrest, show firstSpec d ⟨0, by omega⟩ = 3 / ((d : ℝ) + 2) by simp [firstSpec],
        Nat.cast_sub (by omega), Nat.cast_one,
        Real.div_rpow (by norm_num) hd2.le, Real.div_rpow (by norm_num) hd2.le, Real.one_rpow]
    dsimp only [firstMoment]; ring

/-- `ratioSpec (3n) k` (`3 ≤ k ≤ 3n - 6`) is an ordered trace-one spectrum satisfying BOTH
`L₁ ≽ 0` and `L₂ ≽ 0`, whose `p`-th spectral moment equals `ratioMoment (3n) k p`! -/
theorem ratioSpec_valid_and_L1_L2_psd (n k : ℕ) (hn : 3 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤
  3 * n - 6) (p : ℝ) :
    Antitone (ratioSpec (3 * n) k) ∧
    (∀ j, 0 ≤ ratioSpec (3 * n) k j) ∧
    (∑ j : Fin (3 * n), ratioSpec (3 * n) k j = 1) ∧
    (L1 (boundary9 (by omega) (ratioSpec (3 * n) k))).PosSemidef ∧
    (L2 (boundary9 (by omega) (ratioSpec (3 * n) k))).PosSemidef ∧
    (∑ j : Fin (3 * n), (ratioSpec (3 * n) k j) ^ p = ratioMoment (3 * n) k p) := by
  set d : ℕ := 3 * n
  have hd : 9 ≤ d := by omega
  have hdk : (0 : ℝ) < (d : ℝ) + (k : ℝ) := by positivity
  have hsum_fn : ∀ f : ℝ → ℝ, ∑ j : Fin d, f (ratioSpec d k j) =
      (k : ℝ) * f (2 / ((d : ℝ) + (k : ℝ))) + ((d : ℝ) - (k : ℝ)) * f (1 / ((d : ℝ) +
        (k : ℝ))) := by
    intro f
    let g : ℕ → ℝ :=
      fun u => f (if u < k then 2 / ((d : ℝ) + (k : ℝ)) else 1 / ((d : ℝ) + (k : ℝ)))
    have h0 : ∑ j : Fin d, f (ratioSpec d k j) = ∑ u ∈ Finset.range d, g u := by
      rw [← Fin.sum_univ_eq_sum_range g]; rfl
    rw [h0]
    have hsplit : ∑ u ∈ Finset.range d, g u = (∑ u ∈ Finset.range k, g u) + ∑ u ∈ Finset.Ico k d,
      g u := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit]
    have h1 : ∑ u ∈ Finset.range k, g u = (k : ℝ) * f (2 / ((d : ℝ) + (k : ℝ))) := by
      have hc : ∀ u ∈ Finset.range k, g u = f (2 / ((d : ℝ) + (k : ℝ))) := fun u hu => by
        rw [Finset.mem_range] at hu; dsimp only [g]; rw [ite_eq_left hu]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ u ∈ Finset.Ico k d, g u = ((d - k : ℕ) : ℝ) * f (1 / ((d : ℝ) + (k : ℝ))) := by
      have hc : ∀ u ∈ Finset.Ico k d, g u = f (1 / ((d : ℝ) + (k : ℝ))) := fun u hu => by
        rw [Finset.mem_Ico] at hu; dsimp only [g]; rw [ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [ratioSpec]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exfalso; have : i.val ≤ j.val := hij; omega
    · rw [div_le_div_iff₀ hdk hdk]; linarith
    · exact le_rfl
  · intro j; dsimp only [ratioSpec]; split_ifs <;> positivity
  · rw [hsum_fn (fun u => u)]; field_simp [hdk.ne']; ring
  · have hb_hi : ∀ r : Fin 9,
    r.val < 3 → boundary9 hd (ratioSpec d k) r = 2 / ((d : ℝ) + (k : ℝ)) := fun r hr => by
      fin_cases r <;> try (dsimp at hr; omega)
      all_goals (dsimp [boundary9, ratioSpec]; rw [ite_eq_left (by omega)])
    have hb_lo : ∀ r : Fin 9,
      3 ≤ r.val → boundary9 hd (ratioSpec d k) r = 1 / ((d : ℝ) + (k : ℝ)) := fun r hr => by
      fin_cases r <;> try (dsimp at hr; omega)
      all_goals (dsimp [boundary9, ratioSpec]; rw [ite_eq_right (by omega)])
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [L1], fun x => ?_⟩
    have hqf : star x ⬝ᵥ (L1 (boundary9 hd (ratioSpec d k))).mulVec x =
        (1 / ((d : ℝ) + (k : ℝ))) * ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L1,
        hb_hi 0 (by decide), hb_hi 1 (by decide), hb_hi 2 (by decide),
        hb_lo 3 (by decide), hb_lo 4 (by decide), hb_lo 5 (by decide),
        hb_lo 6 (by decide), hb_lo 7 (by decide), hb_lo 8 (by decide)]
      ring
    rw [hqf]; positivity
  · have hb_hi : ∀ r : Fin 9,
    r.val < 3 → boundary9 hd (ratioSpec d k) r = 2 / ((d : ℝ) + (k : ℝ)) := fun r hr => by
      fin_cases r <;> try (dsimp at hr; omega)
      all_goals (dsimp [boundary9, ratioSpec]; rw [ite_eq_left (by omega)])
    have hb_lo : ∀ r : Fin 9,
      3 ≤ r.val → boundary9 hd (ratioSpec d k) r = 1 / ((d : ℝ) + (k : ℝ)) := fun r hr => by
      fin_cases r <;> try (dsimp at hr; omega)
      all_goals (dsimp [boundary9, ratioSpec]; rw [ite_eq_right (by omega)])
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [L2], fun x => ?_⟩
    have hqf : star x ⬝ᵥ (L2 (boundary9 hd (ratioSpec d k))).mulVec x =
        (1 / ((d : ℝ) + (k : ℝ))) * ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L2,
        hb_hi 0 (by decide), hb_hi 1 (by decide), hb_hi 2 (by decide),
        hb_lo 3 (by decide), hb_lo 4 (by decide), hb_lo 5 (by decide),
        hb_lo 6 (by decide), hb_lo 7 (by decide), hb_lo 8 (by decide)]
      ring
    rw [hqf]; positivity
  · rw [hsum_fn (fun u => u ^ p),
        Real.div_rpow (by norm_num) hdk.le, Real.div_rpow (by norm_num) hdk.le, Real.one_rpow]
    dsimp only [ratioMoment]; ring

end APPTAllP

end

end Papers.appt_spectral_moments
