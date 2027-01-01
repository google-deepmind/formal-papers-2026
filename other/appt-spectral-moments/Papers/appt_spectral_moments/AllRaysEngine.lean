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
public import Papers.appt_spectral_moments.ConeClipFast
public import Papers.appt_spectral_moments.BernsteinCert
public import Papers.appt_spectral_moments.Order2Master
public import Mathlib.Tactic
public import Papers.appt_spectral_moments.AllRaysEngine1
public import Papers.appt_spectral_moments.AllRaysEngine2
public import Papers.appt_spectral_moments.AllRaysEngine3

/-!
# AllRaysEngine

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators

/-! #### 6. Universal Ray-Basic Checker & Group-3 Subinterval Chain Soundness -/

/-- Decidable universal basic check for any `C₆` ray: nonnegative, positive trace for all `d ≥ 9,
  3 ≤ k ≤ d - 6`,
and top eigenvalue `s_0 / T ≤ 3 / (d + 2)`. -/
def checkRayBasic (z : Z9) : Bool :=
  z.isNonneg &&
  decide (0 < z.A) &&
  decide (0 ≤ z.B) &&
  decide (0 < 9 * z.A + 3 * z.B + z.C) &&
  decide (z.s0 ≤ 3 * z.A) &&
  decide (0 ≤ (3 * z.A - z.s0) * 9 + 9 * z.B + 3 * z.C - 2 * z.s0)

theorem rayBasic_sound {z : Z9} (h : checkRayBasic z = true) {d k : ℕ}
    (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6) :
    z.isNonneg = true ∧
    0 < rayTrace z.toNatVec d k ∧
    (0 : ℝ) < (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ) ∧
    (z.s0 : ℝ) * ((d : ℝ) + 2) ≤ 3 * ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) := by
  simp only [checkRayBasic, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hz, hA⟩, hB⟩, hT9⟩, htopS⟩, htopB⟩ := h
  have hd9 : (9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hAR : (0 : ℝ) < (z.A : ℝ) := by exact_mod_cast hA
  have hBR : (0 : ℝ) ≤ (z.B : ℝ) := by exact_mod_cast hB
  have hT9R : (0 : ℝ) < 9 * (z.A : ℝ) + 3 * (z.B : ℝ) + (z.C : ℝ) := by exact_mod_cast hT9
  have hS : (z.s0 : ℝ) ≤ 3 * (z.A : ℝ) := by exact_mod_cast htopS
  have hB0 : (0 : ℝ) ≤
    (3 * (z.A : ℝ) - (z.s0 : ℝ)) * 9 + 9 * (z.B : ℝ) + 3 * (z.C : ℝ) - 2 * (z.s0 : ℝ) := by
    exact_mod_cast htopB
  have hTR : (0 : ℝ) < (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ) := by nlinarith
  have htopR : (z.s0 : ℝ) * ((d : ℝ) + 2) ≤
    3 * ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) := by nlinarith
  have htrNat : 0 < rayTrace z.toNatVec d k := by
    have hcast : (0 : ℝ) < ((rayTrace z.toNatVec d k : ℕ) : ℝ) := by
      rw [z.rayTrace_eq hz hd hk1 hk2]; exact hTR
    exact_mod_cast hcast
  exact ⟨hz, htrNat, hTR, htopR⟩

/-- For any ray with `z.c2 = 0`, `rayMoment z.toNatVec d k p` is completely independent of `k` (`3
    ≤ k ≤ d - 6`). -/
theorem rayMoment_eq_at_three_of_c2_zero {z : Z9} (hz : z.isNonneg = true) (hc2 : z.c2 = 0)
    {d k : ℕ} (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6) (p : ℝ) :
    rayMoment z.toNatVec d k p = rayMoment z.toNatVec d 3 p := by
  have hB0 : (z.B : ℝ) = 0 := by dsimp only [Z9.B]; exact_mod_cast hc2
  have htr : ((rayTrace z.toNatVec d k : ℕ) : ℝ) = ((rayTrace z.toNatVec d 3 : ℕ) : ℝ) := by
    rw [z.rayTrace_eq hz hd hk1 hk2, z.rayTrace_eq hz hd le_rfl (by omega), hB0]; ring
  have hs23 : ((raySuf z.toNatVec 2 : ℕ) : ℝ) = ((raySuf z.toNatVec 3 : ℕ) : ℝ) := by
    rw [z.raySuf_eq hz 2, z.raySuf_eq hz 3]
    simp only [Z9.sufAt, Z9.s2, hc2, zero_add]
  dsimp only [rayMoment]
  rw [htr]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_one]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_one]
  dsimp [blockMult]
  have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hdk_cast : ((d - 5 - k : ℕ) : ℝ) = (d : ℝ) - 5 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hd8_cast : ((d - 5 - 3 : ℕ) : ℝ) = (d : ℝ) - 8 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hk2_cast, hdk_cast, hd8_cast, hs23]
  norm_num; ring

/-- All-rays engine definition: `SubIntTuple`. -/
abbrev SubIntTuple := SubIntCert × BernCert × BernCert × BernCert × List (Fin 9 × BernCert)

/-- Check that a non-empty list of subinterval certificates forms a contiguous chain from `cur` to
    `targetEnd`. -/
def checkChainOpen (z : Z9) (rule : G3Rule) (L0 cS : ℕ) (pd pk : Poly2) (kScale : ℕ)
    (cur targetEnd : EndTag) : List SubIntTuple → Bool
  | [] => false
  | [(sc, ordUV, ordVA2, ordVB1, ordInact)] =>
      (sc.uTag == cur) && (sc.vTag == targetEnd) &&
      checkSubInt z rule L0 cS pd pk kScale sc ordUV ordVA2 ordVB1 ordInact
  | (sc, ordUV, ordVA2, ordVB1, ordInact) :: e2 :: rest =>
      (sc.uTag == cur) &&
      checkSubInt z rule L0 cS pd pk kScale sc ordUV ordVA2 ordVB1 ordInact &&
      checkChainOpen z rule L0 cS pd pk kScale sc.vTag targetEnd (e2 :: rest)

/-- Soundness of `checkChainOpen`: covers the entire interval `[endVal cur, endVal targetEnd]`! -/
theorem chainOpen_excessSq_le {z : Z9} (hz : z.isNonneg = true) {rule : G3Rule}
    {L0 cS : ℕ} {pd pk : Poly2} {kScale : ℕ} {cur targetEnd : EndTag}
    {subs : List SubIntTuple}
    (hok : checkChainOpen z rule L0 cS pd pk kScale cur targetEnd subs = true)
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ (L0 : ℝ) + (cS : ℝ) * s)
    {d k : ℕ} (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6)
    (hkS : 0 < kScale) (hq : 0 < rule.q)
    (hθ0 : 0 ≤ ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ)))
    (hθ1 : ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ)) ≤ 1)
    (hT : 0 < (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
    (hpd : eval2 pd s x = (d : ℝ)) (hpk : eval2 pk s x = (kScale : ℝ) * (k : ℝ)) :
    let θ := ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ))
    let kp := if rule.kpIsK then (k : ℝ) else (d : ℝ) / 3
    endVal z rule (d : ℝ) (k : ℝ) cur ≤ endVal z rule (d : ℝ) (k : ℝ) targetEnd ∧
    ∀ t : ℝ, endVal z rule (d : ℝ) (k : ℝ) cur ≤ t → t ≤ endVal z rule (d : ℝ) (k : ℝ) targetEnd →
      rayExcessSq z.toNatVec d k t ≤
        (1 - θ) * firstExcessSq d t +
          θ * (kp * (max (2 / ((d : ℝ) + kp) - t) 0) ^ 2 + ((d : ℝ) - kp) * (max (1 / ((d : ℝ) +
            kp) - t) 0) ^ 2) := by
  induction subs generalizing cur with
  | nil => simp [checkChainOpen] at hok
  | cons entry rest ih =>
    rcases entry with ⟨sc, ordUV, ordVA2, ordVB1, ordInact⟩
    cases rest with
    | nil =>
      simp only [checkChainOpen, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hu, hv⟩, hsub⟩ := hok
      have hres := subInt_excessSq_le hz hsub hs hx hxy hd hk1 hk2 hkS hq hθ0 hθ1 hT hpd hpk
      rwa [hu, hv] at hres
    | cons e2 rest2 =>
      simp only [checkChainOpen, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hu, hsub⟩, hrest⟩ := hok
      have h1 := subInt_excessSq_le hz hsub hs hx hxy hd hk1 hk2 hkS hq hθ0 hθ1 hT hpd hpk
      have h2 := ih hrest
      rw [hu] at h1
      refine ⟨h1.1.trans h2.1, fun t ht1 ht2 => ?_⟩
      by_cases htm : t ≤ endVal z rule (d : ℝ) (k : ℝ) sc.vTag
      · exact h1.2 t ht1 htm
      · push Not at htm
        exact h2.2 t htm.le ht2

/-- Transfer excess-square dominance on `[0, 3/(3n+2)]` to `rayMoment ≤ max (firstMoment)
    (ratioMoment)` for ALL real `p ≥ 2`! -/
theorem rayMoment_le_max_of_excessSq_all {z : Z9} (hz : z.isNonneg = true)
    {rule : G3Rule} {n k : ℕ} (hn : 3 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    (hT : (0 : ℝ) < (z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
    (htop : (z.s0 : ℝ) * (((3 * n : ℕ) : ℝ) + 2) ≤
      3 * ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)))
    (hθ0 : 0 ≤
      ((rule.p0 : ℝ) * ((3 * n : ℕ) : ℝ) +
      (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * ((3 * n : ℕ) : ℝ)))
    (hθ1 : ((rule.p0 : ℝ) * ((3 * n : ℕ) : ℝ) +
      (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * ((3 * n : ℕ) : ℝ)) ≤ 1)
    (hdom : ∀ t : ℝ, 0 ≤ t → t ≤ 3 / (((3 * n : ℕ) : ℝ) + 2) →
      let θ := ((rule.p0 : ℝ) * ((3 * n : ℕ) : ℝ) +
        (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * ((3 * n : ℕ) : ℝ))
      let kp := if rule.kpIsK then (k : ℝ) else ((3 * n : ℕ) : ℝ) / 3
      rayExcessSq z.toNatVec (3 * n) k t ≤
        (1 - θ) * firstExcessSq (3 * n) t +
          θ * (kp * (max (2 / (((3 * n : ℕ) : ℝ) + kp) - t) 0) ^ 2 +
            (((3 * n : ℕ) : ℝ) - kp) * (max (1 / (((3 * n : ℕ) : ℝ) + kp) - t) 0) ^ 2))
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec (3 * n) k p ≤
      max (firstMoment (3 * n) p) (ratioMoment (3 * n) (if rule.kpIsK then k else n) p) := by
  set d : ℕ := 3 * n
  have hd : 9 ≤ d := by omega
  have hdR : (9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set T : ℝ := (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)
  set kp_nat : ℕ := if rule.kpIsK then k else n
  set kp : ℝ := if rule.kpIsK then (k : ℝ) else (d : ℝ) / 3
  have hkp_cast : (kp_nat : ℝ) = kp := by
    dsimp only [kp_nat, kp, d]
    split_ifs
    · rfl
    · push_cast; ring
  have hkp_lo : (3 : ℝ) ≤ kp := by
    rw [← hkp_cast]; dsimp only [kp_nat]; split_ifs <;> exact_mod_cast (by omega)
  have hkp_hi : kp ≤ (d : ℝ) - 6 := by
    rw [← hkp_cast]; dsimp only [kp_nat, d]
    have hle : (if rule.kpIsK then k else n) + 6 ≤ 3 * n := by split_ifs <;> omega
    have hleR : ((if rule.kpIsK then k else n : ℕ) : ℝ) + 6 ≤ ((3 * n : ℕ) : ℝ) := by
      exact_mod_cast hle
    linarith
  set θ := ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ))
  let w : Fin 9 → ℝ := fun r => (blockMult d k r : ℝ)
  let x : Fin 9 → ℝ := fun r => ((raySuf z.toNatVec r : ℕ) : ℝ) / T
  let w1 : Fin 2 → ℝ := ![1, (d : ℝ) - 1]
  let x1 : Fin 2 → ℝ := ![3 / ((d : ℝ) + 2), 1 / ((d : ℝ) + 2)]
  let w2 : Fin 2 → ℝ := ![kp, (d : ℝ) - kp]
  let x2 : Fin 2 → ℝ := ![2 / ((d : ℝ) + kp), 1 / ((d : ℝ) + kp)]
  have hL : rayMoment z.toNatVec d k p = ∑ r : Fin 9, w r * (x r) ^ p := by
    dsimp only [rayMoment, w, x]; rw [z.rayTrace_eq hz hd hk1 hk2]
  have hR1 : firstMoment d p = ∑ i : Fin 2, w1 i * (x1 i) ^ p := by
    dsimp only [firstMoment]; rw [Fin.sum_univ_two]; dsimp [w1, x1]
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    rw [Real.div_rpow (by norm_num) hd2.le, Real.div_rpow (by norm_num) hd2.le,
      Real.one_rpow]; ring
  have hR2 : ratioMoment d kp_nat p = ∑ i : Fin 2, w2 i * (x2 i) ^ p := by
    dsimp only [ratioMoment]; rw [Fin.sum_univ_two]; dsimp [w2, x2]
    rw [hkp_cast]
    have hdkp : (0 : ℝ) < (d : ℝ) + kp := by linarith
    rw [Real.div_rpow (by norm_num) hdkp.le, Real.div_rpow (by norm_num) hdkp.le,
      Real.one_rpow]; ring
  rw [hL, hR1, hR2]
  have hx_bnd : ∀ r : Fin 9, 0 ≤ x r ∧ x r ≤ 3 / ((d : ℝ) + 2) := fun r => by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hT.le, ?_⟩
    dsimp only [x]; rw [z.raySuf_eq hz r, div_le_div_iff₀ hT (by positivity)]
    have hsr := z.sufAt_le_s0 hz r
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    nlinarith
  have hx1_bnd : ∀ i : Fin 2, 0 ≤ x1 i ∧ x1 i ≤ 3 / ((d : ℝ) + 2) := fun i => by
    fin_cases i <;> dsimp [x1]
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith⟩
  have hx2_bnd : ∀ i : Fin 2, 0 ≤ x2 i ∧ x2 i ≤ 3 / ((d : ℝ) + 2) := fun i => by
    fin_cases i <;> dsimp [x2]
    · exact ⟨by positivity, by rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith⟩
    · exact ⟨by positivity, by rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith⟩
  apply rpow_sum_le_max_of_excessSq_le w x w1 x1 w2 x2 (3 / ((d : ℝ) + 2)) θ
    (by positivity) hθ0 hθ1 hx_bnd hx1_bnd hx2_bnd _ p hp
  intro t ht0 hta1
  have hd_t := hdom t ht0 hta1
  have hE1 : ∑ i : Fin 2, w1 i * (max (x1 i - t) 0) ^ 2 = firstExcessSq d t := by
    rw [Fin.sum_univ_two]; dsimp [w1, x1, firstExcessSq]; ring
  have hE2 : ∑ i : Fin 2, w2 i * (max (x2 i - t) 0) ^ 2 =
      kp * (max (2 / ((d : ℝ) + kp) - t) 0) ^ 2 + ((d : ℝ) - kp) * (max (1 / ((d : ℝ) +
        kp) - t) 0) ^ 2 := by
    rw [Fin.sum_univ_two]; dsimp [w2, x2]
  have hEL : ∑ r : Fin 9, w r * (max (x r - t) 0) ^ 2 = rayExcessSq z.toNatVec d k t := by
    dsimp only [rayExcessSq, w, x]; rw [z.rayTrace_eq hz hd hk1 hk2]
  rw [hEL, hE1, hE2]
  exact hd_t

/-- Left-interval `[0, b2]` dominance directly from `g3D0Poly` Bernstein certificate! -/
theorem g3_left_excessSq_le {z : Z9} (hz : z.isNonneg = true) {rule : G3Rule}
    {L0 cS : ℕ} {pd pk : Poly2} {kScale : ℕ} {cD0 : BernCert}
    (hD0_chk : checkBernFast L0 cS (g3D0Poly z rule pd pk kScale) cD0 = true)
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ (L0 : ℝ) + (cS : ℝ) * s)
    {d k : ℕ} (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6)
    (hkS : 0 < kScale) (hq : 0 < rule.q)
    (hθ0 : 0 ≤ ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ)))
    (hθ1 : ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ)) ≤ 1)
    (hT : 0 < (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
    (hpd : eval2 pd s x = (d : ℝ)) (hpk : eval2 pk s x = (kScale : ℝ) * (k : ℝ)) :
    let θ := ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ))
    let kp := if rule.kpIsK then (k : ℝ) else (d : ℝ) / 3
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 / ((d : ℝ) + kp) →
      rayExcessSq z.toNatVec d k t ≤
        (1 - θ) * firstExcessSq d t +
          θ * (kp * (max (2 / ((d : ℝ) + kp) - t) 0) ^ 2 + ((d : ℝ) - kp) * (max (1 / ((d : ℝ) +
            kp) - t) 0) ^ 2) := by
  intro θ kp t ht0 htb2
  have hdR : (9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkp3 : (3 : ℝ) ≤ kp := by dsimp only [kp]; split_ifs <;> linarith
  have hD0 :=
    g3D0Poly_eval hkS hq (by linarith) (by linarith) hT hpd hpk
    (eval2_nonneg_of_checkBernFast hD0_chk hs hx hxy)
  set T : ℝ := (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)
  let w : Fin 9 → ℝ := fun r => (blockMult d k r : ℝ)
  let xr : Fin 9 → ℝ := fun r => ((raySuf z.toNatVec r : ℕ) : ℝ) / T
  have hsum_wx : ∑ r : Fin 9, w r * xr r = 1 := by
    have : ∀ r : Fin 9, w r * xr r = (w r * ((raySuf z.toNatVec r : ℕ) : ℝ)) / T :=
      fun r => by dsimp only [xr]; ring
    simp_rw [this, ← Finset.sum_div]
    rw [z.block_suf_sum_eq hz hd hk1 hk2, div_self hT.ne']
  have hsum_wx2 : ∑ r : Fin 9, w r * (xr r) ^ 2 ≤
      (1 - θ) * (1 * (3 / ((d : ℝ) + 2)) ^ 2 + ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2)) ^ 2) +
      θ * (kp * (2 / ((d : ℝ) + kp)) ^ 2 + ((d : ℝ) - kp) * (1 / ((d : ℝ) + kp)) ^ 2) := by
    have : ∀ r : Fin 9,
      w r * (xr r) ^ 2 = (w r * ((raySuf z.toNatVec r : ℕ) : ℝ) ^ 2) / T ^ 2 := fun r => by
      dsimp only [xr]; rw [div_pow, mul_div_assoc]
    simp_rw [this, ← Finset.sum_div]
    dsimp only [w]
    rw [z.block_suf_sq_sum_eq hz hd hk1 hk2]
    have hR1 : 1 * (3 / ((d : ℝ) + 2)) ^ 2 + ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2)) ^ 2 =
      ((d : ℝ) + 8) / ((d : ℝ) + 2) ^ 2 := by
      field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring
    have hR2 : kp * (2 / ((d : ℝ) + kp)) ^ 2 + ((d : ℝ) - kp) * (1 / ((d : ℝ) + kp)) ^ 2 =
      ((d : ℝ) + 3 * kp) / ((d : ℝ) + kp) ^ 2 := by
      field_simp [(by linarith : (d : ℝ) + kp ≠ 0)]; ring
    rw [hR1, hR2]; exact hD0
  have hleft :=
    excessSq_le_on_left w xr (d : ℝ) 1 ((d : ℝ) - 1) (3 / ((d : ℝ) + 2)) (1 / ((d : ℝ) + 2))
    kp ((d : ℝ) - kp) (2 / ((d : ℝ) + kp)) (1 / ((d : ℝ) + kp)) θ hθ0 hθ1
    (fun r => Nat.cast_nonneg _) (blockMult_sum_eq hd hk1 hk2) hsum_wx
    (by ring) (by field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring)
    (by ring) (by field_simp [(by linarith : (d : ℝ) + kp ≠ 0)]; ring)
    (by rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith)
    (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
    (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith)
    hsum_wx2 t ht0 htb2
  have hEL : ∑ r : Fin 9, w r * (max (xr r - t) 0) ^ 2 = rayExcessSq z.toNatVec d k t := by
    dsimp only [rayExcessSq, w, xr]; rw [z.rayTrace_eq hz hd hk1 hk2]
  rw [hEL] at hleft
  simpa only [firstExcessSq, one_mul] using hleft

/-- Right-interval `[a2, a1]` dominance directly from the boundary value at `t = a2`! -/
theorem g3_right_excessSq_le {z : Z9} (hz : z.isNonneg = true) {rule : G3Rule}
    {d k : ℕ} (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6)
    (hT : 0 < (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
    (htop : (z.s0 : ℝ) * ((d : ℝ) + 2) ≤
      3 * ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)))
    (hθ0 : 0 ≤ ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ)))
    (hθ1 : ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ)) ≤ 1)
    (hAtA2 :
      let θ := ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ))
      let kp := if rule.kpIsK then (k : ℝ) else (d : ℝ) / 3
      let a2 := 2 / ((d : ℝ) + kp)
      rayExcessSq z.toNatVec d k a2 ≤
        (1 - θ) * firstExcessSq d a2 +
          θ * (kp * (max (2 / ((d : ℝ) + kp) - a2) 0) ^ 2 +
            ((d : ℝ) - kp) * (max (1 / ((d : ℝ) + kp) - a2) 0) ^ 2)) :
    let θ := ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ))
    let kp := if rule.kpIsK then (k : ℝ) else (d : ℝ) / 3
    ∀ t : ℝ, 2 / ((d : ℝ) + kp) ≤ t →
      rayExcessSq z.toNatVec d k t ≤
        (1 - θ) * firstExcessSq d t +
          θ * (kp * (max (2 / ((d : ℝ) + kp) - t) 0) ^ 2 + ((d : ℝ) - kp) * (max (1 / ((d : ℝ) +
            kp) - t) 0) ^ 2) := by
  intro θ kp t ht
  have hdR : (9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkp3 : (3 : ℝ) ≤ kp := by dsimp only [kp]; split_ifs <;> linarith
  have hkp_hi : kp ≤ (d : ℝ) - 6 := by
    dsimp only [kp]; split_ifs
    · have : k + 6 ≤ d := by omega
      have h' : (k : ℝ) + 6 ≤ (d : ℝ) := by exact_mod_cast this
      linarith
    · linarith
  set a2 : ℝ := 2 / ((d : ℝ) + kp)
  set a1 : ℝ := 3 / ((d : ℝ) + 2)
  have hb1_lt_a2 : 1 / ((d : ℝ) + 2) ≤ a2 := by
    dsimp only [a2]; rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
  have hb2_lt_a2 : 1 / ((d : ℝ) + kp) ≤ a2 := by
    dsimp only [a2]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have ha2_lt_a1 : a2 < a1 := by
    dsimp only [a2, a1]; rw [div_lt_div_iff₀ (by linarith) (by positivity)]; linarith
  have hAtA2_simp : rayExcessSq z.toNatVec d k a2 ≤ (1 - θ) * (a1 - a2) ^ 2 := by
    dsimp only at hAtA2
    rw [sub_self, max_eq_right le_rfl, max_eq_right (sub_nonpos.mpr hb2_lt_a2)] at hAtA2
    dsimp only [firstExcessSq] at hAtA2
    rw [max_eq_left (sub_nonneg.mpr ha2_lt_a1.le),
      max_eq_right (sub_nonpos.mpr hb1_lt_a2)] at hAtA2
    simpa using hAtA2
  set T : ℝ := (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)
  let w : Fin 9 → ℝ := fun r => (blockMult d k r : ℝ)
  let xr : Fin 9 → ℝ := fun r => ((raySuf z.toNatVec r : ℕ) : ℝ) / T
  have hx_le : ∀ r : Fin 9, xr r ≤ a1 := fun r => by
    dsimp only [xr, a1]; rw [z.raySuf_eq hz r, div_le_div_iff₀ hT (by positivity)]
    have hsr := z.sufAt_le_s0 hz r
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    nlinarith
  have hEL : ∀ u, ∑ r : Fin 9, w r * (max (xr r - u) 0) ^ 2 = rayExcessSq z.toNatVec d k u :=
    fun u => by
    dsimp only [rayExcessSq, w, xr]; rw [z.rayTrace_eq hz hd hk1 hk2]
  have hr := excessSq_le_on_right w xr a1 a2 θ ha2_lt_a1 hθ1 (fun r => Nat.cast_nonneg _) hx_le
    (by rwa [hEL a2]) t ht
  rw [hEL t] at hr
  have hR_ge : (1 - θ) * (max (a1 - t) 0) ^ 2 ≤
      (1 - θ) * firstExcessSq d t +
        θ * (kp * (max (2 / ((d : ℝ) + kp) - t) 0) ^ 2 + ((d : ℝ) - kp) * (max (1 / ((d : ℝ) +
          kp) - t) 0) ^ 2) := by
    dsimp only [firstExcessSq, a1]
    have h1 : 0 ≤ ((d : ℝ) - 1) * (max (1 / ((d : ℝ) + 2) - t) 0) ^ 2 := by
      have : 0 ≤ (d : ℝ) - 1 := by linarith
      positivity
    have h2 : 0 ≤
      kp * (max (2 / ((d : ℝ) + kp) - t) 0) ^ 2 + ((d : ℝ) - kp) * (max (1 / ((d : ℝ) +
      kp) - t) 0) ^ 2 := by
      have : 0 ≤ (d : ℝ) - kp := by linarith
      positivity
    nlinarith
  exact hr.trans hR_ge

/-- Unified decidable Group-3 strip checker (handles chains ending at `.a2`, `.xtop`, or `.xm`
    when `c0 = c1 = 0`). -/
def checkG3Strip (z : Z9) (rule : G3Rule) (L0 cS : ℕ) (pd pk : Poly2) (kScale : ℕ)
    (cD0 : BernCert) (subs : List SubIntTuple) : Bool :=
  z.isNonneg &&
  decide (0 < rule.q) &&
  decide (rule.p0 + rule.p1 ≤ rule.q) &&
  checkBernFast L0 cS (g3D0Poly z rule pd pk kScale) cD0 &&
  (checkChainOpen z rule L0 cS pd pk kScale .b2 .a2 subs ||
   checkChainOpen z rule L0 cS pd pk kScale .b2 .xtop subs ||
   ((z.c0 == 0) && (z.c1 == 0) && checkChainOpen z rule L0 cS pd pk kScale .b2 .xm subs))

/-- Soundness of `checkG3Strip`: proves `rayMoment z (3n) k p ≤ max (firstMoment) (ratioMoment)`
    for ALL real `p ≥ 2`! -/
theorem rayMoment_le_max_of_g3Strip {z : Z9} {rule : G3Rule} {L0 cS : ℕ} {pd pk : Poly2}
  {kScale : ℕ}
    {cD0 : BernCert} {subs : List SubIntTuple}
    (hbas : checkRayBasic z = true)
    (hok : checkG3Strip z rule L0 cS pd pk kScale cD0 subs = true)
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6) (hkS : 0 < kScale)
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ (L0 : ℝ) + (cS : ℝ) * s)
    (hpd : eval2 pd s x = ((3 * n : ℕ) : ℝ)) (hpk : eval2 pk s x = (kScale : ℝ) * (k : ℝ))
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec (3 * n) k p ≤
      max (firstMoment (3 * n) p) (ratioMoment (3 * n) (if rule.kpIsK then k else n) p) := by
  have hd : 9 ≤ 3 * n := by omega
  obtain ⟨hz, _, hT, htop⟩ := rayBasic_sound hbas hd hk1 hk2
  simp only [checkG3Strip, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨_, hq⟩, hp01⟩, hD0_chk⟩, hch⟩ := hok
  have hd_pos : (0 : ℝ) < ((3 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * n)
  have hqR : (0 : ℝ) < (rule.q : ℝ) := Nat.cast_pos.mpr hq
  have hk_le_d : (k : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 3 * n)
  have hθ0 : 0 ≤
    ((rule.p0 : ℝ) * ((3 * n : ℕ) : ℝ) +
    (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * ((3 * n : ℕ) : ℝ)) := by
    positivity
  have hθ1 : ((rule.p0 : ℝ) * ((3 * n : ℕ) : ℝ) +
    (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * ((3 * n : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (mul_pos hqR hd_pos)]
    have hp01R : (rule.p0 : ℝ) + (rule.p1 : ℝ) ≤ (rule.q : ℝ) := by exact_mod_cast hp01
    nlinarith [Nat.cast_nonneg (α := ℝ) rule.p1]
  apply rayMoment_le_max_of_excessSq_all hz hn hk1 hk2 hT htop hθ0 hθ1 _ hp
  intro t ht0 _
  set kp := if rule.kpIsK then (k : ℝ) else ((3 * n : ℕ) : ℝ) / 3
  set θ := ((rule.p0 : ℝ) * ((3 * n : ℕ) : ℝ) +
    (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * ((3 * n : ℕ) : ℝ))
  by_cases htb2 : t ≤ 1 / (((3 * n : ℕ) : ℝ) + kp)
  · exact g3_left_excessSq_le hz hD0_chk hs hx hxy hd hk1 hk2 hkS hq hθ0 hθ1 hT hpd hpk t ht0 htb2
  · push Not at htb2
    -- Helper: if `t ≥ z.s0 / T`, then `rayExcessSq = 0 ≤ RHS`!
    have htop_zero : ∀ u : ℝ,
      (z.s0 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) ≤ u →
        rayExcessSq z.toNatVec (3 * n) k u ≤
          (1 - θ) * firstExcessSq (3 * n) u +
            θ * (kp * (max (2 / (((3 * n : ℕ) : ℝ) + kp) - u) 0) ^ 2 +
              (((3 * n : ℕ) : ℝ) - kp) * (max (1 / (((3 * n : ℕ) : ℝ) + kp) - u) 0) ^ 2) := by
      intro u hu
      have hzero : rayExcessSq z.toNatVec (3 * n) k u = 0 := by
        dsimp only [rayExcessSq]
        apply Finset.sum_eq_zero; intro r _
        rw [z.raySuf_eq hz r, z.rayTrace_eq hz hd hk1 hk2]
        have hsr := z.sufAt_le_s0 hz r
        have hle : (z.sufAt r : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) +
          (z.C : ℝ)) ≤ u :=
          (div_le_div_of_nonneg_right hsr hT.le).trans hu
        rw [max_eq_right (sub_nonpos.mpr hle)]; ring
      rw [hzero]
      have hdR : (9 : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast hd
      have hkp_hi : kp ≤ ((3 * n : ℕ) : ℝ) - 6 := by
        dsimp only [kp]; split_ifs
        · have : k + 6 ≤ 3 * n := by omega
          have h' : (k : ℝ) + 6 ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        · linarith
      have hkp_nn : 0 ≤ kp := by dsimp only [kp]; split_ifs <;> positivity
      have h1 : 0 ≤ firstExcessSq (3 * n) u := by
        dsimp only [firstExcessSq]
        have : 0 ≤ ((3 * n : ℕ) : ℝ) - 1 := by linarith
        positivity
      have h2 : 0 ≤ kp * (max (2 / (((3 * n : ℕ) : ℝ) + kp) - u) 0) ^ 2 +
          (((3 * n : ℕ) : ℝ) - kp) * (max (1 / (((3 * n : ℕ) : ℝ) + kp) - u) 0) ^ 2 := by
        have : 0 ≤ ((3 * n : ℕ) : ℝ) - kp := by linarith
        positivity
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) h1) (mul_nonneg hθ0 h2)
    rcases hch with (hchA2 | hchTop) | ⟨⟨hc0, hc1⟩, hchXm⟩
    · have hc := chainOpen_excessSq_le hz hchA2 hs hx hxy hd hk1 hk2 hkS hq hθ0 hθ1 hT hpd hpk
      dsimp only [endVal] at hc
      by_cases hta2 : t ≤ 2 / (((3 * n : ℕ) : ℝ) + kp)
      · exact hc.2 t htb2.le hta2
      · push Not at hta2
        exact g3_right_excessSq_le hz hd hk1 hk2 hT htop hθ0 hθ1 (hc.2 _ hc.1 le_rfl) t hta2.le
    · have hc := chainOpen_excessSq_le hz hchTop hs hx hxy hd hk1 hk2 hkS hq hθ0 hθ1 hT hpd hpk
      dsimp only [endVal] at hc
      by_cases htop_le : t ≤
        (z.s0 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
      · exact hc.2 t htb2.le htop_le
      · push Not at htop_le
        exact htop_zero t htop_le.le
    · have hc := chainOpen_excessSq_le hz hchXm hs hx hxy hd hk1 hk2 hkS hq hθ0 hθ1 hT hpd hpk
      dsimp only [endVal] at hc
      have hs2_eq_s0 : (z.s2 : ℝ) = (z.s0 : ℝ) := by
        simp only [Z9.s0, Z9.s1, hc0, hc1, zero_add]
      rw [hs2_eq_s0] at hc
      by_cases htop_le : t ≤
        (z.s0 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
      · exact hc.2 t htb2.le htop_le
      · push Not at htop_le
        exact htop_zero t htop_le.le

/-- Decidable checker for a standard `Bpos` Group-3 ray (`k ≥ k_ge` strip + all fixed `3 ≤ k <
    k_ge` univariate strips). -/
def checkG3Bpos (z : Z9) (rule : G3Rule) (kge dstart L0 : ℕ)
    (cD0 : BernCert) (subs : List SubIntTuple)
    (small : List (ℕ × ℕ × BernCert × List SubIntTuple)) : Bool :=
  decide (3 ≤ kge) &&
  decide (dstart == max 27 (kge + 6)) &&
  decide (L0 + 6 + kge == dstart) &&
  checkG3Strip z rule L0 1 (polyD dstart) (polyK kge) 1 cD0 subs &&
  (List.range (kge - 3)).all (fun j =>
    let kk := 3 + j
    match small.find? (fun e => e.1 == kk) with
    | none => false
    | some (_, dk_min, cD0_k, subs_k) =>
        decide (dk_min == max 27 (kk + 6)) &&
        checkG3Strip z rule 0 1 (polyD dk_min) (const2 (kk : ℤ)) 1 cD0_k subs_k)

theorem rayMoment_le_max_of_g3Bpos {z : Z9} {rule : G3Rule} {kge dstart L0 : ℕ}
    {cD0 : BernCert} {subs : List SubIntTuple}
    {small : List (ℕ × ℕ × BernCert × List SubIntTuple)}
    (hbas : checkRayBasic z = true)
    (hok : checkG3Bpos z rule kge dstart L0 cD0 subs small = true)
    {n k : ℕ} (hn : 9 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec (3 * n) k p ≤
      max (firstMoment (3 * n) p) (ratioMoment (3 * n) (if rule.kpIsK then k else n) p) := by
  simp only [checkG3Bpos, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hkge3, hdstart_eq⟩, hL0_eq⟩, hbig⟩, hsmall⟩ := hok
  by_cases hkg : kge ≤ k
  · have hd_ge : dstart ≤ 3 * n := by omega
    set s : ℝ := ((3 * n : ℕ) : ℝ) - (dstart : ℝ)
    set x : ℝ := (k : ℝ) - (kge : ℝ)
    have hs : 0 ≤ s := by
      dsimp only [s]; have : (dstart : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast hd_ge
      linarith
    have hx : 0 ≤ x := by
      dsimp only [x]; have : (kge : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkg
      linarith
    have hxy : x ≤ (L0 : ℝ) + (1 : ℕ) * s := by
      dsimp only [s, x]; simp only [Nat.cast_one, one_mul]
      have h1 : k + 6 ≤ 3 * n := by omega
      have h1R : (k : ℝ) + 6 ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast h1
      have h2R : (L0 : ℝ) + 6 + (kge : ℝ) = (dstart : ℝ) := by exact_mod_cast hL0_eq
      linarith
    have hpd : eval2 (polyD dstart) s x = ((3 * n : ℕ) : ℝ) := by
      rw [eval2_polyD]; dsimp only [s]; ring
    have hpk : eval2 (polyK kge) s x = ((1 : ℕ) : ℝ) * (k : ℝ) := by
      rw [eval2_polyK]; dsimp only [x]; norm_num
    exact rayMoment_le_max_of_g3Strip hbas hbig (by omega) hk1 hk2
      (by norm_num) hs hx hxy hpd hpk hp
  · push Not at hkg
    have hj_mem : k - 3 ∈ List.range (kge - 3) := by rw [List.mem_range]; omega
    have hsm := hsmall (k - 3) hj_mem
    rw [show 3 + (k - 3) = k by omega] at hsm
    cases hfind : small.find? (fun e => e.1 == k) with
    | none => rw [hfind] at hsm; simp at hsm
    | some entry =>
      rcases entry with ⟨kk, dk_min, cD0_k, subs_k⟩
      rw [hfind] at hsm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
      obtain ⟨hdk_eq, hstrip⟩ := hsm
      have hd_ge : dk_min ≤ 3 * n := by omega
      set s : ℝ := ((3 * n : ℕ) : ℝ) - (dk_min : ℝ)
      have hs : 0 ≤ s := by
        dsimp only [s]; have : (dk_min : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast hd_ge
        linarith
      have hpd : eval2 (polyD dk_min) s 0 = ((3 * n : ℕ) : ℝ) := by
        rw [eval2_polyD]; dsimp only [s]; ring
      have hpk : eval2 (const2 (k : ℤ)) s 0 = ((1 : ℕ) : ℝ) * (k : ℝ) := by
        rw [eval2_const2]; norm_num
      exact rayMoment_le_max_of_g3Strip hbas hstrip (by omega) hk1 hk2 (by norm_num) hs le_rfl
        (by simp [hs]) hpd hpk hp

/-- Decidable checker for a `B0` Group-3 ray (`z.c2 = 0`, `kpIsK = false`, univariate `d ≥ d0`). -/
def checkG3B0 (z : Z9) (rule : G3Rule) (d0 : ℕ) (cD0 : BernCert)
  (subs : List SubIntTuple) : Bool :=
  (z.c2 == 0) &&
  (rule.kpIsK == false) &&
  checkG3Strip z rule 0 1 (polyD d0) (const2 3) 1 cD0 subs

theorem rayMoment_le_max_of_g3B0 {z : Z9} {rule : G3Rule} {d0 : ℕ}
    {cD0 : BernCert} {subs : List SubIntTuple}
    (hbas : checkRayBasic z = true)
    (hok : checkG3B0 z rule d0 cD0 subs = true)
    {n k : ℕ} (hn : 9 ≤ n) (hd0 : d0 ≤ 3 * n) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec (3 * n) k p ≤ max (firstMoment (3 * n) p) (ratioMoment (3 * n) n p) := by
  simp only [checkG3B0, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hc2, hkpF⟩, hstrip⟩ := hok
  obtain ⟨hz, _, _, _⟩ := rayBasic_sound hbas (by omega) hk1 hk2
  rw [rayMoment_eq_at_three_of_c2_zero hz hc2 (by omega) hk1 hk2 p]
  set s : ℝ := ((3 * n : ℕ) : ℝ) - (d0 : ℝ)
  have hs : 0 ≤ s := by
    dsimp only [s]; have : (d0 : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast hd0
    linarith
  have hpd : eval2 (polyD d0) s 0 = ((3 * n : ℕ) : ℝ) := by rw [eval2_polyD]; dsimp only [s]; ring
  have hpk : eval2 (const2 3) s 0 = ((1 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) := by
    rw [eval2_const2]; norm_num
  have hres :=
    rayMoment_le_max_of_g3Strip hbas hstrip (by omega) le_rfl (by omega) (by norm_num) hs le_rfl
    (by simp [hs]) hpd hpk hp
  simpa [hkpF] using hres

/-- Decidable checker for a fixed-dimension `B0` strip (for Ray #108 at `d ∈ {27, 30, 33}`). -/
def checkG3B0Fixed (z : Z9) (rule : G3Rule) (dv : ℕ) (cD0 : BernCert)
  (subs : List SubIntTuple) : Bool :=
  (z.c2 == 0) &&
  (rule.kpIsK == false) &&
  checkG3Strip z rule 0 1 (const2 (dv : ℤ)) (const2 3) 1 cD0 subs

theorem rayMoment_le_max_of_g3B0Fixed {z : Z9} {rule : G3Rule} {dv : ℕ}
    {cD0 : BernCert} {subs : List SubIntTuple}
    (hbas : checkRayBasic z = true)
    (hok : checkG3B0Fixed z rule dv cD0 subs = true)
    {n k : ℕ} (hn : 9 ≤ n) (hdv : 3 * n = dv) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec (3 * n) k p ≤ max (firstMoment (3 * n) p) (ratioMoment (3 * n) n p) := by
  simp only [checkG3B0Fixed, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hc2, hkpF⟩, hstrip⟩ := hok
  obtain ⟨hz, _, _, _⟩ := rayBasic_sound hbas (by omega) hk1 hk2
  rw [rayMoment_eq_at_three_of_c2_zero hz hc2 (by omega) hk1 hk2 p]
  have hpd : eval2 (const2 (dv : ℤ)) 0 0 = ((3 * n : ℕ) : ℝ) := by
    rw [eval2_const2, ← hdv]; norm_cast
  have hpk : eval2 (const2 3) 0 0 = ((1 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) := by
    rw [eval2_const2]; norm_num
  have hres :=
    rayMoment_le_max_of_g3Strip hbas hstrip (by omega) le_rfl (by omega)
    (by norm_num) le_rfl le_rfl (by norm_num) hpd hpk hp
  simpa [hkpF] using hres

/-- Decidable checker for special Ray #70 `(0, 1, 2, 2, 0, 0, 0, 0, 4)`:
chains `[b2, xm]` on `k ≥ 10`, plus `s4sub` on `5k ≥ 3d - 20` (`kScale = 5, L0 = 44, cS = 2`),
plus small-`k` `3 ≤ k ≤ 9`! -/
def checkG3Ray70 (z : Z9) (rule : G3Rule) (cD0 : BernCert) (subs : List SubIntTuple)
    (s4sub : SubIntTuple) (small : List (ℕ × ℕ × BernCert × List SubIntTuple)) : Bool :=
  (z == ⟨0, 1, 2, 2, 0, 0, 0, 0, 4⟩) &&
  (rule.kpIsK == true) &&
  (rule.p0 == 7) && (rule.p1 == 0) && (rule.q == 10) &&
  checkBernFast 11 1 (g3D0Poly z rule (polyD 27) (polyK 10) 1) cD0 &&
  checkChainOpen z rule 11 1 (polyD 27) (polyK 10) 1 .b2 .xm subs &&
  checkSubInt z rule 44 2 (polyD 27) [[61, 1],
    [3]] 5 s4sub.1 s4sub.2.1 s4sub.2.2.1 s4sub.2.2.2.1 s4sub.2.2.2.2 &&
  (s4sub.1.uTag == .xm) && (s4sub.1.vTag == .a2) &&
  (List.range 7).all (fun j =>
    let kk := 3 + j
    match small.find? (fun e => e.1 == kk) with
    | none => false
    | some (_, dk_min, cD0_k, subs_k) =>
        decide (dk_min == max 27 (kk + 6)) &&
        checkG3Strip z rule 0 1 (polyD dk_min) (const2 (kk : ℤ)) 1 cD0_k subs_k)

private theorem ray70_tail_excessSq_le {z : Z9} (hz : z.isNonneg = true)
    (hz_eq : z = ⟨0, 1, 2, 2, 0, 0, 0, 0, 4⟩) {n k : ℕ} (hn : 9 ≤ n) (hk10 : 10 ≤ k)
    (hk2 : k ≤ 3 * n - 6) (hsplit : 5 * k < 3 * (3 * n) - 20)
    (hT : 0 < (z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
    {t : ℝ} (htxm : (z.s2 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) +
      (z.C : ℝ)) < t) :
    rayExcessSq z.toNatVec (3 * n) k t ≤
      (1 - (7 / 10 : ℝ)) * firstExcessSq (3 * n) t +
        (7 / 10 : ℝ) * ((k : ℝ) * (max (2 / (((3 * n : ℕ) : ℝ) + (k : ℝ)) - t) 0) ^ 2 +
          (((3 * n : ℕ) : ℝ) - (k : ℝ)) * (max (1 / (((3 * n : ℕ) : ℝ) + (k : ℝ)) - t) 0) ^ 2) := by
  have hd : 9 ≤ 3 * n := by omega
  have hk1 : 3 ≤ k := by omega
  have hz_vals : z.A = 6 ∧ z.B = 2 ∧ z.C = -8 ∧ z.s0 = 9 ∧ z.s1 = 9 ∧ z.s2 = 8 ∧
      z.s3 = 6 ∧ z.s4 = 4 ∧ z.s5 = 4 ∧ z.s6 = 4 ∧ z.s7 = 4 ∧ z.s8 = 4 := by
    subst hz_eq; decide
  obtain ⟨hA, hB, hC, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hz_vals
  have hT_eq : (z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ) =
      6 * ((3 * n : ℕ) : ℝ) + 2 * (k : ℝ) - 8 := by rw [hA, hB, hC]; norm_num; ring
  have hxtop_le_a2 : 9 / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) ≤
      2 / (((3 * n : ℕ) : ℝ) + (k : ℝ)) := by
    rw [div_le_div_iff₀ hT (by positivity), hT_eq]
    have h5k : (5 : ℝ) * (k : ℝ) ≤ 3 * ((3 * n : ℕ) : ℝ) - 20 := by
      have : 5 * k + 20 ≤ 3 * (3 * n) := by omega
      have h' : (5 : ℝ) * (k : ℝ) + 20 ≤ 3 * ((3 * n : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hE_le : rayExcessSq z.toNatVec (3 * n) k t ≤
      2 * (max (2 / (((3 * n : ℕ) : ℝ) + (k : ℝ)) - t) 0) ^ 2 := by
    dsimp only [rayExcessSq]
    simp_rw [z.raySuf_eq hz, z.rayTrace_eq hz hd hk1 hk2]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_one]
    dsimp [blockMult, Z9.sufAt]
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
    have hle8 : (8 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) +
      (z.C : ℝ)) ≤ t := by
      rw [hs2] at htxm; exact_mod_cast htxm.le
    have hle6 : (6 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) +
      (z.C : ℝ)) ≤ t :=
      (div_le_div_of_nonneg_right (by norm_num) hT.le).trans hle8
    have hle4 : (4 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) +
      (z.C : ℝ)) ≤ t :=
      (div_le_div_of_nonneg_right (by norm_num) hT.le).trans hle8
    have h9le : max ((9 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) +
      (z.C : ℝ)) - t) 0 ≤
        max (2 / (((3 * n : ℕ) : ℝ) + (k : ℝ)) - t) 0 :=
      max_le_max_right 0 (sub_le_sub_right hxtop_le_a2 t)
    have h9sq : (max ((9 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) +
      (z.C : ℝ)) - t) 0) ^ 2 ≤
        (max (2 / (((3 * n : ℕ) : ℝ) + (k : ℝ)) - t) 0) ^ 2 := by
      have hnn : 0 ≤
        max ((9 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) +
        (z.C : ℝ)) - t) 0 := le_max_right _ _
      nlinarith
    simp only [Int.cast_ofNat, Nat.cast_one, one_mul]
    rw [max_eq_right (sub_nonpos.mpr hle8), max_eq_right (sub_nonpos.mpr hle6),
      max_eq_right (sub_nonpos.mpr hle4)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    linarith
  have hk10R : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
  have h1 : 0 ≤ firstExcessSq (3 * n) t := by
    dsimp only [firstExcessSq]
    have : (9 : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast hd
    have : 0 ≤ ((3 * n : ℕ) : ℝ) - 1 := by linarith
    positivity
  have h2 : 0 ≤
      (((3 * n : ℕ) : ℝ) - (k : ℝ)) * (max (1 / (((3 * n : ℕ) : ℝ) + (k : ℝ)) - t) 0) ^ 2 := by
    have : (k : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 3 * n)
    have : 0 ≤ ((3 * n : ℕ) : ℝ) - (k : ℝ) := by linarith
    positivity
  have hsq_nn : 0 ≤ (max (2 / (((3 * n : ℕ) : ℝ) + (k : ℝ)) - t) 0) ^ 2 := sq_nonneg _
  have h7k : (2 : ℝ) ≤ (7 / 10 : ℝ) * (k : ℝ) := by linarith
  have hstep : 2 * (max (2 / (((3 * n : ℕ) : ℝ) + (k : ℝ)) - t) 0) ^ 2 ≤
      (7 / 10 : ℝ) * ((k : ℝ) * (max (2 / (((3 * n : ℕ) : ℝ) + (k : ℝ)) - t) 0) ^ 2) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h7k hsq_nn
  have hA : 0 ≤ (1 - (7 / 10 : ℝ)) * firstExcessSq (3 * n) t :=
    mul_nonneg (by norm_num) h1
  have hB : 0 ≤
      (7 / 10 : ℝ) * ((((3 * n : ℕ) : ℝ) - (k : ℝ)) * (max (1 / (((3 * n : ℕ) : ℝ) +
      (k : ℝ)) - t) 0) ^ 2) :=
    mul_nonneg (by norm_num) h2
  linarith [hE_le, hstep, hA, hB]

theorem rayMoment_le_max_of_g3Ray70 {z : Z9} {rule : G3Rule}
    {cD0 : BernCert} {subs : List SubIntTuple} {s4sub : SubIntTuple}
    {small : List (ℕ × ℕ × BernCert × List SubIntTuple)}
    (hbas : checkRayBasic z = true)
    (hok : checkG3Ray70 z rule cD0 subs s4sub small = true)
    {n k : ℕ} (hn : 9 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec (3 * n) k p ≤ max (firstMoment (3 * n) p) (ratioMoment (3 * n) k p) := by
  simp only [checkG3Ray70, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hz_eq, hkpT⟩, hp0⟩, hp1⟩, hq10⟩, hD0_chk⟩, hchXm⟩, hs4_chk⟩, hs4u⟩, hs4v⟩,
    hsmall⟩ := hok
  have hd : 9 ≤ 3 * n := by omega
  obtain ⟨hz, _, hT, htop⟩ := rayBasic_sound hbas hd hk1 hk2
  by_cases hk10 : 10 ≤ k
  · have hθ_eq : ((rule.p0 : ℝ) * ((3 * n : ℕ) : ℝ) +
    (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * ((3 * n : ℕ) : ℝ)) = 7 / 10 := by
      rw [hp0, hp1, hq10]
      have hdpos : (0 : ℝ) < ((3 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * n)
      push_cast; field_simp [hdpos.ne']; ring
    have hθ0 : 0 ≤
      ((rule.p0 : ℝ) * ((3 * n : ℕ) : ℝ) +
      (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * ((3 * n : ℕ) : ℝ)) := by
      rw [hθ_eq]; norm_num
    have hθ1 : ((rule.p0 : ℝ) * ((3 * n : ℕ) : ℝ) +
      (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * ((3 * n : ℕ) : ℝ)) ≤ 1 := by
      rw [hθ_eq]; norm_num
    suffices hmain : rayMoment z.toNatVec (3 * n) k p ≤
        max (firstMoment (3 * n) p) (ratioMoment (3 * n) (if rule.kpIsK then k else n) p) by
      simpa [hkpT] using hmain
    apply rayMoment_le_max_of_excessSq_all hz (rule :=
      rule) (by omega) hk1 hk2 hT htop hθ0 hθ1 _ hp
    intro t ht0 _
    set s : ℝ := ((3 * n : ℕ) : ℝ) - 27
    set x : ℝ := (k : ℝ) - 10
    have hs : 0 ≤ s := by
      dsimp only [s]
      have : (27 : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 27 ≤ 3 * n)
      linarith
    have hx : 0 ≤ x := by
      dsimp only [x]
      have : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
      linarith
    have hxy : x ≤ (11 : ℝ) + (1 : ℕ) * s := by
      dsimp only [s, x]; simp only [Nat.cast_one, one_mul]
      have : k + 6 ≤ 3 * n := by omega
      have h' : (k : ℝ) + 6 ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hpd : eval2 (polyD 27) s x = ((3 * n : ℕ) : ℝ) := by
      rw [eval2_polyD]; dsimp only [s]; ring
    have hpk : eval2 (polyK 10) s x = ((1 : ℕ) : ℝ) * (k : ℝ) := by
      rw [eval2_polyK]; dsimp only [x]; norm_num
    have hq_pos : 0 < rule.q := by omega
    by_cases htb2 : t ≤
      1 / (((3 * n : ℕ) : ℝ) + if rule.kpIsK then (k : ℝ) else ((3 * n : ℕ) : ℝ) / 3)
    · exact g3_left_excessSq_le hz hD0_chk hs hx hxy hd hk1 hk2
        (by norm_num) hq_pos hθ0 hθ1 hT hpd hpk t ht0 htb2
    · push Not at htb2
      have hcx :=
        chainOpen_excessSq_le hz hchXm hs hx hxy hd hk1 hk2
          (by norm_num) hq_pos hθ0 hθ1 hT hpd hpk
      dsimp only [endVal] at hcx
      by_cases htxm : t ≤
        (z.s2 : ℝ) / ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
      · exact hcx.2 t htb2.le htxm
      · push Not at htxm
        by_cases hsplit : 5 * k < 3 * (3 * n) - 20
        · -- Subcase `5*k < 3*d - 20`: `xtop = 9/T ≤ 2/(d+k) = a2`.
          simp only [hkpT, ↓reduceIte, hθ_eq]
          exact ray70_tail_excessSq_le hz hz_eq hn hk10 hk2 hsplit hT htxm
        · -- Subcase `5*k ≥ 3*d - 20`: use `s4sub` on `(s, x2)` (`kScale = 5, L0 = 44, cS = 2`).
          push Not at hsplit
          set x2 : ℝ := 5 * (k : ℝ) - 3 * ((3 * n : ℕ) : ℝ) + 20
          have hx2 : 0 ≤ x2 := by
            dsimp only [x2]
            have : 3 * (3 * n) ≤ 5 * k + 20 := by omega
            have h' : 3 * ((3 * n : ℕ) : ℝ) ≤ 5 * (k : ℝ) + 20 := by exact_mod_cast this
            linarith
          have hx2y : x2 ≤ (44 : ℝ) + (2 : ℕ) * s := by
            dsimp only [x2, s]; simp only [Nat.cast_ofNat]
            have : k + 6 ≤ 3 * n := by omega
            have h' : (k : ℝ) + 6 ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hpd2 : eval2 (polyD 27) s x2 = ((3 * n : ℕ) : ℝ) := by
            rw [eval2_polyD]; dsimp only [s]; ring
          have hpk2 : eval2 ([[61, 1], [3]] : Poly2) s x2 = ((5 : ℕ) : ℝ) * (k : ℝ) := by
            simp only [eval2, eval1, Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat]
            dsimp only [s, x2]; ring
          have hs4 :=
            subInt_excessSq_le hz hs4_chk hs hx2 hx2y hd hk1 hk2
              (by norm_num) hq_pos hθ0 hθ1 hT hpd2 hpk2
          rw [hs4u, hs4v] at hs4; dsimp only [endVal] at hs4
          by_cases hta2 : t ≤
            2 / (((3 * n : ℕ) : ℝ) + if rule.kpIsK then (k : ℝ) else ((3 * n : ℕ) : ℝ) / 3)
          · exact hs4.2 t htxm.le hta2
          · push Not at hta2
            exact g3_right_excessSq_le hz hd hk1 hk2 hT htop hθ0 hθ1
              (hs4.2 _ hs4.1 le_rfl) t hta2.le
  · push Not at hk10
    have hj_mem : k - 3 ∈ List.range 7 := by rw [List.mem_range]; omega
    have hsm := hsmall (k - 3) hj_mem
    rw [show 3 + (k - 3) = k by omega] at hsm
    cases hfind : small.find? (fun e => e.1 == k) with
    | none => rw [hfind] at hsm; simp at hsm
    | some entry =>
      rcases entry with ⟨kk, dk_min, cD0_k, subs_k⟩
      rw [hfind] at hsm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
      obtain ⟨hdk_eq, hstrip⟩ := hsm
      have hd_ge : dk_min ≤ 3 * n := by omega
      set s : ℝ := ((3 * n : ℕ) : ℝ) - (dk_min : ℝ)
      have hs : 0 ≤ s := by
        dsimp only [s]; have : (dk_min : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast hd_ge
        linarith
      have hpd : eval2 (polyD dk_min) s 0 = ((3 * n : ℕ) : ℝ) := by
        rw [eval2_polyD]; dsimp only [s]; ring
      have hpk : eval2 (const2 (k : ℤ)) s 0 = ((1 : ℕ) : ℝ) * (k : ℝ) := by
        rw [eval2_const2]; norm_num
      have hres :=
        rayMoment_le_max_of_g3Strip hbas hstrip (by omega) hk1 hk2 (by norm_num) hs le_rfl
        (by simp [hs]) hpd hpk hp
      simpa [hkpT] using hres

end APPTAllP

end

end Papers.appt_spectral_moments
