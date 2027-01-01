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

/-!
# AllRaysEngine2

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators

/-! #### 4. Generic Order-2 Excess-Square Subinterval Chain Engine (Group 3, ALL 27 Rays!) -/

/-- Exact rational rule `(kp_is_k, p0, p1, q)` for `θ = (p0*d + p1*k) / (q*d)`. -/
structure G3Rule where
  /-- Field `kpIsK`. -/
  kpIsK : Bool
  /-- Field `p0`. -/
  p0 : ℕ
  /-- Field `p1`. -/
  p1 : ℕ
  /-- Field `q`. -/
  q : ℕ
  deriving Repr

/-- Symbolic endpoint tag on `[b2, a2]`. -/
inductive EndTag where
  | b2 | b1 | a2 | xb | xm | xtop | midB1A2
  deriving DecidableEq, Repr

/-- Symbolic numerator & denominator `(uN, uD)` of an endpoint in `ℤ[s, x]`,
parametrized by `pd` (representing `d`), `pk` (representing `k`, or `5*k` scaled by `kScale`!). -/
def endFrac (z : Z9) (rule : G3Rule) (pd pk : Poly2) (kScale : ℕ) : EndTag → Poly2 × Poly2
  | .b2 =>
    if rule.kpIsK then (const2 (kScale : ℤ), add2 (scale2 (kScale : ℤ) pd) pk)
    else (const2 3, scale2 4 pd)
  | .b1 => (const2 1, add2 pd (const2 2))
  | .a2 =>
    if rule.kpIsK then (const2 (2 * (kScale : ℤ)), add2 (scale2 (kScale : ℤ) pd) pk)
    else (const2 3, scale2 2 pd)
  | .xb => (const2 ((kScale : ℤ) * z.s3),
    add2 (add2 (scale2 ((kScale : ℤ) * z.A) pd) (scale2 z.B pk)) (const2 ((kScale : ℤ) * z.C)))
  | .xm => (const2 ((kScale : ℤ) * z.s2),
    add2 (add2 (scale2 ((kScale : ℤ) * z.A) pd) (scale2 z.B pk)) (const2 ((kScale : ℤ) * z.C)))
  | .xtop => (const2 ((kScale : ℤ) * z.s0),
    add2 (add2 (scale2 ((kScale : ℤ) * z.A) pd) (scale2 z.B pk)) (const2 ((kScale : ℤ) * z.C)))
  | .midB1A2 =>
    -- `(1/(d+2) + 3/(2d)) / 2 = (5d + 6) / (4d(d+2))` (used when `kpIsK = false`)
    (add2 (scale2 5 pd) (const2 6), mul2 (scale2 4 pd) (add2 pd (const2 2)))

/-- Real value of `EndTag` for concrete `d, k : ℝ` (`kp = if kpIsK then k else d / 3`). -/
noncomputable def endVal (z : Z9) (rule : G3Rule) (d k : ℝ) : EndTag → ℝ
  | .b2 => 1 / (d + if rule.kpIsK then k else d / 3)
  | .b1 => 1 / (d + 2)
  | .a2 => 2 / (d + if rule.kpIsK then k else d / 3)
  | .xb => (z.s3 : ℝ) / ((z.A : ℝ) * d + (z.B : ℝ) * k + (z.C : ℝ))
  | .xm => (z.s2 : ℝ) / ((z.A : ℝ) * d + (z.B : ℝ) * k + (z.C : ℝ))
  | .xtop => (z.s0 : ℝ) / ((z.A : ℝ) * d + (z.B : ℝ) * k + (z.C : ℝ))
  | .midB1A2 => (1 / (d + 2) + 3 / (2 * d)) / 2

theorem endFrac_eval {z : Z9} {rule : G3Rule} {pd pk : Poly2} {kScale : ℕ} {s x d k : ℝ}
    (hkS : 0 < kScale) (hd : 0 < d) (hk : 0 < k)
    (hT : 0 < (z.A : ℝ) * d + (z.B : ℝ) * k + (z.C : ℝ))
    (hpd : eval2 pd s x = d) (hpk : eval2 pk s x = (kScale : ℝ) * k) (tag : EndTag) :
    0 < eval2 (endFrac z rule pd pk kScale tag).2 s x ∧
    eval2 (endFrac z rule pd pk kScale tag).1 s x / eval2
      (endFrac z rule pd pk kScale tag).2 s x =
      endVal z rule d k tag := by
  have hkSR : (0 : ℝ) < (kScale : ℝ) := Nat.cast_pos.mpr hkS
  cases tag <;> simp only [endFrac, endVal]
  · cases rule.kpIsK <;> simp only [Bool.false_eq_true, ↓reduceIte, eval2_const2, eval2_add,
      eval2_scale, hpd, hpk, Int.cast_natCast, Int.cast_ofNat]
    · refine ⟨by positivity, ?_⟩; field_simp [hd.ne']; ring
    · refine ⟨by nlinarith, ?_⟩; field_simp [hkSR.ne', (by linarith : d + k ≠ 0)]
  · simp only [eval2_const2, eval2_add, hpd, Int.cast_one, Int.cast_ofNat]
    exact ⟨by linarith, by simp⟩
  · cases rule.kpIsK <;> simp only [Bool.false_eq_true, ↓reduceIte, eval2_const2, eval2_add,
      eval2_scale, hpd, hpk, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    · refine ⟨by positivity, ?_⟩; field_simp [hd.ne']; ring
    · refine ⟨by nlinarith, ?_⟩; field_simp [hkSR.ne', (by linarith : d + k ≠ 0)]
  · simp only [eval2_const2, eval2_add, eval2_scale, hpd, hpk, Int.cast_mul, Int.cast_natCast]
    refine ⟨by nlinarith, ?_⟩
    have hden : (kScale : ℝ) * (z.A : ℝ) * d + (z.B : ℝ) * ((kScale : ℝ) * k) +
      (kScale : ℝ) * (z.C : ℝ) =
        (kScale : ℝ) * ((z.A : ℝ) * d + (z.B : ℝ) * k + (z.C : ℝ)) := by ring
    rw [hden]; field_simp [hkSR.ne', hT.ne']
  · simp only [eval2_const2, eval2_add, eval2_scale, hpd, hpk, Int.cast_mul, Int.cast_natCast]
    refine ⟨by nlinarith, ?_⟩
    have hden : (kScale : ℝ) * (z.A : ℝ) * d + (z.B : ℝ) * ((kScale : ℝ) * k) +
      (kScale : ℝ) * (z.C : ℝ) =
        (kScale : ℝ) * ((z.A : ℝ) * d + (z.B : ℝ) * k + (z.C : ℝ)) := by ring
    rw [hden]; field_simp [hkSR.ne', hT.ne']
  · simp only [eval2_const2, eval2_add, eval2_scale, hpd, hpk, Int.cast_mul, Int.cast_natCast]
    refine ⟨by nlinarith, ?_⟩
    have hden : (kScale : ℝ) * (z.A : ℝ) * d + (z.B : ℝ) * ((kScale : ℝ) * k) +
      (kScale : ℝ) * (z.C : ℝ) =
        (kScale : ℝ) * ((z.A : ℝ) * d + (z.B : ℝ) * k + (z.C : ℝ)) := by ring
    rw [hden]; field_simp [hkSR.ne', hT.ne']
  · simp only [eval2_add, eval2_mul, eval2_scale, eval2_const2, hpd, Int.cast_ofNat]
    refine ⟨by positivity, ?_⟩
    field_simp [hd.ne', (by linarith : d + 2 ≠ 0)]; ring

/-- Exact `Poly2` cleared numerator of `D(0) = (1-θ) A_2(d) + θ F_2(d, k') - m_2(z)`. -/
def g3D0Poly (z : Z9) (rule : G3Rule) (pd pk : Poly2) (kScale : ℕ) : Poly2 :=
  let ks : ℤ := (kScale : ℤ)
  let pD1 := add2 pd (const2 2)
  let pD1sq := mul2 pD1 pD1
  let pT := add2 (add2 (scale2 (ks * z.A) pd) (scale2 z.B pk)) (const2 (ks * z.C))
  let pTsq := mul2 pT pT
  let pN2 := add2 (add2 (scale2 (ks * z.a2) pd) (scale2 z.b2 pk)) (const2 (ks * z.c2c))
  let pQ := scale2 (ks * (rule.q : ℤ)) pd
  let pTh := add2 (scale2 (ks * (rule.p0 : ℤ)) pd) (scale2 (rule.p1 : ℤ) pk)
  let pOmTh := sub2 pQ pTh
  let pD8 := add2 pd (const2 8)
  -- `F_2(d, k')`: if `kpIsK`, `(ks*d + 3*pk) * ks / (ks*d + pk)^2`; else `9 / (8*d)`!
  let (pF2N, pF2D) :=
    if rule.kpIsK then
      let pDK := add2 (scale2 ks pd) pk
      (scale2 ks (add2 (scale2 ks pd) (scale2 3 pk)), mul2 pDK pDK)
    else
      (const2 9, scale2 8 pd)
  -- Common denominator: `pQ * pD1sq * pF2D * pTsq` (`> 0`)!
  let term1 := mul2 pOmTh (mul2 pD8 (mul2 pF2D pTsq))
  let term2 := mul2 pTh (mul2 pF2N (mul2 pD1sq pTsq))
  let term3 := mul2 pQ (mul2 (scale2 ks pN2) (mul2 pD1sq pF2D))
  sub2 (add2 term1 term2) term3

theorem g3D0Poly_eval {z : Z9} {rule : G3Rule} {pd pk : Poly2} {kScale : ℕ} {s x d k : ℝ}
    (hkS : 0 < kScale) (hq : 0 < rule.q) (hd : 0 < d) (hk : 0 < k)
    (hT : 0 < (z.A : ℝ) * d + (z.B : ℝ) * k + (z.C : ℝ))
    (hpd : eval2 pd s x = d) (hpk : eval2 pk s x = (kScale : ℝ) * k)
    (hge : 0 ≤ eval2 (g3D0Poly z rule pd pk kScale) s x) :
    let θ := ((rule.p0 : ℝ) * d + (rule.p1 : ℝ) * k) / ((rule.q : ℝ) * d)
    let kp := if rule.kpIsK then k else d / 3
    ((z.a2 : ℝ) * d + (z.b2 : ℝ) * k + (z.c2c : ℝ)) / ((z.A : ℝ) * d + (z.B : ℝ) * k +
      (z.C : ℝ)) ^ 2 ≤
      (1 - θ) * ((d + 8) / (d + 2) ^ 2) + θ * ((d + 3 * kp) / (d + kp) ^ 2) := by
  intro θ kp
  have hkSR : (0 : ℝ) < (kScale : ℝ) := Nat.cast_pos.mpr hkS
  have hqR : (0 : ℝ) < (rule.q : ℝ) := Nat.cast_pos.mpr hq
  have hdk : 0 < d + k := by linarith
  have hd2 : 0 < d + 2 := by linarith
  set T := (z.A : ℝ) * d + (z.B : ℝ) * k + (z.C : ℝ)
  set N2 := (z.a2 : ℝ) * d + (z.b2 : ℝ) * k + (z.c2c : ℝ)
  set ksR : ℝ := (kScale : ℝ)
  have hev_D1 : eval2 (add2 pd (const2 2)) s x = d + 2 := by simp [eval2_add, eval2_const2, hpd]
  have hev_D8 : eval2 (add2 pd (const2 8)) s x = d + 8 := by simp [eval2_add, eval2_const2, hpd]
  have hev_T : eval2 (add2 (add2 (scale2 ((kScale : ℤ) *
    z.A) pd) (scale2 z.B pk)) (const2 ((kScale : ℤ) * z.C))) s x = ksR * T := by
    simp only [eval2_add, eval2_scale, eval2_const2, hpd, hpk, Int.cast_mul,
      Int.cast_natCast]; dsimp only [ksR, T]; ring
  have hev_N2 : eval2 (add2 (add2 (scale2 ((kScale : ℤ) *
    z.a2) pd) (scale2 z.b2 pk)) (const2 ((kScale : ℤ) * z.c2c))) s x = ksR * N2 := by
    simp only [eval2_add, eval2_scale, eval2_const2, hpd, hpk, Int.cast_mul,
      Int.cast_natCast]; dsimp only [ksR, N2]; ring
  have hev_Q : eval2 (scale2 ((kScale : ℤ) * (rule.q : ℤ)) pd) s x =
    ksR * ((rule.q : ℝ) * d) := by
    simp only [eval2_scale, hpd, Int.cast_mul, Int.cast_natCast]; dsimp only [ksR]; ring
  have hev_Th : eval2 (add2 (scale2 ((kScale : ℤ) *
    (rule.p0 : ℤ)) pd) (scale2 (rule.p1 : ℤ) pk)) s x =
    ksR * ((rule.p0 : ℝ) * d + (rule.p1 : ℝ) * k) := by
    simp only [eval2_add, eval2_scale, hpd, hpk, Int.cast_mul,
      Int.cast_natCast]; dsimp only [ksR]; ring
  dsimp only [g3D0Poly] at hge
  cases hkp : rule.kpIsK
  · rw [hkp] at hge; simp only [Bool.false_eq_true, ↓reduceIte] at hge
    simp only [eval2_sub, eval2_add, eval2_mul, eval2_scale, eval2_const2,
      hev_D1, hev_D8, hev_T, hev_N2, hev_Q, hev_Th, hpd, Int.cast_natCast, Int.cast_ofNat] at hge
    have hF2 : (d + 3 * (d / 3)) / (d + d / 3) ^ 2 = 9 / (8 * d) := by field_simp [hd.ne']; ring
    have hkp_eq : kp = d / 3 := by simp [kp, hkp]
    rw [hkp_eq, hF2]
    have hden : 0 < ksR ^ 3 * ((rule.q : ℝ) * d) * (d + 2) ^ 2 * (8 * d) * T ^ 2 := by positivity
    have hdiff : ((1 - θ) * ((d + 8) / (d + 2) ^ 2) + θ * (9 / (8 * d)) - N2 / T ^ 2) *
        (ksR ^ 3 * ((rule.q : ℝ) * d) * (d + 2) ^ 2 * (8 * d) * T ^ 2) =
        (ksR * ((rule.q : ℝ) * d) - ksR * ((rule.p0 : ℝ) * d + (rule.p1 : ℝ) * k)) *
          ((d + 8) * (8 * d * (ksR * T * (ksR * T)))) +
        ksR * ((rule.p0 : ℝ) * d + (rule.p1 : ℝ) * k) *
          (9 * ((d + 2) * (d + 2) * (ksR * T * (ksR * T)))) -
        ksR * ((rule.q : ℝ) * d) * (ksR * (ksR * N2) * ((d + 2) * (d + 2) * (8 * d))) := by
      dsimp only [θ, ksR]; field_simp [hqR.ne', hd.ne', hd2.ne', hT.ne']
    have hnonneg := nonneg_of_mul_nonneg_left (hdiff.symm ▸ hge) hden
    linarith
  · rw [hkp] at hge; simp only [↓reduceIte] at hge
    have hev_DK : eval2 (add2 (scale2 (kScale : ℤ) pd) pk) s x = ksR * (d + k) := by
      simp only [eval2_add, eval2_scale, hpd, hpk, Int.cast_natCast]; dsimp only [ksR]; ring
    have hev_D3K : eval2 (add2 (scale2 (kScale : ℤ) pd) (scale2 3 pk)) s x =
      ksR * (d + 3 * k) := by
      simp only [eval2_add, eval2_scale, hpd, hpk, Int.cast_natCast,
        Int.cast_ofNat]; dsimp only [ksR]; ring
    simp only [eval2_sub, eval2_add, eval2_mul, eval2_scale,
      hev_D1, hev_D8, hev_T, hev_N2, hev_Q, hev_Th, hev_DK, hev_D3K, Int.cast_natCast] at hge
    have hkp_eq : kp = k := by simp [kp, hkp]
    rw [hkp_eq]
    have hden : 0 < ksR ^ 5 * ((rule.q : ℝ) * d) * (d + 2) ^ 2 * (d + k) ^ 2 * T ^ 2 := by
      positivity
    have hdiff : ((1 - θ) * ((d + 8) / (d + 2) ^ 2) + θ * ((d + 3 * k) / (d +
      k) ^ 2) - N2 / T ^ 2) *
        (ksR ^ 5 * ((rule.q : ℝ) * d) * (d + 2) ^ 2 * (d + k) ^ 2 * T ^ 2) =
        (ksR * ((rule.q : ℝ) * d) - ksR * ((rule.p0 : ℝ) * d + (rule.p1 : ℝ) * k)) *
          ((d + 8) * (ksR * (d + k) * (ksR * (d + k)) * (ksR * T * (ksR * T)))) +
        ksR * ((rule.p0 : ℝ) * d + (rule.p1 : ℝ) * k) *
          (ksR * (ksR * (d + 3 * k)) * ((d + 2) * (d + 2) * (ksR * T * (ksR * T)))) -
        ksR * ((rule.q : ℝ) * d) * (ksR * (ksR * N2) * ((d + 2) * (d + 2) * (ksR * (d +
          k) * (ksR * (d + k))))) := by
      dsimp only [θ, ksR]; field_simp [hqR.ne', hd.ne', hd2.ne', hdk.ne', hT.ne']
    have hnonneg := nonneg_of_mul_nonneg_left (hdiff.symm ▸ hge) hden
    linarith

/-- Active ray block mask (9 booleans corresponding to blocks `0..8`) for a subinterval `[u, v]`. -/
def maskAt (mask : ℕ) (r : Fin 9) : Bool := (mask >>> r.val) &&& 1 == 1

/-- Block multiplicity polynomial `kScale * m_r(d, k)` for Group-3 quadratics. -/
def g3MPoly (pd pk : Poly2) (kScale : ℕ) (r : Fin 9) : Poly2 :=
  let ks : ℤ := (kScale : ℤ)
  if r.val = 2 then sub2 pk (const2 (2 * ks))
  else if r.val = 3 then sub2 (sub2 (scale2 ks pd) (const2 (5 * ks))) pk
  else const2 ks

/-- Compute cleared `Poly2` triple `(P2n, P1n, P0n)` and scaling factor `M = D1 * D2N * T` for
the quadratic `Q(t) = (1-θ)(a1-t)^2 + [useB1]*(1-θ)(d-1)(b1-t)^2 + θ k'(a2-t)^2 - ∑_{r ∈ mask} m_r
(s_r/T - t)^2`!
Specifically, with `kpD = if kpIsK then 1 else 3`, `Qθ = ks * q * d`, `M = D1 * D2N * T`:
  `P2 = P2n / (kpD * Qθ * ks)`
  `P1 = P1n / (Qθ * M)`  (note factor `ks` absorbed into `T` and `D2N`!)
  `P0 = P0n / (Qθ * M^2)` (exact rational representation!). -/
def g3QuadPolys (z : Z9) (rule : G3Rule) (useB1 : Bool) (mask : ℕ) (pd pk : Poly2) (kScale : ℕ) :
    Poly2 × Poly2 × Poly2 × Poly2 × ℤ :=
  let ks : ℤ := (kScale : ℤ)
  let pD1 := add2 pd (const2 2)
  let pT := add2 (add2 (scale2 (ks * z.A) pd) (scale2 z.B pk)) (const2 (ks * z.C))
  let pQ := scale2 (ks * (rule.q : ℤ)) pd
  let pTh := add2 (scale2 (ks * (rule.p0 : ℤ)) pd) (scale2 (rule.p1 : ℤ) pk)
  let pOmTh := sub2 pQ pTh
  -- `kp = kpN / (ks * kpD)`, `D2 = D2N / (ks * kpD)` where:
  -- if `kpIsK`: `kpN = pk`, `kpD = 1`, `D2N = ks * pd + pk`, `a2 = 2 * ks / D2N`
  -- else: `kpN = ks * pd`, `kpD = 3`, `D2N = 4 * ks * pd`, `a2 = 6 * ks / D2N`
  -- Wait: unify `a2 = (2 * ks * kpD) / D2N`, `kp = kpN / (ks * kpD)`!
  -- Check `kp * a2 = (kpN / (ks * kpD)) * (2 * ks * kpD / D2N) = 2 * kpN / D2N`!
  -- Check `kp * a2^2 = 4 * ks * kpD * kpN / D2N^2`!
  let kpD : ℤ := if rule.kpIsK then 1 else 3
  let pKpN := if rule.kpIsK then pk else scale2 ks pd
  let pD2N := if rule.kpIsK then add2 (scale2 ks pd) pk else scale2 (4 * ks) pd
  let pM := mul2 pD1 (mul2 pD2N pT)
  let sumW :=
    (List.finRange 9).foldl (fun acc r => if maskAt mask r then add2 acc
    (g3MPoly pd pk kScale r) else acc) []
  let sumWS :=
    (List.finRange 9).foldl (fun acc r => if maskAt mask r then add2 acc (scale2 (ks *
    z.sufAt r) (g3MPoly pd pk kScale r)) else acc) []
  let sumWS2 :=
    (List.finRange 9).foldl (fun acc r => if maskAt mask r then add2 acc (scale2 (ks * ks *
    z.sufAt r * z.sufAt r) (g3MPoly pd pk kScale r)) else acc) []
  -- `P2 = ((1-θ)*(1 + [useB1]*(d-1)) + θ*kp - ∑ m_r)`
  -- Clear by `ks * kpD * pQ`:
  let ref1W := if useB1 then pd else const2 1
  let pP2 :=
    sub2 (add2 (scale2 (ks * kpD) (mul2 pOmTh ref1W)) (mul2 pTh pKpN)) (scale2 kpD (mul2 pQ sumW))
  -- `P1 = -2 * ((1-θ)*(3/D1 + [useB1]*(d-1)/D1) + θ*(2*kpN/D2N) - sumWS / (ks * T))`
  -- Note `sumWS / (ks * T)` already has `ks * m_r * ks * s_r / (ks * (ks * T_true)) = m_r * s_r /
  -- T_true`!
  -- Clear by `ks * pQ * pM` (wait: `D1, D2N, T` are factors of `pM`!):
  let ref1WS := if useB1 then add2 pd (const2 2) else const2 3
  let pP1_half := sub2
    (add2 (scale2 ks (mul2 pOmTh (mul2 ref1WS (mul2 pD2N pT))))
          (scale2 (2 * ks) (mul2 pTh (mul2 pKpN (mul2 pD1 pT)))))
    (mul2 pQ (mul2 sumWS (mul2 pD1 pD2N)))
  let pP1 := scale2 (-2) pP1_half
  -- `P0 = (1-θ)*(9/D1^2 + [useB1]*(d-1)/D1^2) + θ*(4*ks*kpD*kpN / D2N^2) - sumWS2 / (ks * T^2)`
  -- Clear by `ks * pQ * pM^2`:
  let ref1WS2 := if useB1 then add2 pd (const2 8) else const2 9
  let pD1sq := mul2 pD1 pD1
  let pD2Nsq := mul2 pD2N pD2N
  let pTsq := mul2 pT pT
  let pP0 := sub2
    (add2 (scale2 ks (mul2 pOmTh (mul2 ref1WS2 (mul2 pD2Nsq pTsq))))
          (scale2 (4 * ks * ks * kpD) (mul2 pTh (mul2 pKpN (mul2 pD1sq pTsq)))))
    (mul2 pQ (mul2 sumWS2 (mul2 pD1sq pD2Nsq)))
  (pP2, pP1, pP0, pM, kpD)

/-- Evaluate `Q(u)` numerator cleared by `ks * kpD * pQ * pM^2 * uD^2`:
`Qu_num = pP2 * pM^2 * uN^2 + kpD * pP1 * pM * uN * uD + kpD * pP0 * uD^2`. -/
def quadAtFrac (pP2 pP1 pP0 pM : Poly2) (kpD : ℤ) (uN uD : Poly2) : Poly2 :=
  let t2 := mul2 pP2 (mul2 (mul2 pM pM) (mul2 uN uN))
  let t1 := scale2 kpD (mul2 pP1 (mul2 pM (mul2 uN uD)))
  let t0 := scale2 kpD (mul2 pP0 (mul2 uD uD))
  add2 (add2 t2 t1) t0

/-- Evaluate `Bmid =
  2*Q(u) + (v - u)*(2*P2*u + P1)` numerator cleared by `ks * kpD * pQ * pM^2 * uD^2 * vD`:
`Bmid_num = 2 * Qu_num * vD + (vN * uD - uN * vD) * (2 * pP2 * pM^2 * uN + kpD * pP1 * pM * uD)`. -/
def quadBmidFrac (pP2 pP1 pP0 pM : Poly2) (kpD : ℤ) (uN uD vN vD : Poly2) : Poly2 :=
  let pQu := quadAtFrac pP2 pP1 pP0 pM kpD uN uD
  let diff := sub2 (mul2 vN uD) (mul2 uN vD)
  let derivU :=
    add2 (scale2 2 (mul2 pP2 (mul2 (mul2 pM pM) uN))) (scale2 kpD (mul2 pP1 (mul2 pM uD)))
  add2 (scale2 2 (mul2 pQu vD)) (mul2 diff derivU)

/-- Exact real bridge for `g3QuadPolys`: links `pP2, pP1, pP0` to the true quadratic coefficients
of `Q(t) = (1-θ)(a1-t)^2 + [useB1]*(1-θ)(d-1)(b1-t)^2 + θ k'(a2-t)^2 - ∑_{r ∈ mask} m_r (s_r/T -
t)^2`! -/
theorem g3QuadPolys_eval {z : Z9} {rule : G3Rule}
    {useB1 : Bool} {mask : ℕ} {pd pk : Poly2} {kScale : ℕ} {s x : ℝ}
    {d k : ℕ} (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6)
    (hkS : 0 < kScale) (hq : 0 < rule.q)
    (hT : 0 < (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
    (hpd : eval2 pd s x = (d : ℝ)) (hpk : eval2 pk s x = (kScale : ℝ) * (k : ℝ)) :
    let (pP2, pP1, pP0, pM, kpD) := g3QuadPolys z rule useB1 mask pd pk kScale
    let dR : ℝ := (d : ℝ)
    let kR : ℝ := (k : ℝ)
    let θ := ((rule.p0 : ℝ) * dR + (rule.p1 : ℝ) * kR) / ((rule.q : ℝ) * dR)
    let kp := if rule.kpIsK then kR else dR / 3
    let a1 := 3 / (dR + 2)
    let b1 := 1 / (dR + 2)
    let a2 := 2 / (dR + kp)
    let T := (z.A : ℝ) * dR + (z.B : ℝ) * kR + (z.C : ℝ)
    let P2 := (1 - θ) * (1 + if useB1 then dR - 1 else 0) + θ * kp -
      ∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) else 0
    let P1 := -2 * ((1 - θ) * (a1 + if useB1 then (dR - 1) * b1 else 0) + θ * kp * a2 -
      ∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / T) else 0)
    let P0 := (1 - θ) * (a1 ^ 2 + if useB1 then (dR - 1) * b1 ^ 2 else 0) + θ * kp * a2 ^ 2 -
      ∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / T) ^ 2 else 0
    let ksR : ℝ := (kScale : ℝ)
    let Qθ : ℝ := ksR * (rule.q : ℝ) * dR
    let M : ℝ := eval2 pM s x
    0 < M ∧ 0 < (kpD : ℝ) ∧ 0 < ksR * (kpD : ℝ) * Qθ ∧
    eval2 pP2 s x = ksR * (kpD : ℝ) * Qθ * P2 ∧
    eval2 pP1 s x = ksR * Qθ * M * P1 ∧
    eval2 pP0 s x = ksR * Qθ * M ^ 2 * P0 := by
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkSR : (0 : ℝ) < (kScale : ℝ) := Nat.cast_pos.mpr hkS
  have hqR : (0 : ℝ) < (rule.q : ℝ) := Nat.cast_pos.mpr hq
  have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hdk_cast : ((d - 5 - k : ℕ) : ℝ) = (d : ℝ) - 5 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  -- Evaluate the 3 `foldl` sums over `Fin 9`!
  have hmPoly_eval : ∀ r : Fin 9,
    eval2 (g3MPoly pd pk kScale r) s x = (kScale : ℝ) * (blockMult d k r : ℝ) := fun r => by
    fin_cases r <;>
      simp only [g3MPoly, blockMult,
        OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, ↓reduceIte, Nat.reduceEqDiff,
        eval2_sub, eval2_scale, eval2_const2, hpd, hpk, hk2_cast, hdk_cast,
        Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_one] <;> ring
  have hfold_eval : ∀ (f : Fin 9 → Poly2),
      eval2 ((List.finRange 9).foldl (fun acc r => if maskAt mask r then add2 acc
        (f r) else acc) []) s x =
        ∑ r : Fin 9, if maskAt mask r then eval2 (f r) s x else 0 := by
    intro f
    have hgen : ∀ (l : List (Fin 9)) (init : Poly2),
        eval2 (l.foldl (fun acc r => if maskAt mask r then add2 acc (f r) else acc) init) s x =
          eval2 init s x +
            (l.map (fun r => if maskAt mask r then eval2 (f r) s x else 0)).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a tl ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        split_ifs
        · simp [eval2_add]; ring
        · simp
    rw [hgen, show eval2 [] s x = 0 by rfl, zero_add]
    rw [← Fin.sum_univ_def]
  have hW_eq : eval2 ((List.finRange 9).foldl (fun acc r => if maskAt mask r then add2 acc
    (g3MPoly pd pk kScale r) else acc) []) s x =
      (kScale : ℝ) * ∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) else 0 := by
    rw [hfold_eval, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    split_ifs <;> simp [hmPoly_eval]
  have hWS_eq : eval2 ((List.finRange 9).foldl (fun acc r => if maskAt mask r then add2 acc
    (scale2 ((kScale : ℤ) * z.sufAt r) (g3MPoly pd pk kScale r)) else acc) []) s x =
      (kScale : ℝ) ^ 2 * ∑ r : Fin 9,
        if maskAt mask r then (blockMult d k r : ℝ) * (z.sufAt r : ℝ) else 0 := by
    rw [hfold_eval, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    split_ifs
    · simp only [eval2_scale, hmPoly_eval, Int.cast_mul, Int.cast_natCast]; ring
    · simp
  have hWS2_eq : eval2 ((List.finRange 9).foldl (fun acc r => if maskAt mask r then add2 acc
    (scale2 ((kScale : ℤ) * (kScale : ℤ) * z.sufAt r *
    z.sufAt r) (g3MPoly pd pk kScale r)) else acc) []) s x =
      (kScale : ℝ) ^ 3 * ∑ r : Fin 9,
        if maskAt mask r then (blockMult d k r : ℝ) * (z.sufAt r : ℝ) ^ 2 else 0 := by
    rw [hfold_eval, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    split_ifs
    · simp only [eval2_scale, hmPoly_eval, Int.cast_mul, Int.cast_natCast]; ring
    · simp
  -- Pull `1/T` and `1/T^2` out of the real sums:
  have hsum1_div : (∑ r : Fin 9,
    if maskAt mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / ((z.A : ℝ) * (d : ℝ) +
    (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))) else 0) =
      (∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) * (z.sufAt r : ℝ) else 0) /
        ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro r _; split_ifs
    · ring
    · simp
  have hsum2_div : (∑ r : Fin 9,
    if maskAt mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / ((z.A : ℝ) * (d : ℝ) +
    (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))) ^ 2 else 0) =
      (∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) * (z.sufAt r : ℝ) ^ 2 else 0) /
        ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) ^ 2 := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro r _; split_ifs
    · rw [div_pow, mul_div_assoc]
    · simp
  dsimp only [g3QuadPolys]
  have hT_eval : eval2 (add2 (add2 (scale2 ((kScale : ℤ) *
    z.A) pd) (scale2 z.B pk)) (const2 ((kScale : ℤ) * z.C))) s x =
      (kScale : ℝ) * ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) := by
    simp only [eval2_add, eval2_scale, eval2_const2, hpd, hpk, Int.cast_mul,
      Int.cast_natCast]; ring
  set SW := ∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) else 0
  set SWS := ∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) * (z.sufAt r : ℝ) else 0
  set SWS2 :=
    ∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) * (z.sufAt r : ℝ) ^ 2 else 0
  set T := (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hdk : (0 : ℝ) < (d : ℝ) + (k : ℝ) := by positivity
  have hd_third : (d : ℝ) + (d : ℝ) / 3 ≠ 0 := by linarith
  cases hkp : rule.kpIsK <;> cases useB1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, eval2_sub, eval2_add, eval2_mul, eval2_scale,
      eval2_const2, hpd, hpk, hT_eval, hW_eq, hWS_eq, hWS2_eq, hsum1_div, hsum2_div,
      Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_neg] <;>
    refine ⟨mul_pos hd2 (mul_pos (by nlinarith) (mul_pos hkSR hT)), by norm_num, by positivity,
      ?_, ?_, ?_⟩ <;>
    (field_simp [hkSR.ne', hqR.ne', hdR_pos.ne', hd2.ne', hdk.ne', hT.ne', hd_third]; ring)

/-- Single subinterval certificate: either concave (`isConcave = true`, checking `-P2 ≥ 0`)
or Bernstein (`isConcave = false`, checking `Bmid ≥ 0`), plus endpoints `Qu ≥ 0, Qv ≥ 0`,
interval ordering `u ≤ v ≤ a2` (and `v ≤ b1` when `useB1 = true`), and inactive ray block upper
bounds `s_r/T ≤ u`! -/
structure SubIntCert where
  /-- Field `uTag`. -/
  uTag : EndTag
  /-- Field `vTag`. -/
  vTag : EndTag
  /-- Field `useB1`. -/
  useB1 : Bool
  /-- Field `mask`. -/
  mask : ℕ
  /-- Field `isConcave`. -/
  isConcave : Bool
  /-- Field `certQu`. -/
  certQu : BernCert
  /-- Field `certQv`. -/
  certQv : BernCert
  /-- Field `certMid`. -/
  certMid : BernCert
  deriving Repr

/-- Check `uN/uD ≤ vN/vD` via `uN * vD ≤ vN * uD`, i.e.,
  `vN * uD - uN * vD ≥ 0` using `poly2AllNonneg`
(or `checkBernFast` — in practice every ordering `u ≤ v` and `s_r/T ≤ u` on our strips is an
affine/degree-2 polynomial!). -/
def checkFracLe (L0 cS : ℕ) (uN uD vN vD : Poly2) (cert : BernCert) : Bool :=
  checkBernFast L0 cS (sub2 (mul2 vN uD) (mul2 uN vD)) cert

theorem frac_le_of_checkFracLe {L0 cS : ℕ} {uN uD vN vD : Poly2} {cert : BernCert}
    (hok : checkFracLe L0 cS uN uD vN vD cert = true)
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ (L0 : ℝ) + (cS : ℝ) * s)
    (huD : 0 < eval2 uD s x) (hvD : 0 < eval2 vD s x) :
    eval2 uN s x / eval2 uD s x ≤ eval2 vN s x / eval2 vD s x := by
  have hge := eval2_nonneg_of_checkBernFast hok hs hx hxy
  simp only [eval2_sub, eval2_mul] at hge
  rw [div_le_div_iff₀ huD hvD]
  linarith

/-- Check that a `SubIntCert` certifies `E_z(t) ≤ (1-θ) E_1(t) + θ E_2(t)` on `[uTag, vTag]`:
for all inactive ray blocks `r` (`maskAt mask r = false`), verifies `s_r / T ≤ uTag` directly via
`poly2AllNonneg`
(wait: if `s_r / T ≤ uTag` needs a tiny `BernCert`, we can pass `ordCerts`, OR notice `s_r * uD ≤
uN * T` is LINEAR in `(s, x)` so `checkBernFast` with `den = 0` or a 1-row cert ALWAYS works!). -/
def checkSubInt (z : Z9) (rule : G3Rule) (L0 cS : ℕ) (pd pk : Poly2) (kScale : ℕ)
    (sc : SubIntCert) (ordUV ordVA2 ordVB1 : BernCert) (ordInact : List
      (Fin 9 × BernCert)) : Bool :=
  let (uN, uD) := endFrac z rule pd pk kScale sc.uTag
  let (vN, vD) := endFrac z rule pd pk kScale sc.vTag
  let (a2N, a2D) := endFrac z rule pd pk kScale .a2
  let (b1N, b1D) := endFrac z rule pd pk kScale .b1
  let (pP2, pP1, pP0, pM, kpD) := g3QuadPolys z rule sc.useB1 sc.mask pd pk kScale
  let pQu := quadAtFrac pP2 pP1 pP0 pM kpD uN uD
  let pQv := quadAtFrac pP2 pP1 pP0 pM kpD vN vD
  let pMid :=
    if sc.isConcave then scale2 (-1) pP2 else quadBmidFrac pP2 pP1 pP0 pM kpD uN uD vN vD
  let ks : ℤ := (kScale : ℤ)
  let pT := add2 (add2 (scale2 (ks * z.A) pd) (scale2 z.B pk)) (const2 (ks * z.C))
  let inactOk := (List.finRange 9).all (fun r =>
    if maskAt sc.mask r then true
    else
      match ordInact.find? (fun p => p.1 == r) with
      | none => checkFracLe L0 cS (const2 (ks * z.sufAt r)) pT uN uD ⟨0, 0, []⟩
      | some (_, c) => checkFracLe L0 cS (const2 (ks * z.sufAt r)) pT uN uD c)
  checkFracLe L0 cS uN uD vN vD ordUV &&
  checkFracLe L0 cS vN vD a2N a2D ordVA2 &&
  (if sc.useB1 then checkFracLe L0 cS vN vD b1N b1D ordVB1 else true) &&
  inactOk &&
  checkBernFast L0 cS pQu sc.certQu &&
  checkBernFast L0 cS pQv sc.certQv &&
  checkBernFast L0 cS pMid sc.certMid

private theorem subInt_quad_at_frac_nonneg {L0 cS : ℕ} {pP2 pP1 pP0 pM uN uD : Poly2}
    {kpD : ℤ} {cert : BernCert} {s x kScale Qθ P2 P1 P0 u : ℝ}
    (hchk : checkBernFast L0 cS (quadAtFrac pP2 pP1 pP0 pM kpD uN uD) cert = true)
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ (L0 : ℝ) + (cS : ℝ) * s)
    (hkSR : 0 < kScale) (hkpD : 0 < (kpD : ℝ)) (hQθ : 0 < Qθ)
    (hMpos : 0 < eval2 pM s x) (huD : 0 < eval2 uD s x)
    (huEq : eval2 uN s x / eval2 uD s x = u)
    (hP2 : eval2 pP2 s x = kScale * (kpD : ℝ) * Qθ * P2)
    (hP1 : eval2 pP1 s x = kScale * Qθ * eval2 pM s x * P1)
    (hP0 : eval2 pP0 s x = kScale * Qθ * (eval2 pM s x) ^ 2 * P0) :
    0 ≤ P2 * u ^ 2 + P1 * u + P0 := by
  have hge := eval2_nonneg_of_checkBernFast hchk hs hx hxy
  simp only [quadAtFrac, eval2_add, eval2_mul, eval2_scale] at hge
  rw [hP2, hP1, hP0] at hge
  set M := eval2 pM s x
  have hden : 0 < kScale * (kpD : ℝ) * Qθ * M ^ 2 * (eval2 uD s x) ^ 2 := by positivity
  have hid : (P2 * u ^ 2 + P1 * u + P0) *
      (kScale * (kpD : ℝ) * Qθ * M ^ 2 * (eval2 uD s x) ^ 2) =
      (kScale * (kpD : ℝ) * Qθ * P2) * (M * M * (eval2 uN s x * eval2 uN s x)) +
      (kpD : ℝ) * ((kScale * Qθ * M * P1) * (M * (eval2 uN s x * eval2 uD s x))) +
      (kpD : ℝ) * ((kScale * Qθ * M ^ 2 * P0) * (eval2 uD s x * eval2 uD s x)) := by
    rw [← huEq]; field_simp [huD.ne']
  exact nonneg_of_mul_nonneg_left (hid.symm ▸ hge) hden

private theorem subInt_quad_expand {z : Z9} {d k : ℕ} {useB1 : Bool} {mask : ℕ}
    {θ kp t : ℝ} :
    let T := (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)
    let P2 := (1 - θ) * (1 + if useB1 then (d : ℝ) - 1 else 0) + θ * kp -
      ∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) else 0
    let P1 := -2 * ((1 - θ) * (3 / ((d : ℝ) + 2) +
      if useB1 then ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2)) else 0) + θ * kp * (2 / ((d : ℝ) + kp)) -
      ∑ r : Fin 9,
        if maskAt mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / T) else 0)
    let P0 := (1 - θ) * ((3 / ((d : ℝ) + 2)) ^ 2 +
      if useB1 then ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2)) ^ 2 else 0) +
      θ * kp * (2 / ((d : ℝ) + kp)) ^ 2 -
      ∑ r : Fin 9,
        if maskAt mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / T) ^ 2 else 0
    P2 * t ^ 2 + P1 * t + P0 =
      (1 - θ) * ((3 / ((d : ℝ) + 2) - t) ^ 2 +
        if useB1 then ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2) - t) ^ 2 else 0) +
      θ * (kp * (2 / ((d : ℝ) + kp) - t) ^ 2) -
      ∑ r : Fin 9, if maskAt mask r then
        (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / T - t) ^ 2
      else 0 := by
  intro T P2 P1 P0
  dsimp only [P2, P1, P0]
  have hsum_exp :
      (∑ r : Fin 9,
        if maskAt mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / T - t) ^ 2 else 0) =
      (∑ r : Fin 9, if maskAt mask r then (blockMult d k r : ℝ) else 0) * t ^ 2 -
      2 * (∑ r : Fin 9,
        if maskAt mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / T) else 0) * t +
      (∑ r : Fin 9,
        if maskAt mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / T) ^ 2 else 0) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; split_ifs <;> ring
  rw [hsum_exp]
  cases useB1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem subInt_rhs_lb {d : ℕ} (hd : 9 ≤ d) {useB1 : Bool} {θ kp t : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hdkp : 0 ≤ (d : ℝ) - kp)
    (hta1 : t ≤ 3 / ((d : ℝ) + 2)) (hta2 : t ≤ 2 / ((d : ℝ) + kp))
    (htb1 : useB1 = true → t ≤ 1 / ((d : ℝ) + 2)) :
    (1 - θ) * ((3 / ((d : ℝ) + 2) - t) ^ 2 +
      if useB1 then ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2) - t) ^ 2 else 0) +
    θ * (kp * (2 / ((d : ℝ) + kp) - t) ^ 2) ≤
    (1 - θ) * firstExcessSq d t +
      θ * (kp * (max (2 / ((d : ℝ) + kp) - t) 0) ^ 2 +
        ((d : ℝ) - kp) * (max (1 / ((d : ℝ) + kp) - t) 0) ^ 2) := by
  dsimp only [firstExcessSq]
  rw [max_eq_left (sub_nonneg.mpr hta1), max_eq_left (sub_nonneg.mpr hta2)]
  have h1 : (if useB1 then ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2) - t) ^ 2 else 0) ≤
      ((d : ℝ) - 1) * (max (1 / ((d : ℝ) + 2) - t) 0) ^ 2 := by
    cases hb : useB1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h9 : (9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have : 0 ≤ (d : ℝ) - 1 := by linarith
      positivity
    · simp only [↓reduceIte]
      rw [max_eq_left (sub_nonneg.mpr (htb1 hb))]
  have h2 : 0 ≤ ((d : ℝ) - kp) * (max (1 / ((d : ℝ) + kp) - t) 0) ^ 2 := by positivity
  have hA : (1 - θ) * ((3 / ((d : ℝ) + 2) - t) ^ 2 +
      if useB1 then ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2) - t) ^ 2 else 0) ≤
      (1 - θ) * ((3 / ((d : ℝ) + 2) - t) ^ 2 +
        ((d : ℝ) - 1) * (max (1 / ((d : ℝ) + 2) - t) 0) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (sub_nonneg.mpr hθ1)
  have hB : θ * (kp * (2 / ((d : ℝ) + kp) - t) ^ 2) ≤
      θ * (kp * (2 / ((d : ℝ) + kp) - t) ^ 2 +
        ((d : ℝ) - kp) * (max (1 / ((d : ℝ) + kp) - t) 0) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h2) hθ0
  exact add_le_add hA hB

theorem subInt_excessSq_le {z : Z9} (hz : z.isNonneg = true) {rule : G3Rule}
    {L0 cS : ℕ} {pd pk : Poly2} {kScale : ℕ}
    {sc : SubIntCert} {ordUV ordVA2 ordVB1 : BernCert} {ordInact : List (Fin 9 × BernCert)}
    (hok : checkSubInt z rule L0 cS pd pk kScale sc ordUV ordVA2 ordVB1 ordInact = true)
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ (L0 : ℝ) + (cS : ℝ) * s)
    {d k : ℕ} (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6)
    (hkS : 0 < kScale) (hq : 0 < rule.q)
    (hθ0 : 0 ≤ ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ)))
    (hθ1 : ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ)) ≤ 1)
    (hT : 0 < (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
    (hpd : eval2 pd s x = (d : ℝ)) (hpk : eval2 pk s x = (kScale : ℝ) * (k : ℝ)) :
    let θ := ((rule.p0 : ℝ) * (d : ℝ) + (rule.p1 : ℝ) * (k : ℝ)) / ((rule.q : ℝ) * (d : ℝ))
    let kp := if rule.kpIsK then (k : ℝ) else (d : ℝ) / 3
    let u := endVal z rule (d : ℝ) (k : ℝ) sc.uTag
    let v := endVal z rule (d : ℝ) (k : ℝ) sc.vTag
    u ≤ v ∧
    ∀ t : ℝ, u ≤ t → t ≤ v →
      rayExcessSq z.toNatVec d k t ≤
        (1 - θ) * firstExcessSq d t +
          θ * (kp * (max (2 / ((d : ℝ) + kp) - t) 0) ^ 2 + ((d : ℝ) - kp) * (max (1 / ((d : ℝ) +
            kp) - t) 0) ^ 2) := by
  intro θ kp u v
  unfold checkSubInt at hok
  rcases hqp : g3QuadPolys z rule sc.useB1 sc.mask pd pk kScale with ⟨pP2, pP1, pP0, pM, kpD⟩
  rcases huF : endFrac z rule pd pk kScale sc.uTag with ⟨uN, uD⟩
  rcases hvF : endFrac z rule pd pk kScale sc.vTag with ⟨vN, vD⟩
  rw [hqp, huF, hvF] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hUV, hVA2⟩, hVB1⟩, hInact⟩, hQu⟩, hQv⟩, hMid⟩ := hok
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkSR : (0 : ℝ) < (kScale : ℝ) := Nat.cast_pos.mpr hkS
  have hqR : (0 : ℝ) < (rule.q : ℝ) := Nat.cast_pos.mpr hq
  have huEv := endFrac_eval (rule := rule) hkS hdR_pos hkR_pos hT hpd hpk sc.uTag
  rw [huF] at huEv; obtain ⟨huD, huEq⟩ := huEv
  have hvEv := endFrac_eval (rule := rule) hkS hdR_pos hkR_pos hT hpd hpk sc.vTag
  rw [hvF] at hvEv; obtain ⟨hvD, hvEq⟩ := hvEv
  obtain ⟨ha2D, ha2Eq⟩ := endFrac_eval (rule := rule) hkS hdR_pos hkR_pos hT hpd hpk .a2
  obtain ⟨hb1D, hb1Eq⟩ := endFrac_eval (rule := rule) hkS hdR_pos hkR_pos hT hpd hpk .b1
  have huv : u ≤ v := by
    have h := frac_le_of_checkFracLe hUV hs hx hxy huD hvD
    rwa [huEq, hvEq] at h
  have hva2 : v ≤ 2 / ((d : ℝ) + kp) := by
    have h := frac_le_of_checkFracLe hVA2 hs hx hxy hvD ha2D
    rwa [hvEq, ha2Eq] at h
  have ha2_le_a1 : 2 / ((d : ℝ) + kp) ≤ 3 / ((d : ℝ) + 2) := by
    have hkp3 : 3 ≤ kp := by
      dsimp only [kp]; split_ifs
      · exact_mod_cast hk1
      · have h9 : (9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hvb1 : sc.useB1 = true → v ≤ 1 / ((d : ℝ) + 2) := fun hb => by
    rw [hb, ite_eq_left rfl] at hVB1
    have h := frac_le_of_checkFracLe hVB1 hs hx hxy hvD hb1D
    rwa [hvEq, hb1Eq] at h
  refine ⟨huv, fun t hut htv => ?_⟩
  have hqev := g3QuadPolys_eval (z := z) (rule := rule) (useB1 := sc.useB1) (mask := sc.mask)
    hd hk1 hk2 hkS hq hT hpd hpk
  rw [hqp] at hqev
  obtain ⟨hMpos, hkpDpos, hQdenPos, hP2eq, hP1eq, hP0eq⟩ := hqev
  set P2 := (1 - θ) * (1 + if sc.useB1 then (d : ℝ) - 1 else 0) + θ * kp -
    ∑ r : Fin 9, if maskAt sc.mask r then (blockMult d k r : ℝ) else 0
  set P1 :=
    -2 * ((1 - θ) * (3 / ((d : ℝ) + 2) + if sc.useB1 then ((d : ℝ) - 1) * (1 / ((d : ℝ) +
    2)) else 0) + θ * kp * (2 / ((d : ℝ) + kp)) -
    ∑ r : Fin 9,
      if maskAt sc.mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / ((z.A : ℝ) * (d : ℝ) +
      (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))) else 0)
  set P0 :=
    (1 - θ) * ((3 / ((d : ℝ) + 2)) ^ 2 + if sc.useB1 then ((d : ℝ) - 1) * (1 / ((d : ℝ) +
    2)) ^ 2 else 0) + θ * kp * (2 / ((d : ℝ) + kp)) ^ 2 -
    ∑ r : Fin 9,
      if maskAt sc.mask r then (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / ((z.A : ℝ) * (d : ℝ) +
      (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))) ^ 2 else 0
  set M := eval2 pM s x
  set Qθ : ℝ := (kScale : ℝ) * (rule.q : ℝ) * (d : ℝ)
  have hQθ_pos : 0 < Qθ := by positivity
  have hQu_ge : 0 ≤ P2 * u ^ 2 + P1 * u + P0 :=
    subInt_quad_at_frac_nonneg hQu hs hx hxy hkSR hkpDpos hQθ_pos hMpos huD huEq hP2eq hP1eq hP0eq
  have hQv_ge : 0 ≤ P2 * v ^ 2 + P1 * v + P0 :=
    subInt_quad_at_frac_nonneg hQv hs hx hxy hkSR hkpDpos hQθ_pos hMpos hvD hvEq hP2eq hP1eq hP0eq
  have hQt_ge : 0 ≤ P2 * t ^ 2 + P1 * t + P0 := by
    cases hconc : sc.isConcave
    · rw [hconc] at hMid; simp only [Bool.false_eq_true, ↓reduceIte] at hMid
      have hge := eval2_nonneg_of_checkBernFast hMid hs hx hxy
      simp only [quadBmidFrac, quadAtFrac, eval2_add, eval2_sub, eval2_mul, eval2_scale,
        Int.cast_ofNat] at hge
      rw [hP2eq, hP1eq, hP0eq] at hge
      have hden : 0 <
        (kScale : ℝ) * (kpD : ℝ) * Qθ * M ^ 2 * (eval2 uD s x) ^ 2 * eval2 vD s x := by positivity
      have hid : (2 * (P2 * u ^ 2 + P1 * u + P0) + (v - u) * (2 * P2 * u + P1)) *
          ((kScale : ℝ) * (kpD : ℝ) * Qθ * M ^ 2 * (eval2 uD s x) ^ 2 * eval2 vD s x) =
          2 * ((((kScale : ℝ) * (kpD : ℝ) * Qθ * P2) * (M * M * (eval2 uN s x * eval2 uN s x)) +
            (kpD : ℝ) * (((kScale : ℝ) * Qθ * M * P1) * (M * (eval2 uN s x * eval2 uD s x))) +
            (kpD : ℝ) * (((kScale : ℝ) * Qθ * M ^ 2 * P0) * (eval2 uD s x * eval2 uD s x))) *
              eval2 vD s x) +
          (eval2 vN s x * eval2 uD s x - eval2 uN s x * eval2 vD s x) *
          (2 * (((kScale : ℝ) * (kpD : ℝ) * Qθ * P2) * (M * M * eval2 uN s x)) +
           (kpD : ℝ) * (((kScale : ℝ) * Qθ * M * P1) * (M * eval2 uD s x))) := by
        dsimp only [u, v]; rw [← huEq, ← hvEq]; field_simp [huD.ne', hvD.ne']
      have hBmid : 0 ≤ 2 * (P2 * u ^ 2 + P1 * u + P0) + (v - u) * (2 * P2 * u + P1) :=
        nonneg_of_mul_nonneg_left (hid.symm ▸ hge) hden
      exact quad_nonneg_of_bernstein huv hut htv hQu_ge hQv_ge hBmid
    · rw [hconc] at hMid; simp only [↓reduceIte] at hMid
      have hge := eval2_nonneg_of_checkBernFast hMid hs hx hxy
      simp only [eval2_scale, Int.cast_neg, Int.cast_one] at hge
      rw [hP2eq] at hge
      have hP2le : P2 ≤ 0 := by
        have : 0 ≤ ((kScale : ℝ) * (kpD : ℝ) * Qθ) * (-P2) := by linarith
        linarith [nonneg_of_mul_nonneg_right this hQdenPos]
      exact quad_nonneg_of_concave huv hut htv hP2le hQu_ge hQv_ge
  have hL_ub : rayExcessSq z.toNatVec d k t ≤
      ∑ r : Fin 9, if maskAt sc.mask r then
        (blockMult d k r : ℝ) * ((z.sufAt r : ℝ) / ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) +
          (z.C : ℝ)) - t) ^ 2
      else 0 := by
    dsimp only [rayExcessSq]
    apply Finset.sum_le_sum; intro r _
    rw [z.raySuf_eq hz r, z.rayTrace_eq hz hd hk1 hk2]
    by_cases hm : maskAt sc.mask r = true
    · rw [ite_eq_left hm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      by_cases hle : (z.sufAt r : ℝ) / ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) ≤ t
      · rw [max_eq_right (sub_nonpos.mpr hle)]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sq_nonneg _
      · push Not at hle; rw [max_eq_left (sub_nonneg.mpr hle.le)]
    · rw [ite_eq_right hm]
      simp only [List.all_eq_true] at hInact
      have hr_chk := hInact r (List.mem_finRange r)
      rw [ite_eq_right hm] at hr_chk
      have hT_eval : eval2 (add2 (add2 (scale2 ((kScale : ℤ) *
        z.A) pd) (scale2 z.B pk)) (const2 ((kScale : ℤ) * z.C))) s x =
          (kScale : ℝ) * ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) := by
        simp only [eval2_add, eval2_scale, eval2_const2, hpd, hpk, Int.cast_mul,
          Int.cast_natCast]; ring
      have hTpos_sc : 0 <
        eval2 (add2 (add2 (scale2 ((kScale : ℤ) *
        z.A) pd) (scale2 z.B pk)) (const2 ((kScale : ℤ) * z.C))) s x := by
        rw [hT_eval]; exact mul_pos hkSR hT
      have hsr_le_u : (z.sufAt r : ℝ) / ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) +
        (z.C : ℝ)) ≤ u := by
        have hfrac : eval2 (const2 ((kScale : ℤ) * z.sufAt r)) s x /
            eval2 (add2 (add2 (scale2 ((kScale : ℤ) *
              z.A) pd) (scale2 z.B pk)) (const2 ((kScale : ℤ) * z.C))) s x ≤
            eval2 uN s x / eval2 uD s x := by
          cases hfind : ordInact.find? (fun p => p.1 == r) with
          | none =>
            rw [hfind] at hr_chk
            exact frac_le_of_checkFracLe hr_chk hs hx hxy hTpos_sc huD
          | some p =>
            rw [hfind] at hr_chk
            exact frac_le_of_checkFracLe hr_chk hs hx hxy hTpos_sc huD
        rw [huEq, eval2_const2, hT_eval] at hfrac
        have hcancel : (((kScale : ℤ) * z.sufAt r : ℤ) : ℝ) / ((kScale : ℝ) * ((z.A : ℝ) *
          (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))) =
            (z.sufAt r : ℝ) / ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) := by
          push_cast; field_simp [hkSR.ne', hT.ne']
        rwa [hcancel] at hfrac
      rw [max_eq_right (sub_nonpos.mpr (hsr_le_u.trans hut))]
      simp
  have hquad_exp := subInt_quad_expand (z := z) (d := d) (k := k) (useB1 := sc.useB1)
    (mask := sc.mask) (θ := θ) (kp := kp) (t := t)
  have hta2 : t ≤ 2 / ((d : ℝ) + kp) := htv.trans hva2
  have hta1 : t ≤ 3 / ((d : ℝ) + 2) := hta2.trans ha2_le_a1
  have hdkp : 0 ≤ (d : ℝ) - kp := by
    dsimp only [kp]; split_ifs
    · have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : k ≤ d)
      linarith
    · linarith
  have hR_lb := subInt_rhs_lb hd hθ0 hθ1 hdkp hta1 hta2 (fun hb => htv.trans (hvb1 hb))
  rw [hquad_exp] at hQt_ge
  exact hL_ub.trans ((sub_nonneg.mp hQt_ge).trans hR_lb)


end APPTAllP

end

end Papers.appt_spectral_moments
