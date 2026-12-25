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

/-!
# AllRaysEngine3

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators

/-! #### 5. Exact Middle-Block Step Decomposition & Conic Transfer to ALL Spectra in `K₆(3n)` -/

/-- The 9 boundary eigenvalues `(λ_0, λ_1, λ_2, λ_{d-6}, λ_{d-5}, λ_{d-4}, λ_{d-3}, λ_{d-2},
  λ_{d-1})`
of a `d`-dimensional ordered spectrum `lam : Fin d → ℝ` (`d ≥ 9`). -/
def boundary9 {d : ℕ} (hd : 9 ≤ d) (lam : Fin d → ℝ) : Fin 9 → ℝ :=
  ![lam ⟨0, by omega⟩, lam ⟨1, by omega⟩, lam ⟨2, by omega⟩,
    lam ⟨d - 6, by omega⟩, lam ⟨d - 5, by omega⟩, lam ⟨d - 4, by omega⟩,
    lam ⟨d - 3, by omega⟩, lam ⟨d - 2, by omega⟩, lam ⟨d - 1, by omega⟩]

/-- Expand a 9-coordinate gap vector `z : Z9` to a full `d`-dimensional step vector at jump index
    `k` (`3 ≤ k ≤ d - 6`). -/
def rayFullVec (z : Z9) (d k : ℕ) (j : Fin d) : ℝ :=
  if j.val = 0 then (z.s0 : ℝ)
  else if j.val = 1 then (z.s1 : ℝ)
  else if j.val < k then (z.s2 : ℝ)
  else if j.val < d - 5 then (z.s3 : ℝ)
  else if j.val = d - 5 then (z.s4 : ℝ)
  else if j.val = d - 4 then (z.s5 : ℝ)
  else if j.val = d - 3 then (z.s6 : ℝ)
  else if j.val = d - 2 then (z.s7 : ℝ)
  else (z.s8 : ℝ)

/-- Helper: sum of `f (rayFullVec z d k j)` over `j : Fin d` equals the 9-block weighted sum! -/
theorem sum_rayFullVec_eq_block {z : Z9} (hz : z.isNonneg = true) {d k : ℕ}
    (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6) (f : ℝ → ℝ) :
    ∑ j : Fin d, f (rayFullVec z d k j) =
      ∑ r : Fin 9, (blockMult d k r : ℝ) * f ((raySuf z.toNatVec r : ℕ) : ℝ) := by
  set g : ℕ → ℝ := fun j => f (if j = 0 then (z.s0 : ℝ) else if j = 1 then (z.s1 : ℝ)
    else if j < k then (z.s2 : ℝ) else if j < d - 5 then (z.s3 : ℝ)
    else if j = d - 5 then (z.s4 : ℝ) else if j = d - 4 then (z.s5 : ℝ)
    else if j = d - 3 then (z.s6 : ℝ) else if j = d - 2 then (z.s7 : ℝ) else (z.s8 : ℝ))
  have h0 : ∑ j : Fin d, f (rayFullVec z d k j) = ∑ j ∈ Finset.range d, g j := by
    rw [← Fin.sum_univ_eq_sum_range g]; rfl
  rw [h0]
  have hsplit : ∀ (a b : ℕ) (_hab : a ≤ b) (h : ℕ → ℝ),
      ∑ j ∈ Finset.range b, h j = (∑ j ∈ Finset.range a, h j) + ∑ j ∈ Finset.Ico a b, h j :=
        fun a b _hab h => by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [show Finset.range d = Finset.range ((d - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
  rw [show Finset.range (d - 1) = Finset.range ((d - 2) + 1) by congr 1; omega,
    Finset.sum_range_succ]
  rw [show Finset.range (d - 2) = Finset.range ((d - 3) + 1) by congr 1; omega,
    Finset.sum_range_succ]
  rw [show Finset.range (d - 3) = Finset.range ((d - 4) + 1) by congr 1; omega,
    Finset.sum_range_succ]
  rw [show Finset.range (d - 4) = Finset.range ((d - 5) + 1) by congr 1; omega,
    Finset.sum_range_succ]
  rw [hsplit k (d - 5) (by omega), hsplit 2 k (by omega)]
  have hg2k : ∑ j ∈ Finset.Ico 2 k, g j = ((k - 2 : ℕ) : ℝ) * f (z.s2 : ℝ) := by
    have hconst : ∀ j ∈ Finset.Ico 2 k, g j = f (z.s2 : ℝ) := fun j hj => by
      rw [Finset.mem_Ico] at hj
      dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hgk5 : ∑ j ∈ Finset.Ico k (d - 5), g j = ((d - 5 - k : ℕ) : ℝ) * f (z.s3 : ℝ) := by
    have hconst : ∀ j ∈ Finset.Ico k (d - 5), g j = f (z.s3 : ℝ) := fun j hj => by
      rw [Finset.mem_Ico] at hj
      dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left hj.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hg01 : ∑ j ∈ Finset.range 2, g j = f (z.s0 : ℝ) + f (z.s1 : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [g]
  have hgd5 : g (d - 5) = f (z.s4 : ℝ) := by
    dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hgd4 : g (d - 4) = f (z.s5 : ℝ) := by
    dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hgd3 : g (d - 3) = f (z.s6 : ℝ) := by
    dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
  have hgd2 : g (d - 2) = f (z.s7 : ℝ) := by
    dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hgd1 : g (d - 1) = f (z.s8 : ℝ) := by
    dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hg01, hg2k, hgk5, hgd5, hgd4, hgd3, hgd2, hgd1]
  simp_rw [z.raySuf_eq hz]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
  dsimp [blockMult, Z9.sufAt]
  push_cast; ring

/-- **Master Conic Transfer Theorem for ALL Real `p ≥ 2`:**
If `rays : List Z9` is a list of nonnegative integer gap rays with positive trace on all `k ∈ [3,
d - 6]`,
and `nineDiff (boundary9 hd lam) ∈ listCone rays`, AND every ray `z ∈ rays` has
`rayMoment z.toNatVec d k p ≤ M` for all `3 ≤ k ≤ d - 6`, then the FULL ordered trace-one spectrum
`lam`
satisfies `∑ j : Fin d, (lam j) ^ p ≤ M`! -/
private theorem middle_block_weights_spec {d : ℕ} (hd : 9 ≤ d) (lam : Fin d → ℝ)
    (hanti : Antitone lam) :
    let b := boundary9 hd lam
    let gap2 : ℝ := b 2 - b 3
    let w : Fin (d - 8) → ℝ := fun t =>
      if gap2 = 0 then (if t.val = 0 then 1 else 0)
      else (lam ⟨t.val + 2, by omega⟩ - lam ⟨t.val + 3, by omega⟩) / gap2
    (∀ t : Fin (d - 8), 0 ≤ w t) ∧
    (∀ (r : ℕ) (hr : r ≤ d - 8),
      ∑ t : Fin (d - 8), (if r ≤ t.val then w t else 0) =
        if gap2 = 0 then (if r = 0 then 1 else 0)
        else (lam ⟨r + 2, by omega⟩ - b 3) / gap2) ∧
    (∑ t : Fin (d - 8), w t = 1) := by
  intro b gap2 w
  let m : ℕ := d - 8
  have hm_pos : 0 < m := by omega
  have hgap2_nn : 0 ≤ gap2 := by
    dsimp only [gap2, b, boundary9]
    have := hanti (show (⟨2, by omega⟩ : Fin d) ≤ ⟨d - 6, by omega⟩ by simp [Fin.le_def]; omega)
    dsimp at this ⊢; linarith
  have hw_nn : ∀ t : Fin m, 0 ≤ w t := fun t => by
    dsimp only [w]
    split_ifs with h0
    · norm_num
    · exact le_rfl
    · apply div_nonneg _ hgap2_nn
      have := hanti (show (⟨t.val + 2, by omega⟩ : Fin d) ≤ ⟨t.val + 3,
        by omega⟩ by simp [Fin.le_def])
      linarith
  have hw_tail : ∀ (r : ℕ) (hr : r ≤ m),
      ∑ t : Fin m, (if r ≤ t.val then w t else 0) =
        if gap2 = 0 then (if r = 0 then 1 else 0)
        else (lam ⟨r + 2, by omega⟩ - b 3) / gap2 := by
    intro r hr
    by_cases h0 : gap2 = 0
    · simp only [w, h0, ↓reduceIte]
      by_cases hr0 : r = 0
      · subst hr0
        have : ∑ t : Fin m, (if 0 ≤ t.val then if t.val = 0 then (1 : ℝ) else 0 else 0) =
            ∑ t : Fin m, if t = (⟨0, hm_pos⟩ : Fin m) then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl; intro t _
          simp only [Nat.zero_le, ↓reduceIte, Fin.ext_iff]
        rw [this, Finset.sum_ite_eq' Finset.univ (⟨0, hm_pos⟩ : Fin m)]; simp
      · rw [ite_eq_right hr0]
        apply Finset.sum_eq_zero; intro t _
        split_ifs <;> first | rfl | omega
    · simp only [w, h0, ↓reduceIte]
      have hdiv : ∀ t : Fin m,
          (if r ≤ t.val then (lam ⟨t.val + 2, by omega⟩ - lam ⟨t.val + 3,
            by omega⟩) / gap2 else 0) =
          (if r ≤ t.val then lam ⟨t.val + 2, by omega⟩ - lam ⟨t.val + 3,
            by omega⟩ else 0) / gap2 := fun t => by
        split_ifs <;> simp
      simp_rw [hdiv]
      rw [← Finset.sum_div]
      have htele : ∑ t : Fin m, (if r ≤ t.val then lam ⟨t.val + 2, by omega⟩ - lam ⟨t.val + 3,
        by omega⟩ else 0) =
          lam ⟨r + 2, by omega⟩ - lam ⟨m + 2, by omega⟩ := by
        let f0 : ℕ → ℝ := fun u =>
          lam ⟨min (u + 2) (d - 1), by omega⟩ - lam ⟨min (u + 3) (d - 1), by omega⟩
        have h1 : ∑ t : Fin m, (if r ≤ t.val then lam ⟨t.val + 2, by omega⟩ - lam ⟨t.val + 3,
          by omega⟩ else 0) =
            ∑ u ∈ Finset.Ico r m, f0 u := by
          have hcongr : ∑ t : Fin m, (if r ≤ t.val then lam ⟨t.val + 2,
            by omega⟩ - lam ⟨t.val + 3, by omega⟩ else 0) =
              ∑ t : Fin m, (if r ≤ t.val then f0 t.val else 0) := by
            apply Finset.sum_congr rfl; intro t _
            have htlt : t.val < d - 8 := t.isLt
            dsimp only [f0]
            split_ifs with hrt
            · congr 2 <;> (ext; dsimp; omega)
            · rfl
          rw [hcongr, Fin.sum_univ_eq_sum_range (fun u => if r ≤ u then f0 u else 0)]
          have hsub : Finset.Ico r m ⊆ Finset.range m := fun u hu => by
            rw [Finset.mem_Ico] at hu; rw [Finset.mem_range]; exact hu.2
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl; intro u hu
            rw [Finset.mem_Ico] at hu; rw [ite_eq_left hu.1]
          · intro u hu1 hu2; rw [Finset.mem_range] at hu1; rw [Finset.mem_Ico] at hu2
            rw [ite_eq_right (by omega)]
        rw [h1]
        have htele_gen : ∀ (len s : ℕ), s + len = m →
            ∑ u ∈ Finset.Ico s m, f0 u =
              lam ⟨min (s + 2) (d - 1), by omega⟩ - lam ⟨min (m + 2) (d - 1), by omega⟩ := by
          intro len
          induction len with
          | zero =>
            intro s hs
            have hsm : s = m := by omega
            subst hsm; simp
          | succ len ih =>
            intro s hs
            have hs_lt : s < m := by omega
            have hstep : Finset.Ico s m = insert s (Finset.Ico (s + 1) m) := by
              ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hstep, Finset.sum_insert (by simp), ih (s + 1) (by omega)]
            have heq : (⟨min (s + 1 + 2) (d - 1), by omega⟩ : Fin d) = ⟨min (s + 3) (d - 1),
              by omega⟩ := rfl
            dsimp only [f0]; rw [heq]; ring
        have hres := htele_gen (m - r) r (by omega)
        have hmin1 : (⟨min (r + 2) (d - 1), by omega⟩ : Fin d) = ⟨r + 2, by omega⟩ := by
          ext; dsimp; omega
        have hmin2 : (⟨min (m + 2) (d - 1), by omega⟩ : Fin d) = ⟨m + 2, by omega⟩ := by
          ext; dsimp; omega
        rw [hres, hmin1, hmin2]
      have h_last : (⟨m + 2, by omega⟩ : Fin d) = ⟨d - 6, by omega⟩ := by ext; simp [m]; omega
      rw [htele, h_last]
      dsimp [b, boundary9]
  have hw_sum : ∑ t : Fin m, w t = 1 := by
    have h := hw_tail 0 (Nat.zero_le m)
    simp only [Nat.zero_le, ↓reduceIte, zero_add] at h
    rw [h]
    by_cases h0 : gap2 = 0
    · simp [h0]
    · rw [ite_eq_right h0]
      have h2 : lam ⟨2, by omega⟩ - b 3 = gap2 := by dsimp [gap2, b, boundary9]
      rw [h2, div_self h0]
  exact ⟨hw_nn, hw_tail, hw_sum⟩

private theorem nineDiff_suffix_recovery {rays : List Z9} {b : Fin 9 → ℝ}
    {a : Fin rays.length → ℝ}
    (hdiff_eq : nineDiff b = ∑ i : Fin rays.length, a i • (rays.get i).toRVec) :
    ∀ q : Fin 9, b q = ∑ i : Fin rays.length, a i * ((rays.get i).sufAt q : ℝ) := by
  have hcoord : ∀ r : Fin 9, nineDiff b r = ∑ i : Fin rays.length,
    a i * ((rays.get i).toZVec r : ℝ) := fun r => by
    have := congrFun hdiff_eq r
    simpa [Z9.toRVec, zToR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hstep : ∀ (x y : ℝ) (f g : Fin rays.length → ℤ),
      x - y = ∑ i, a i * (f i : ℝ) → y = ∑ i, a i * (g i : ℝ) →
      x = ∑ i, a i * ((f i + g i : ℤ) : ℝ) := fun x y f g h1 h2 => by
    have hs : (∑ i, a i * (f i : ℝ)) + (∑ i, a i * (g i : ℝ)) =
        ∑ i, a i * ((f i + g i : ℤ) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; push_cast; ring
    linarith
  have hb8 : b 8 = ∑ i : Fin rays.length, a i * ((rays.get i).s8 : ℝ) := by
    simpa [nineDiff, Z9.toZVec, Z9.s8] using hcoord 8
  have hb7 : b 7 = ∑ i : Fin rays.length, a i * ((rays.get i).s7 : ℝ) :=
    hstep _ _ _ _ (by simpa [nineDiff, Z9.toZVec] using hcoord 7) hb8
  have hb6 : b 6 = ∑ i : Fin rays.length, a i * ((rays.get i).s6 : ℝ) :=
    hstep _ _ _ _ (by simpa [nineDiff, Z9.toZVec] using hcoord 6) hb7
  have hb5 : b 5 = ∑ i : Fin rays.length, a i * ((rays.get i).s5 : ℝ) :=
    hstep _ _ _ _ (by simpa [nineDiff, Z9.toZVec] using hcoord 5) hb6
  have hb4 : b 4 = ∑ i : Fin rays.length, a i * ((rays.get i).s4 : ℝ) :=
    hstep _ _ _ _ (by simpa [nineDiff, Z9.toZVec] using hcoord 4) hb5
  have hb3 : b 3 = ∑ i : Fin rays.length, a i * ((rays.get i).s3 : ℝ) :=
    hstep _ _ _ _ (by simpa [nineDiff, Z9.toZVec] using hcoord 3) hb4
  have hb2 : b 2 = ∑ i : Fin rays.length, a i * ((rays.get i).s2 : ℝ) :=
    hstep _ _ _ _ (by simpa [nineDiff, Z9.toZVec] using hcoord 2) hb3
  have hb1 : b 1 = ∑ i : Fin rays.length, a i * ((rays.get i).s1 : ℝ) :=
    hstep _ _ _ _ (by simpa [nineDiff, Z9.toZVec] using hcoord 1) hb2
  have hb0 : b 0 = ∑ i : Fin rays.length, a i * ((rays.get i).s0 : ℝ) :=
    hstep _ _ _ _ (by simpa [nineDiff, Z9.toZVec] using hcoord 0) hb1
  intro q
  fin_cases q <;> assumption

private theorem rayFullVec_conic_recovery {d : ℕ} (hd : 9 ≤ d) {rays : List Z9}
    {lam : Fin d → ℝ} (hanti : Antitone lam) {a : Fin rays.length → ℝ}
    (hsuf_eq : ∀ q : Fin 9, boundary9 hd lam q = ∑ i : Fin rays.length,
      a i * ((rays.get i).sufAt q : ℝ))
    {w : Fin (d - 8) → ℝ}
    (hw_tail : ∀ (r : ℕ) (_hr : r ≤ d - 8),
      ∑ t : Fin (d - 8), (if r ≤ t.val then w t else 0) =
        if boundary9 hd lam 2 - boundary9 hd lam 3 = 0 then (if r = 0 then 1 else 0)
        else (lam ⟨r + 2, by omega⟩ - boundary9 hd lam 3) /
          (boundary9 hd lam 2 - boundary9 hd lam 3))
    (hw_sum : ∑ t : Fin (d - 8), w t = 1) (j : Fin d) :
    lam j = ∑ p : Fin rays.length × Fin (d - 8),
      (a p.1 * w p.2) * rayFullVec (rays.get p.1) d (3 + p.2.val) j := by
  set b := boundary9 hd lam
  set gap2 : ℝ := b 2 - b 3
  have hconst_sum : ∀ (f : Fin rays.length → ℝ),
      (∑ i : Fin rays.length, ∑ t : Fin (d - 8), a i * w t * f i) =
        ∑ i : Fin rays.length, a i * f i := fun f => by
    apply Finset.sum_congr rfl; intro i _
    have hmul : ∀ t : Fin (d - 8), a i * w t * f i = (a i * f i) * w t := fun t => by ring
    simp_rw [hmul]
    rw [← Finset.mul_sum, hw_sum, mul_one]
  have hconst_case : ∀ (q : Fin 9) (f : Fin rays.length → ℝ),
      (∀ (i : Fin rays.length) (t : Fin (d - 8)),
        rayFullVec (rays.get i) d (3 + t.val) j = f i) →
      (∀ i, f i = ((rays.get i).sufAt q : ℝ)) →
      lam j = b q →
      lam j = ∑ p : Fin rays.length × Fin (d - 8),
        (a p.1 * w p.2) * rayFullVec (rays.get p.1) d (3 + p.2.val) j := by
    intro q f hrf hfs hlb
    rw [Fintype.sum_prod_type]
    simp_rw [hrf, hconst_sum, hfs]
    rw [hlb]; exact hsuf_eq q
  have hjlt := j.isLt
  by_cases hj0 : j.val = 0
  · exact hconst_case 0 (fun i => ((rays.get i).s0 : ℝ))
      (fun i t => by simp [rayFullVec, hj0]) (fun _ => rfl)
      (by rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; rfl)
  · by_cases hj1 : j.val = 1
    · exact hconst_case 1 (fun i => ((rays.get i).s1 : ℝ))
        (fun i t => by simp [rayFullVec, hj1]) (fun _ => rfl)
        (by rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]; rfl)
    · by_cases hjmid : j.val < d - 5
      · rw [Fintype.sum_prod_type]
        have hmid_simp : ∀ i : Fin rays.length,
            ∑ t : Fin (d - 8), a i * w t * rayFullVec (rays.get i) d (3 + t.val) j =
            a i * ((rays.get i).s3 : ℝ) +
            a i * (((rays.get i).s2 : ℝ) - ((rays.get i).s3 : ℝ)) * (∑ t : Fin (d - 8),
              if j.val - 2 ≤ t.val then w t else 0) := fun i => by
          have h1 : ∑ t : Fin (d - 8), a i * w t * rayFullVec (rays.get i) d (3 + t.val) j =
              a i * ((rays.get i).s3 : ℝ) * (∑ t : Fin (d - 8), w t) +
              a i * (((rays.get i).s2 : ℝ) - ((rays.get i).s3 : ℝ)) * (∑ t : Fin (d - 8),
                if j.val - 2 ≤ t.val then w t else 0) := by
            simp only [rayFullVec, hj0, hj1, hjmid, ↓reduceIte, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro t _
            by_cases hlt : j.val < 3 + t.val
            · rw [ite_eq_left hlt, ite_eq_left (by omega)]; ring
            · rw [ite_eq_right hlt, ite_eq_right (by omega)]; ring
          rw [h1, hw_sum, mul_one]
        simp_rw [hmid_simp]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        have hs3 : ∑ i : Fin rays.length, a i * ((rays.get i).s3 : ℝ) = b 3 := (hsuf_eq 3).symm
        have hs2 : ∑ i : Fin rays.length,
          a i * (((rays.get i).s2 : ℝ) - ((rays.get i).s3 : ℝ)) = gap2 := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          have h2 : ∑ i : Fin rays.length, a i * ((rays.get i).s2 : ℝ) = b 2 := (hsuf_eq 2).symm
          rw [h2, hs3]
        rw [hs3, hs2, hw_tail (j.val - 2) (by omega)]
        by_cases h0 : gap2 = 0
        · rw [h0, zero_mul, add_zero]
          have hle1 : lam ⟨d - 6, by omega⟩ ≤ lam j :=
            hanti (show j ≤ ⟨d - 6, by omega⟩ by simp [Fin.le_def]; omega)
          have hle2 : lam j ≤ lam ⟨2, by omega⟩ :=
            hanti (show ⟨2, by omega⟩ ≤ j by simp [Fin.le_def]; omega)
          dsimp [gap2, b, boundary9] at h0 ⊢
          linarith
        · rw [ite_eq_right h0, mul_div_cancel₀ _ h0]
          have hjeq : (⟨j.val - 2 + 2, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
          rw [hjeq]; ring
      · by_cases hj4 : j.val = d - 5
        · exact hconst_case 4 (fun i => ((rays.get i).s4 : ℝ))
            (fun i t => by
              have := t.isLt; dsimp only [rayFullVec]; split_ifs <;> first | rfl | omega)
            (fun _ => rfl) (by rw [show j = ⟨d - 5, by omega⟩ from Fin.ext hj4]; rfl)
        · by_cases hj5 : j.val = d - 4
          · exact hconst_case 5 (fun i => ((rays.get i).s5 : ℝ))
              (fun i t => by
                have := t.isLt; dsimp only [rayFullVec]; split_ifs <;> first | rfl | omega)
              (fun _ => rfl) (by rw [show j = ⟨d - 4, by omega⟩ from Fin.ext hj5]; rfl)
          · by_cases hj6 : j.val = d - 3
            · exact hconst_case 6 (fun i => ((rays.get i).s6 : ℝ))
                (fun i t => by
                  have := t.isLt; dsimp only [rayFullVec]; split_ifs <;> first | rfl | omega)
                (fun _ => rfl) (by rw [show j = ⟨d - 3, by omega⟩ from Fin.ext hj6]; rfl)
            · by_cases hj7 : j.val = d - 2
              · exact hconst_case 7 (fun i => ((rays.get i).s7 : ℝ))
                  (fun i t => by
                    have := t.isLt; dsimp only [rayFullVec]; split_ifs <;> first | rfl | omega)
                  (fun _ => rfl) (by rw [show j = ⟨d - 2, by omega⟩ from Fin.ext hj7]; rfl)
              · exact hconst_case 8 (fun i => ((rays.get i).s8 : ℝ))
                  (fun i t => by
                    have := t.isLt; dsimp only [rayFullVec]; split_ifs <;> first | rfl | omega)
                  (fun _ => rfl)
                  (by rw [show j = ⟨d - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; rfl)

theorem spectrum_moment_bound_of_listCone {d : ℕ} (hd : 9 ≤ d) (rays : List Z9)
    (hrays_nn : ∀ z ∈ rays, z.isNonneg = true)
    (hrays_tr : ∀ z ∈ rays, ∀ k, 3 ≤ k → k ≤ d - 6 → 0 < rayTrace z.toNatVec d k)
    (lam : Fin d → ℝ) (hanti : Antitone lam) (_hnn : ∀ j, 0 ≤ lam j) (htr : ∑ j, lam j = 1)
    (hcone : nineDiff (boundary9 hd lam) ∈ listCone rays)
    {p M : ℝ} (hp : 1 ≤ p)
    (hbound : ∀ z ∈ rays, ∀ k, 3 ≤ k → k ≤ d - 6 → rayMoment z.toNatVec d k p ≤ M) :
    ∑ j : Fin d, (lam j) ^ p ≤ M := by
  obtain ⟨a, ha, hdiff_eq⟩ := hcone
  obtain ⟨hw_nn, hw_tail, hw_sum⟩ := middle_block_weights_spec hd lam hanti
  have hsuf_eq := nineDiff_suffix_recovery hdiff_eq
  let m : ℕ := d - 8
  let b := boundary9 hd lam
  let gap2 : ℝ := b 2 - b 3
  let w : Fin m → ℝ := fun t =>
    if gap2 = 0 then (if t.val = 0 then 1 else 0)
    else (lam ⟨t.val + 2, by omega⟩ - lam ⟨t.val + 3, by omega⟩) / gap2
  let coeff : Fin rays.length × Fin m → ℝ := fun p => a p.1 * w p.2
  let vec : Fin rays.length × Fin m → Fin d → ℝ :=
    fun p j => rayFullVec (rays.get p.1) d (3 + p.2.val) j
  have hlam_eq : ∀ j : Fin d, lam j = ∑ p : Fin rays.length × Fin m, coeff p * vec p j :=
    fun j => rayFullVec_conic_recovery hd hanti hsuf_eq hw_tail hw_sum j
  apply moment_bound_of_conic_rpow hp coeff vec lam M
  · intro q; exact mul_nonneg (ha q.1) (hw_nn q.2)
  · intro q j
    have hznn := hrays_nn (rays.get q.1) (List.get_mem rays q.1)
    dsimp only [vec, rayFullVec]
    have hsuf_nn : ∀ r : Fin 9, (0 : ℝ) ≤ ((rays.get q.1).sufAt r : ℝ) := fun r => by
      rw [← (rays.get q.1).raySuf_eq hznn r]; exact Nat.cast_nonneg _
    split_ifs
    · exact hsuf_nn 0
    · exact hsuf_nn 1
    · exact hsuf_nn 2
    · exact hsuf_nn 3
    · exact hsuf_nn 4
    · exact hsuf_nn 5
    · exact hsuf_nn 6
    · exact hsuf_nn 7
    · exact hsuf_nn 8
  · intro q
    have hznn := hrays_nn (rays.get q.1) (List.get_mem rays q.1)
    have hqlt : q.2.val < d - 8 := q.2.isLt
    have htr_pos :=
      hrays_tr (rays.get q.1) (List.get_mem rays q.1) (3 + q.2.val) (by omega) (by omega)
    dsimp only [vec]
    have hsum :=
      sum_rayFullVec_eq_block hznn hd (by omega : 3 ≤ 3 + q.2.val) (by omega : 3 + q.2.val ≤
      d - 6) (fun u => u)
    rw [hsum, (rays.get q.1).block_suf_sum_eq hznn hd (by omega) (by omega),
        ← (rays.get q.1).rayTrace_eq hznn hd (by omega) (by omega)]
    exact_mod_cast htr_pos
  · exact hlam_eq
  · exact htr
  · intro q
    have hznn := hrays_nn (rays.get q.1) (List.get_mem rays q.1)
    have hqlt : q.2.val < d - 8 := q.2.isLt
    have hsum_tr : ∑ j : Fin d,
      vec q j = ((rayTrace (rays.get q.1).toNatVec d (3 + q.2.val) : ℕ) : ℝ) := by
      dsimp only [vec]
      have hsum :=
        sum_rayFullVec_eq_block hznn hd (by omega : 3 ≤ 3 + q.2.val) (by omega : 3 + q.2.val ≤
        d - 6) (fun u => u)
      rw [hsum, (rays.get q.1).block_suf_sum_eq hznn hd (by omega) (by omega),
          ← (rays.get q.1).rayTrace_eq hznn hd (by omega) (by omega)]
    simp_rw [hsum_tr]
    dsimp only [vec]
    rw [sum_rayFullVec_eq_block hznn hd (by omega : 3 ≤ 3 + q.2.val) (by omega : 3 + q.2.val ≤
      d - 6)
      (fun u => (u / ((rayTrace (rays.get q.1).toNatVec d (3 + q.2.val) : ℕ) : ℝ)) ^ p)]
    exact hbound (rays.get q.1) (List.get_mem rays q.1) (3 + q.2.val) (by omega) (by omega)


end APPTAllP

end

end Papers.appt_spectral_moments
