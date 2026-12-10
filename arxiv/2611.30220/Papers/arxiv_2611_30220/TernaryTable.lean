/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.TernaryIntervals
public import Papers.arxiv_2611_30220.CyclicTable

/-! Five-decimal enclosures for the cyclic ensemble. -/
public section
noncomputable section
open Set
namespace Papers.arxiv_2611_30220.TernaryIntervals
open Papers.arxiv_2611_30220.Cyclic Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.LogEnclosure

/-- Rational inputs and enclosure endpoints for the four interior rows of Table A1. -/
@[expose] def row (i : Fin 4) : ℚ × ℚ × ℚ × ℚ × ℕ × ℕ :=
  ![(1/100,52801/100000,24639/100000,48126/100000,7,3),
    (1/20,35049/100000,18298/100000,28014/100000,5,3),
    (1/10,22288/100000,12121/100000,15987/100000,4,4),
    (1/5,7145/100000,3896/100000,4323/100000,3,6)] i

private def usable (k : ℕ) (b : ℚ) : Prop :=
  0 < b ∧ b < 1/3 ∧ 1 ≤ 2*(1-2*b) ∧ 1 ≤ 2^k*b ∧ 1 ≤ weight b

private instance (k : ℕ) (b : ℚ) : Decidable (usable k b) := by unfold usable; infer_instance

private theorem interval_of (n k : ℕ) (b : ℚ) (h : usable k b) :
    (lo n k b : ℝ) ≤ phi 1 (2 * (b : ℝ)) ∧ phi 1 (2 * (b : ℝ)) ≤ (hi n k b : ℝ) := by
  obtain ⟨hb, hsmall, hlarge, hscale, hweight⟩ := h
  exact ternary_interval n k hb hsmall hlarge hscale hweight

private def rowTest (r e q l : ℚ) (a b : ℕ) : Prop :=
  let u := l+1/100000
  let L := logLower 24 3 - 5/6 - hi 24 a r
  let U := logUpper 24 3 - 5/6 - lo 24 a r
  usable a r ∧ usable b (l/2) ∧ usable b (u/2) ∧
  q ≤ L ∧ U < q+1/100000 ∧ hi 24 b (l/2) ≤ L ∧ U < lo 24 b (u/2) ∧
  0 < 2-2*r-3*(e+1/200000) ∧ (2-2*r-3*(e+1/200000))^2 < 16*r*(1-2*r) ∧
  16*r*(1-2*r) < (2-2*r-3*(e-1/200000))^2 ∧ 0 < 2-2*r-3*(e-1/200000)

private instance (r e q l : ℚ) (a b : ℕ) : Decidable (rowTest r e q l a b) := by
  unfold rowTest; infer_instance

private theorem row_witness (i : Fin 4) :
    let (r, e, q, l, a, b) := row i
    rowTest r e q l a b := by
  fin_cases i <;> decide +kernel

private theorem error_enclosure {r e : ℚ} (hr : 0 < r) (hr' : r < 1 / 3)
    (hp : 0 < 2 - 2 * r - 3 * (e + 1 / 200000))
    (hl : (2 - 2 * r - 3 * (e + 1 / 200000)) ^ 2 < 16 * r * (1 - 2 * r))
    (hh : 16 * r * (1 - 2 * r) < (2 - 2 * r - 3 * (e - 1 / 200000)) ^ 2)
    (hp' : 0 < 2 - 2 * r - 3 * (e - 1 / 200000)) :
    |tableError r - (e : ℝ)| < 1 / 200000 := by
  have h0 : 0 ≤ (r:ℝ) := by exact_mod_cast hr.le
  have h1 : 0 ≤ 1-2*(r:ℝ) := by
    have : (r:ℝ) < 1/3 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr hr'
    linarith
  let x := Real.sqrt (1-2*(r:ℝ)) * Real.sqrt (r:ℝ)
  have hx : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : x^2 = (1-2*(r:ℝ))*(r:ℝ) := by
    rw [show x^2 = _ from mul_pow _ _ 2,Real.sq_sqrt h1,Real.sq_sqrt h0]
  have hv : tableError r = (2-2*(r:ℝ)-4*x)/3 := by
    unfold tableError
    dsimp [x]
    nlinarith [Real.sq_sqrt h1,Real.sq_sqrt h0]
  have hll := (Rat.cast_lt (K:=ℝ)).mpr hl
  have hhh := (Rat.cast_lt (K:=ℝ)).mpr hh
  have hpp := (Rat.cast_lt (K:=ℝ)).mpr hp'
  have hpn := (Rat.cast_lt (K:=ℝ)).mpr hp
  push_cast at hll hhh hpp hpn
  rw [hv,abs_lt]
  constructor <;> nlinarith

/-- Table A1's four interior rows, including nearest rounding for the error and both floors.
The optimal error and linear bound are identified with the physical ensemble
in `cyclic_table_values`. -/
theorem cyclic_table_interior (i : Fin 4) :
    let (r, e, q, l, _, _) := row i
    |tableError r - (e:ℝ)| < 1/200000 ∧
    (q:ℝ) ≤ tableQ r ∧ tableQ r < (q:ℝ)+1/100000 ∧
    ∃ h, (l:ℝ) ≤ phiInverse 1 (tableQ r) h ∧ phiInverse 1 (tableQ r) h < (l:ℝ)+1/100000 := by
  have data := row_witness i
  generalize hd : row i = values at data ⊢
  obtain ⟨r,e,q,l,a,b⟩ := values
  dsimp only at data ⊢
  obtain ⟨hr,hl,hu,hq,hq',hiL,hiU,hp1,hp2,hp3,hp4⟩ := data
  have hx := error_enclosure hr.1 hr.2.1 hp1 hp2 hp3 hp4
  have h1 := interval_of 24 a r hr
  have h2 := interval_of 24 b (l/2) hl
  have h3 := interval_of 24 b ((l+1/100000)/2) hu
  have hlog := rational_log_bounds 24 (y:=3) (by norm_num)
  have htop := phi_uniform_endpoint 1
  norm_num [harmonic_succ,harmonic_zero] at htop
  have htop' : phi 1 (uniformError 1) = Real.log 3-5/6 := by linarith
  have hq0 := (Rat.cast_le (K:=ℝ)).mpr hq
  have hq1 := (Rat.cast_lt (K:=ℝ)).mpr hq'
  have hlow := (Rat.cast_le (K:=ℝ)).mpr hiL
  have hhigh := (Rat.cast_lt (K:=ℝ)).mpr hiU
  push_cast at hlog hq0 hq1 hlow hhigh h2 h3
  have hqLo : (q:ℝ) ≤ tableQ r := by unfold tableQ; rw [htop']; linarith [hlog.1,h1.2]
  have hqHi : tableQ r < (q:ℝ)+1/100000 := by unfold tableQ; rw [htop']; linarith [hlog.2,h1.1]
  have hL : phi 1 (l:ℝ) ≤ tableQ r := by
    unfold tableQ; rw [htop']
    rw [show 2*((l:ℝ)/2) = (l:ℝ) by ring] at h2
    linarith [h2.2,h1.2,hlog.1]
  have hU : tableQ r < phi 1 ((l:ℝ)+1/100000) := by
    unfold tableQ; rw [htop']
    rw [show 2*(((l:ℝ)+1/100000)/2) = (l:ℝ)+1/100000 by ring] at h3
    linarith [h3.1,h1.1,hlog.2]
  have hb (v : ℚ) (h : usable b (v/2)) : (v:ℝ) ∈ Icc 0 (uniformError 1) := by
    have z := (Rat.cast_lt (K:=ℝ)).mpr h.1
    have t := (Rat.cast_lt (K:=ℝ)).mpr h.2.1
    push_cast at z t
    change 0 ≤ (v:ℝ) ∧ (v:ℝ) ≤ uniformError 1
    rw [show uniformError 1 = 2/3 by norm_num [uniformError]]
    constructor <;> linarith only [z,t]
  have ml := hb l hl
  have mu := hb (l+1/100000) hu
  push_cast at mu
  have hdom : tableQ r ∈ curveRange 1 := by
    constructor
    · exact (phi_maps_to_curveRange 1 ml).1.trans hL
    · exact hU.le.trans (phi_maps_to_curveRange 1 mu).2
  have hbnd := phiInverse_mem 1 _ hdom
  rw [← phi_phiInverse 1 _ hdom] at hL hU
  exact ⟨hx,hqLo,hqHi,hdom,((phi_strictMono 1).le_iff_le ml hbnd).mp hL,
    ((phi_strictMono 1).lt_iff_lt hbnd mu).mp hU⟩

/-- The endpoint r=0 has a non-rational linear bound. Its displayed five-place floor is exact. -/
theorem cyclic_table_zero_floor : 26527 / 100000 ≤ tableQ 0 ∧ tableQ 0 < 26528 / 100000 := by
  obtain ⟨_, _, hqZero, _⟩ := cyclic_table_endpoints
  rw [hqZero]
  have h := rational_log_bounds 24 (y:=3) (by norm_num)
  have hl : (26527/100000:ℚ) ≤ logLower 24 3 -5/6 := by decide +kernel
  have hu : logUpper 24 3-5/6 < (26528/100000:ℚ) := by decide +kernel
  have hl' := (Rat.cast_le (K:=ℝ)).mpr hl
  have hu' := (Rat.cast_lt (K:=ℝ)).mpr hu
  push_cast at h hl' hu'
  constructor <;> linarith [h.1,h.2]

end Papers.arxiv_2611_30220.TernaryIntervals
