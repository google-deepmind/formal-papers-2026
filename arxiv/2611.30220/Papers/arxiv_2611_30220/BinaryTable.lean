/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.BinaryLogIntervals

/-! Exact rational witnesses for the binary entries in Table 1. -/
public section
noncomputable section
open Set
namespace Papers.arxiv_2611_30220.BinaryIntervals
open Papers.arxiv_2611_30220.LogEnclosure Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.Measurement Papers.arxiv_2611_30220.SmallOverlap

private theorem bound_between (s : Icc (0 : ℝ) 1) {l u : ℝ} (hl : l ∈ Icc 0 (uniformError 0))
    (hu : u ∈ Icc 0 (uniformError 0)) (hlo : phi 0 l ≤ conditionalCurve s)
    (hup : conditionalCurve s < phi 0 u) : l ≤ subentropyBound s ∧ subentropyBound s < u := by
  have hb := phiInverse_mem 0 _ (conditionalCurve_mem s)
  change subentropyBound s ∈ Icc 0 (uniformError 0) at hb
  rw [← phi_bound s] at hlo hup
  exact ⟨((phi_strictMono 0).le_iff_le hl hb).mp hlo,((phi_strictMono 0).lt_iff_lt hb hu).mp hup⟩

private theorem round_bound (n a b : ℕ) {s l u : ℚ}
    (hs : 0 < s) (hs1 : s < 1) (hlo : 0 < l) (hlu : l < u) (hu : u < 1 / 2)
    (ha : 1 ≤ 2 ^ a * ((1 - s) / 2)) (hb : 1 ≤ 2 ^ b * l) (hb' : 1 ≤ 2 ^ b * u)
    (hleft : phiHi n b l ≤ logLower n 2 - 1 / 2 - phiHi n a ((1 - s) / 2))
    (hright : logUpper n 2 - 1 / 2 - phiLo n a ((1 - s) / 2) < phiLo n b u) :
    ∀ h : (s : ℝ) ∈ Icc 0 1, (l : ℝ) ≤ subentropyBound ⟨s, h⟩ ∧ subentropyBound ⟨s, h⟩ < u := by
  intro h
  have hl := (binary_interval n b hlo (lt_trans hlu hu) hb).2
  have hr := (binary_interval n b (lt_trans hlo hlu) hu hb').1
  have hf := binary_interval n a (u:=(1-s)/2) (by linarith) (by linarith) ha
  have h2 := rational_log_bounds n (y:=2) (by norm_num)
  have ha' := (Rat.cast_le (K:=ℝ)).mpr hleft
  have hb'' := (Rat.cast_lt (K:=ℝ)).mpr hright
  have htop := phi_uniform_endpoint 0
  norm_num [uniformError,harmonic_succ,harmonic_zero] at htop
  have hc : (u:ℝ) < 1/2 := by
    have hc' : (u:ℝ) < ((1/2:ℚ):ℝ) := Rat.cast_lt.mpr hu
    simpa using hc'
  have hr0 : 0 < (l:ℝ) := by exact_mod_cast hlo
  have hlu' : (l:ℝ) < u := by exact_mod_cast hlu
  apply bound_between
  · norm_num [uniformError]; constructor <;> linarith
  · norm_num [uniformError]; constructor <;> linarith
  · unfold conditionalCurve
    push_cast at ha' hf h2
    linarith [hf.2,h2.1]
  · unfold conditionalCurve
    push_cast at hb'' hf h2
    linarith [hf.1,h2.2]

/-- The rational inputs and interval endpoints for one of the four interior rows of Table 1. -/
@[expose] def binaryRow (i : Fin 4) : ℚ × ℚ × ℚ × ℚ × ℕ × ℕ :=
  ![(1/4, 1588/100000, 1562/100000, 1097/100000, 2, 7),
    (1/2, 6699/100000, 6250/100000, 4957/100000, 2, 5),
    (4/5, 20000/100000, 16000/100000, 16664/100000, 4, 3),
    (19/20, 34388/100000, 22562/100000, 31592/100000, 6, 2)] i

private theorem row_data (i : Fin 4) :
    let (s, e, m, l, a, b) := binaryRow i
    let u := l+1/100000
    0 < s ∧ s < 1 ∧ 0 < l ∧ l < u ∧ u < 1/2 ∧
    1 ≤ 2^a*((1-s)/2) ∧ 1 ≤ 2^b*l ∧ 1 ≤ 2^b*u ∧
    phiHi 20 b l ≤ logLower 20 2 - 1/2 - phiHi 20 a ((1-s)/2) ∧
    logUpper 20 2 - 1/2 - phiLo 20 a ((1-s)/2) < phiLo 20 b u ∧
    m ≤ s^2/4 ∧ s^2/4 < m+1/100000 ∧
    0 < 1-2*(e+1/200000) ∧ (1-2*(e+1/200000))^2 < 1-s^2 ∧
    1-s^2 < (1-2*(e-1/200000))^2 := by
  fin_cases i <;> decide +kernel

/-- Every interior row has the stated nearest error and the two stated downward
roundings. The inverse bound is evaluated on its physical domain. -/
theorem binary_table_interior (i : Fin 4) :
    let (s, e, m, l, _, _) := binaryRow i
    ∃ hs : (s:ℝ) ∈ Icc 0 1, |errorCurve s - (e:ℝ)| < 1/200000 ∧
      (m:ℝ) ≤ (s:ℝ)^2/4 ∧ (s:ℝ)^2/4 < (m:ℝ)+1/100000 ∧
      (l:ℝ) ≤ subentropyBound ⟨s,hs⟩ ∧ subentropyBound ⟨s,hs⟩ < (l:ℝ)+1/100000 := by
  have data := row_data i
  generalize hrow : binaryRow i = row at data ⊢
  obtain ⟨s,e,m,l,a,b⟩ := row
  dsimp only at data ⊢
  obtain ⟨hs0,hs1,hl,hlu,hu,ha,hb,hb',hleft,hright,hm,hm',he,h₀,h₁⟩ := data
  have hs : (s:ℝ) ∈ Icc 0 1 := by
    exact ⟨(show 0 < (s:ℝ) by exact_mod_cast hs0).le,(show (s:ℝ) < 1 by exact_mod_cast hs1).le⟩
  have hi := round_bound 20 a b hs0 hs1 hl hlu hu ha hb hb' hleft hright hs
  have hpos : 0 < (1:ℝ)-2*((e:ℝ)+1/200000) := by simpa using (Rat.cast_lt (K:=ℝ)).mpr he
  have hsmall : ((1:ℝ)-2*((e:ℝ)+1/200000))^2 < 1-(s:ℝ)^2 := by
    simpa using (Rat.cast_lt (K:=ℝ)).mpr h₀
  have hlarge : 1-(s:ℝ)^2 < ((1:ℝ)-2*((e:ℝ)-1/200000))^2 := by
    simpa using (Rat.cast_lt (K:=ℝ)).mpr h₁
  have hn : 0 ≤ 1-(s:ℝ)^2 := by nlinarith [sq_nonneg ((1:ℝ)-2*((e:ℝ)+1/200000))]
  have hh := Real.sq_sqrt hn
  have hp := Real.sqrt_nonneg (1-(s:ℝ)^2)
  refine ⟨hs, ?_, ?_, ?_, hi.1, ?_⟩
  · unfold errorCurve
    rw [abs_lt]
    constructor <;> nlinarith
  · exact_mod_cast hm
  · simpa using (Rat.cast_lt (K:=ℝ)).mpr hm'
  · push_cast at hi
    exact hi.2

/-- The exact optimal error, fidelity bound and subentropy bound at both endpoints. -/
theorem binary_table_endpoints :
    errorCurve 0 = 0 ∧ errorCurve 1 = 1 / 2 ∧
    ((0 : ℝ) ^ 2 / 4 = 0 ∧ (1 : ℝ) ^ 2 / 4 = 1 / 4) ∧
    subentropyBound ⟨0, by norm_num⟩ = 0 ∧ subentropyBound ⟨1, by norm_num⟩ = 1 / 2 := by
  have he0 : errorCurve 0 = 0 := by norm_num [errorCurve]
  have he1 : errorCurve 1 = 1/2 := by norm_num [errorCurve]
  have b0 := bound_nonneg_le_error (⟨0,by norm_num⟩ : Icc (0:ℝ) 1)
  have hu : uniformError 0 = 1/2 := by norm_num [uniformError]
  refine ⟨he0,he1,by norm_num,le_antisymm (b0.2.trans he0.le) b0.1,?_⟩
  have hb := phi_bound (⟨1,by norm_num⟩ : Icc (0:ℝ) 1)
  have hcond : conditionalCurve 1 = phi 0 (1/2) := by norm_num [conditionalCurve,phi_zero]
  exact phi_preimage_unique 0 (phiInverse_mem 0 _ _) (by rw [hu]; norm_num) (hb.trans hcond)

end Papers.arxiv_2611_30220.BinaryIntervals
