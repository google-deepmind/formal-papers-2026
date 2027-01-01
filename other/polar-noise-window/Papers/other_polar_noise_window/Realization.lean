/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, A Sharp Noise Window for Polar Filtering (28 December 2026).
https://hexagonmath.org/2612.10473
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Adapted from the author's Apache-2.0 Lean companion at revision
f06f1b53e7cf86419853ef92a98382425479cbe9 in https://github.com/SamPetkov/polar-noise-window.
Changes include module boundaries, imports, namespaces, visibility and documentation.
-/

public import Papers.other_polar_noise_window.Spectrum

/-!
# Sharpness for every dimension at least three

In Sections 4 and 5 a reflection places the normalized constant vector, up to sign, in
one column of the eigenbasis. The resulting inputs have unit norm and attain the
factor nine. The map-noise experiment also attains the unrestricted minimum at noise one.
-/

namespace Papers.other_polar_noise_window

@[expose] public section

namespace Realization
open Matrix MeasureTheory Risk
open SpectralTight.Unweighted (m m₂ mneg x)
noncomputable section

variable {T : ℕ}

private lemma sum_one_exception (p : Fin T) (a b : ℝ) (f : ℝ → ℝ) :
    (∑ i : Fin T, f (if i = p then a else b)) = f a + ((T : ℝ) - 1) * f b := by
  calc
    _ = ∑ i : Fin T, (f b + if i = p then f a - f b else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = p
      · rw [ite_eq_left hi, ite_eq_left hi]
        ring
      · rw [ite_eq_right hi, ite_eq_right hi, add_zero]
    _ = _ := by
      have h : (∑ i : Fin T, if i = p then f a - f b else 0) = f a - f b := by simp
      rw [Finset.sum_add_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring

private lemma dim_pos (p : Fin T) : (0 : ℝ) < T :=
  Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le p.val) p.isLt)

private lemma top_large (hT : 3 ≤ T) : 1 < (T : ℝ) - 1 := by
  have ht : (3 : ℝ) ≤ T := by simpa using (Nat.cast_le.mpr hT : ((3 : ℕ) : ℝ) ≤ T)
  linarith

/-- Normal vector used in the reflection defining the orthogonal frame. -/
def normal (p i : Fin T) : ℝ := if i = p then Real.sqrt T + 1 else 1

private lemma normal_norm (p : Fin T) :
    dotProduct (normal p) (normal p) = 2 * (Real.sqrt T * (Real.sqrt T + 1)) := by
  unfold dotProduct normal
  rw [sum_one_exception p (Real.sqrt T + 1) 1 (fun t => t * t)]
  have he := Real.sq_sqrt (dim_pos p).le
  linarith only [he]

/-- Reflection with normal vector equal to the all-ones vector plus
√T times the p-th standard basis vector. -/
def frame (p : Fin T) : Matrix (Fin T) (Fin T) ℝ :=
  1 - (1 / (Real.sqrt T * (Real.sqrt T + 1))) • vecMulVec (normal p) (normal p)

theorem frame_orthogonal (p : Fin T) :
    (frame p)ᵀ * frame p = 1 ∧ frame p * (frame p)ᵀ = 1 := by
  let C := Real.sqrt T * (Real.sqrt T + 1)
  let B := (1 / C) • vecMulVec (normal p) (normal p)
  have hc : 0 < C := mul_pos (Real.sqrt_pos.mpr (dim_pos p))
    (add_pos (Real.sqrt_pos.mpr (dim_pos p)) zero_lt_one)
  have hk : (1 / C) * (2 * C) = 2 := by
    rw [div_mul_eq_mul_div, one_mul, mul_div_cancel_right₀ _ hc.ne']
  have hv : dotProduct (normal p) (normal p) = 2 * C := normal_norm p
  have hb : B * B = B + B := by
    unfold B
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hv, vecMulVec_smul,
      smul_smul (1 / C) (2 * C), hk, two_smul ℝ, smul_add]
  have ht : (frame p)ᵀ = frame p := by
    unfold frame
    rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  have he : frame p * frame p = 1 := by
    change (1 - B) * (1 - B) = 1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hb]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [ht]
  exact ⟨he, he⟩

theorem frame_column (p i : Fin T) : frame p i p = -(1 / Real.sqrt T) := by
  have hs := Real.sqrt_pos.mpr (dim_pos p)
  have hp : normal p p = Real.sqrt T + 1 := by simp [normal]
  unfold frame
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, hp, div_mul_eq_mul_div, one_mul,
    mul_div_mul_right _ _ (add_pos hs zero_lt_one).ne']
  by_cases hi : i = p
  · rw [ite_eq_left hi, hi, hp, add_div, div_self hs.ne']
    ring
  · rw [ite_eq_right hi, normal, ite_eq_right hi, zero_sub]

/-- Unit diagonal and constant off-diagonal entries. -/
def equicorrelation (T : ℕ) (r : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j => if i = j then 1 else r

private lemma conjugate_entry (p i j : Fin T) (a b : ℝ) :
    (frame p * diagonal (fun k => if k = p then a else b) * (frame p)ᵀ) i j =
      b * (1 : Matrix (Fin T) (Fin T) ℝ) i j + (a - b) / T := by
  let Q := frame p
  have hsum : ∑ k, Q i k * Q j k = (1 : Matrix (Fin T) (Fin T) ℝ) i j := by
    change (frame p * (frame p)ᵀ) i j = _
    rw [(frame_orthogonal p).2]
  have hcol : Q i p * Q j p = 1 / T := by
    unfold Q
    rw [frame_column, frame_column, neg_mul_neg, ← sq, div_pow, one_pow,
      Real.sq_sqrt (dim_pos p).le]
  have hslot : (∑ k : Fin T, if k = p then (a - b) * (Q i p * Q j p) else 0) =
      (a - b) * (Q i p * Q j p) := by simp
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]
  calc
    _ = ∑ k, (b * (Q i k * Q j k) + if k = p then (a - b) * (Q i p * Q j p) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold Q
      by_cases hk : k = p
      · rw [ite_eq_left hk, ite_eq_left hk, hk]
        ring
      · rw [ite_eq_right hk, ite_eq_right hk]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, hslot, ← Finset.mul_sum, hsum, hcol,
        ← mul_div_assoc, mul_one]

/-- Diagonalization for every real correlation parameter. -/
theorem equicorrelation_spectrum (p : Fin T) (r : ℝ) :
    equicorrelation T r = frame p *
      diagonal (fun k => if k = p then 1 + ((T : ℝ) - 1) * r else 1 - r) * (frame p)ᵀ := by
  have h : (1 + ((T : ℝ) - 1) * r - (1 - r)) / T = r := by
    rw [div_eq_iff (dim_pos p).ne']
    ring
  ext i j
  rw [conjugate_entry, h, Matrix.one_apply]
  unfold equicorrelation
  rw [Matrix.of_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]
    ring
  · rw [ite_eq_right hij, ite_eq_right hij, mul_zero, zero_add]

/-- Off-diagonal correlation for the sharp design in Section 4. -/
def critical (T : ℕ) : ℝ := ((T : ℝ) - 2) / ((T : ℝ) - 1)

/-- The two eigenvalues of the sharp design, indexed with multiplicity. -/
def levels (p i : Fin T) : ℝ := if i = p then (T : ℝ) - 1 else 1 / ((T : ℝ) - 1)

/-- The actual matrix of T unit input columns in dimension T. -/
def inputs (p : Fin T) : Matrix (Fin T) (Fin T) ℝ :=
  diagonal (fun i => Real.sqrt (levels p i)) * (frame p)ᵀ

theorem critical_bounds (hT : 3 ≤ T) : 0 < critical T ∧ critical T < 1 := by
  have ht := top_large hT
  have hp := lt_trans zero_lt_one ht
  unfold critical
  exact ⟨div_pos (by linarith) hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

theorem levels_pos (hT : 3 ≤ T) (p : Fin T) : ∀ i, 0 < levels p i := by
  have hp := lt_trans zero_lt_one (top_large hT)
  intro i
  unfold levels
  split
  · exact hp
  · exact div_pos zero_lt_one hp

/-- The identity matrix serves as both the target and the left singular frame. -/
theorem identity_orthogonal (T : ℕ) :
    (1 : Matrix (Fin T) (Fin T) ℝ)ᵀ * 1 = 1 := by
  rw [transpose_one, Matrix.one_mul]

theorem inputs_svd (p : Fin T) :
    inputs p = (1 : Matrix (Fin T) (Fin T) ℝ) *
      diagonal (fun i => Real.sqrt (levels p i)) * (frame p)ᵀ := by
  unfold inputs
  rw [Matrix.one_mul]

theorem inputs_gram (hT : 3 ≤ T) (p : Fin T) :
    (inputs p)ᵀ * inputs p = equicorrelation T (critical T) := by
  have hp := lt_trans zero_lt_one (top_large hT)
  have hI := identity_orthogonal T
  have htop : 1 + ((T : ℝ) - 1) * critical T = (T : ℝ) - 1 := by
    unfold critical
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  have hbottom : 1 - critical T = 1 / ((T : ℝ) - 1) := by
    unfold critical
    field_simp
    ring
  rw [Spectrum.gram_diagonalization hI (inputs_svd p) (levels_pos hT p),
    equicorrelation_spectrum p]
  simp only [htop, hbottom]
  rfl

/-- The input Gram matrix has trace `T` and differs from the identity. -/
theorem gram_regular (hT : 3 ≤ T) (p : Fin T) :
    trace ((inputs p)ᵀ * inputs p) = (T : ℝ) ∧ (inputs p)ᵀ * inputs p ≠ 1 := by
  rw [inputs_gram hT p]
  constructor
  · simp [Matrix.trace, equicorrelation]
  · let i : Fin T := ⟨0, by omega⟩
    let j : Fin T := ⟨1, by omega⟩
    have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    intro he
    have h := congrArg (fun M : Matrix (Fin T) (Fin T) ℝ => M i j) he
    simp only [equicorrelation, Matrix.of_apply, Matrix.one_apply, ite_eq_right hij] at h
    exact (critical_bounds hT).1.ne' h

private lemma normalized (hT : 3 ≤ T) (p : Fin T) :
    (∑ i, levels p i = (T : ℝ)) ∧ ∃ i j, levels p i ≠ levels p j := by
  obtain ⟨hQ, hQ'⟩ := frame_orthogonal p
  obtain ⟨htr, hne⟩ := gram_regular hT p
  exact Spectrum.gram_hypotheses (identity_orthogonal T) hQ hQ'
    (inputs_svd p) (levels_pos hT p) htr hne

private lemma root_cancel {a : ℝ} (ha : 0 < a) : a * (1 / Real.sqrt a) = Real.sqrt a := by
  rw [← mul_div_assoc, mul_one, div_eq_iff (Real.sqrt_pos.mpr ha).ne', ← sq, Real.sq_sqrt ha.le]

private lemma root_moment (hT : 3 ≤ T) (p : Fin T) :
    m (levels p) ^ 2 = 4 * ((T : ℝ) - 1) / (T : ℝ) ^ 2 := by
  have ha := lt_trans zero_lt_one (top_large hT)
  unfold m x levels
  rw [sum_one_exception p _ _ Real.sqrt, Real.sqrt_div zero_le_one, Real.sqrt_one,
    root_cancel ha, ← two_mul, div_pow, mul_pow, Real.sq_sqrt ha.le]
  ring

private lemma two_moments (hT : 3 ≤ T) (p : Fin T) :
    m₂ (levels p) = ((T : ℝ) ^ 2 - 3 * T + 3) / ((T : ℝ) - 1) ∧
    mneg (levels p) = m₂ (levels p) := by
  have ht := dim_pos p
  have ha := lt_trans zero_lt_one (top_large hT)
  unfold m₂ mneg levels
  rw [sum_one_exception p _ _ (fun t => t ^ 2), sum_one_exception p _ _ (fun t => 1 / t)]
  constructor
  · field_simp
    ring
  · rw [one_div_one_div]
    field_simp
    ring

/-- The window of the realized spectrum has endpoints 1/3 and 3. -/
theorem sharp_endpoints (hT : 3 ≤ T) (p : Fin T) :
    nuTsvJls (levels p) = 1 / 3 ∧ nuTaTsv (levels p) = 3 ∧
    nuTaTsv (levels p) / nuTsvJls (levels p) = 9 := by
  have ht := dim_pos p
  have ha := lt_trans zero_lt_one (top_large hT)
  obtain ⟨hs, hnc⟩ := normalized hT p
  have hd := sub_pos.mpr (m_sq_lt_one T (levels p) (Nat.cast_pos.mp ht)
    (levels_pos hT p) hs hnc)
  obtain ⟨h2, hn⟩ := two_moments hT p
  have he : m (levels p) ^ 2 * m₂ (levels p) - 1 = 3 * (1 - m (levels p) ^ 2) := by
    rw [root_moment hT p, h2]
    field_simp
    ring
  have hlo : nuTsvJls (levels p) = 1 / 3 := by
    unfold nuTsvJls
    have hthree : (0 : ℝ) < 3 := by norm_num
    rw [hn, he, div_eq_div_iff (mul_pos hthree hd).ne' hthree.ne']
    ring
  have hhi : nuTaTsv (levels p) = 3 := by
    unfold nuTaTsv
    rw [he, mul_div_cancel_right₀ _ hd.ne']
  exact ⟨hlo, hhi, by rw [hhi, hlo]; norm_num⟩

/-- At the geometric midpoint the polar rule attains Wiener risk.
Task Arithmetic and least squares tie with each other. -/
theorem midpoint (hT : 3 ≤ T) (p : Fin T) :
    tsvRiskStar (levels p) 1 = Law.wienerRisk (levels p) 1 ∧
    Law.wienerRisk (levels p) 1 = 1 - 2 * ((T : ℝ) - 1) / (T : ℝ) ^ 2 ∧
    taRiskStar (levels p) 1 = jlsRiskStar (levels p) 1 := by
  have ht := dim_pos p
  have ha := lt_trans zero_lt_one (top_large hT)
  have hw : Law.wienerRisk (levels p) 1 = 1 - 2 * ((T : ℝ) - 1) / (T : ℝ) ^ 2 := by
    have hh : 1 / ((T : ℝ) - 1) + 1 = (T : ℝ) / ((T : ℝ) - 1) := by
      field_simp
      ring
    unfold Law.wienerRisk levels
    rw [sum_one_exception p _ _ (fun t => 1 / (t + 1)), sub_add_cancel, hh, one_div_div]
    field_simp
    ring
  refine ⟨?_, hw, ?_⟩
  · unfold tsvRiskStar
    rw [hw, root_moment hT p]
    ring
  · unfold taRiskStar jlsRiskStar
    rw [(two_moments hT p).2, one_mul, add_comm (m₂ (levels p)) 1]

/-- At the critical correlation the Wiener match occurs only at unit noise. -/
theorem wiener_match (hT : 3 ≤ T) (p : Fin T) {ν : ℝ} (hν : 0 < ν) :
    tsvRiskStar (levels p) ν = Law.wienerRisk (levels p) ν ↔ ν = 1 := by
  constructor
  · intro he
    have ht : 0 < T := Nat.cast_pos.mp (dim_pos p)
    have hl := levels_pos hT p
    obtain ⟨hs, hnc⟩ := normalized hT p
    have hq : ∃ q, q ≠ p := by
      obtain ⟨i, j, hij⟩ := hnc
      by_cases hi : i = p
      · exact ⟨j, fun hj => hij (congrArg (levels p) (hi.trans hj.symm))⟩
      · exact ⟨i, hi⟩
    obtain ⟨q, hqp⟩ := hq
    let α := tsvAlphaStar (levels p) ν
    have hα : 0 < α := div_pos (SpectralTight.Unweighted.m_pos T _ ht hl)
      (add_pos zero_lt_one hν)
    have hatt := (spectralRisk_tsv_min T (levels p) ν ht hl hs hν).1
    have hg := (Law.wiener_optimal ht hl hν (tsvFilter α)).2.mp (hatt.trans he)
    have hf (i : Fin T) : α * (levels p i + ν) = Real.sqrt (levels p i) := by
      have h := hg i
      unfold tsvFilter Law.wienerFilter at h
      rwa [div_eq_div_iff (Real.sqrt_pos.mpr (hl i)).ne' (add_pos (hl i) hν).ne', one_mul] at h
    let a := (T : ℝ) - 1
    have ha : 1 < a := top_large hT
    have hp := lt_trans zero_lt_one ha
    have h1 : α * (a + ν) = Real.sqrt a := by
      have h := hf p
      rwa [levels, ite_eq_left rfl] at h
    have h2 : α * (1 / a + ν) = 1 / Real.sqrt a := by
      have h := hf q
      rwa [levels, ite_eq_right hqp, Real.sqrt_div zero_le_one, Real.sqrt_one] at h
    have h3 : α * (1 + a * ν) = Real.sqrt a := by
      calc
        _ = a * (α * (1 / a + ν)) := by
          rw [mul_left_comm a α, mul_add a, mul_div_cancel₀ _ hp.ne']
        _ = _ := by rw [h2, root_cancel hp]
    have hh := mul_left_cancel₀ hα.ne' (h1.trans h3.symm)
    have hz : (a - 1) * (ν - 1) = 0 := by linarith only [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_pos.mpr ha).ne')
  · rintro rfl
    exact (midpoint hT p).1

/-- Explicit existence for every task count, including a full orthogonal
eigenbasis and the actual matrix of inputs. -/
theorem critical_realization (hT : 3 ≤ T) :
    ∃ (p : Fin T) (V Q : Matrix (Fin T) (Fin T) ℝ),
      Vᵀ * V = equicorrelation T (critical T) ∧
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      V = diagonal (fun i => Real.sqrt (levels p i)) * Qᵀ ∧
      Vᵀ * V = Q * diagonal (levels p) * Qᵀ ∧
      (∀ i, 0 < levels p i) ∧
      nuTsvJls (levels p) = 1 / 3 ∧ nuTaTsv (levels p) = 3 ∧
      nuTaTsv (levels p) / nuTsvJls (levels p) = 9 := by
  let p : Fin T := ⟨0, by omega⟩
  obtain ⟨hQ, hQ'⟩ := frame_orthogonal p
  have hg := Spectrum.gram_diagonalization (identity_orthogonal T)
    (inputs_svd p) (levels_pos hT p)
  exact ⟨p, inputs p, frame p, inputs_gram hT p, hQ, hQ', rfl, hg, levels_pos hT p,
    sharp_endpoints hT p⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Matrix prediction risk with the identity output frame and the explicit
equicorrelated inputs. -/
def loss (p : Fin T) (μ : Measure Ω) (E : Ω → Matrix (Fin T) (Fin T) ℝ) :=
  Law.weightRisk μ E 1 (inputs p) 1 (levels p)

/-- The sharp interval and midpoint conclusions for the realized experiment
hold for every probability law satisfying the two matrix moments. -/
theorem realized_window (hT : 3 ≤ T) (p : Fin T)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Ω → Matrix (Fin T) (Fin T) ℝ)
    {ν : ℝ} (hν : 0 < ν) (he : Law.HasMean μ E 0)
    (hc : Law.HasMean μ (fun ω => (E ω)ᵀ * E ω)
      (ν • (1 : Matrix (Fin T) (Fin T) ℝ))) :
    Spectrum.window (loss p μ E) (levels p) ν ∧
    (((∀ α, loss p μ E (tsvFilter (tsvAlphaStar (levels p) ν)) < loss p μ E (jlsFilter α)) ∧
      (∀ α, loss p μ E (tsvFilter (tsvAlphaStar (levels p) ν)) < loss p μ E (taFilter α))) ↔
      1 / 3 < ν ∧ ν < 3) ∧
    (loss p μ E (tsvFilter (tsvAlphaStar (levels p) ν)) =
      loss p μ E (Law.wienerFilter ν) ↔ ν = 1) ∧
    (ν = 1 →
      loss p μ E (tsvFilter (tsvAlphaStar (levels p) ν)) =
        1 - 2 * ((T : ℝ) - 1) / (T : ℝ) ^ 2 ∧
      loss p μ E (taFilter (taAlphaStar (levels p) ν)) =
        loss p μ E (jlsFilter (jlsAlphaStar (levels p) ν))) := by
  obtain ⟨hQ, hQ'⟩ := frame_orthogonal p
  obtain ⟨htr, hne⟩ := gram_regular hT p
  have hI := identity_orthogonal T
  have hl := levels_pos hT p
  have hw : Spectrum.window (loss p μ E) (levels p) ν :=
    Spectrum.weight_window μ E 1 (inputs p) 1 (frame p) (levels p) ν
      hI hI hQ hQ' (inputs_svd p) hl htr hne hν he hc
  have hwin : loss p μ E (Law.wienerFilter ν) = Law.wienerRisk (levels p) ν := by
    unfold loss
    rw [Law.weightRisk_eq_spectralRisk μ E 1 (inputs p) 1 (frame p) (levels p) ν
      hI hI hQ hQ' (inputs_svd p) hl he hc]
    exact Law.wiener_attains (Nat.cast_pos.mp (dim_pos p)) hl hν
  refine ⟨hw, ?_⟩
  obtain ⟨hta, hpol, hjls, _, _, hiff, _, _⟩ := hw
  obtain ⟨hlo, hhi, _⟩ := sharp_endpoints hT p
  rw [hlo, hhi] at hiff
  refine ⟨hiff, ?_, ?_⟩
  · rw [hpol.1, hwin]
    exact wiener_match hT p hν
  · intro hn
    rw [hpol.1, hta.1, hjls.1, hn]
    obtain ⟨hp, hwien, htie⟩ := midpoint hT p
    exact ⟨hp.trans hwien, htie⟩

end
end Realization

end

end Papers.other_polar_noise_window
