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

public import Papers.other_polar_noise_window.Risk
public import Papers.other_polar_noise_window.Law

/-!
# Theorem 2.1 for noisy maps and noisy inputs

Given a thin singular value decomposition with positive singular values, the trace and
nonidentity hypotheses on the input Gram matrix yield the mean and nonconstancy
conditions. The equality criterion counts the two levels with multiplicity.
-/

namespace Papers.other_polar_noise_window

@[expose] public section

namespace Spectrum
open Matrix MeasureTheory Risk
open SpectralTight.Unweighted (x c w x_pos x_sq w_sum sum_w_mul_x sum_w_div_x)
noncomputable section

variable {T m d : ℕ} {lam : Fin T → ℝ} {ν : ℝ}

/-- The number of occurrences of a spectral value, including multiplicity. -/
def count (lam : Fin T → ℝ) (a : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => lam i = a)).card

private lemma large_level (hs : ∑ i, lam i = (T : ℝ)) (hnc : ∃ i j, lam i ≠ lam j) :
    ∃ i, 1 < lam i := by
  by_contra h
  have hb (i : Fin T) : lam i ≤ 1 := le_of_not_gt fun hi => h ⟨i, hi⟩
  obtain ⟨i, j, hij⟩ := hnc
  have hl : ∃ k ∈ Finset.univ, lam k < 1 := by
    by_cases hi : lam i = 1
    · exact ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hb j) (fun hj => hij (hi.trans hj.symm))⟩
    · exact ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hb i) hi⟩
  have he : ∑ k, lam k < ∑ _k : Fin T, (1 : ℝ) :=
    Finset.sum_lt_sum (fun k _ => hb k) hl
  rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at he
  exact lt_irrefl _ he

/-- Normalization forces a specific ratio of the two integer multiplicities. -/
theorem reciprocal_counts {a : ℝ} (ha : 1 < a) (hs : ∑ i, lam i = (T : ℝ))
    (hpair : ∀ i, lam i = a ∨ lam i = 1 / a) :
    (count lam (1 / a) : ℝ) = a * count lam a := by
  have hp := lt_trans zero_lt_one ha
  have hne : a ≠ 1 / a := by
    intro he
    have h := (eq_div_iff hp.ne').mp he
    have ht := mul_lt_mul_of_pos_left ha hp
    linarith only [ha, ht, h]
  have hi (i : Fin T) : a * (lam i - 1) =
      (if lam i = a then a * (a - 1) else 0) - (if lam i = 1 / a then a - 1 else 0) := by
    rcases hpair i with h | h
    · have hnot : lam i ≠ 1 / a := fun he => hne (h.symm.trans he)
      rw [ite_eq_left h, ite_eq_right hnot, h, sub_zero]
    · have hnot : lam i ≠ a := fun he => hne (he.symm.trans h)
      rw [ite_eq_left h, ite_eq_right hnot, h]
      field_simp
      ring
  have he : ∑ i, a * (lam i - 1) =
      ∑ i, ((if lam i = a then a * (a - 1) else 0) - (if lam i = 1 / a then a - 1 else 0)) :=
    Finset.sum_congr rfl fun i _ => hi i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self, mul_zero, Finset.sum_sub_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at he
  have hz : ((count lam (1 / a) : ℝ) - a * count lam a) * (a - 1) = 0 := by
    unfold count
    linarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_pos.mpr ha).ne')

private lemma same_sum {y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h : y + 1 / y = z + 1 / z) : y ^ 2 = z ^ 2 ∨ y ^ 2 = 1 / z ^ 2 := by
  have hp : (y - z) * (y * z - 1) = 0 := by
    field_simp at h
    linarith only [h]
  rcases mul_eq_zero.mp hp with he | he
  · exact Or.inl (congrArg (fun u : ℝ => u ^ 2) (sub_eq_zero.mp he))
  · right
    rw [eq_div_iff (pow_pos hz 2).ne', ← mul_pow, sub_eq_zero.mp he, one_pow]

/-- At equality the two eigenvalues are reciprocal. The high-to-low count
ratio is the reciprocal of the high eigenvalue (a = u² in the paper). -/
def balanced (lam : Fin T → ℝ) : Prop :=
  ∃ a : ℝ, 1 < a ∧ (∃ i, lam i = a) ∧ (∃ i, lam i = 1 / a) ∧
    (∀ i, lam i = a ∨ lam i = 1 / a) ∧ (count lam (1 / a) : ℝ) = a * count lam a

theorem nine_iff_balanced (hl : ∀ i, 0 < lam i) (hs : ∑ i, lam i = (T : ℝ))
    (hnc : ∃ i j, lam i ≠ lam j) :
    nuTaTsv lam / nuTsvJls lam = 9 ↔ balanced lam := by
  obtain ⟨j, hj⟩ := large_level hs hnc
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  rw [threshold_ratio_eq_nine_iff T lam hT hl hs hnc]
  constructor
  · intro he
    have hx := x_pos T lam hl
    have hp (i : Fin T) : lam i = lam j ∨ lam i = 1 / lam j := by
      have h := same_sum (hx i) (hx j) ((he i).trans (he j).symm)
      rwa [x_sq T lam hl i, x_sq T lam hl j] at h
    refine ⟨lam j, hj, ⟨j, rfl⟩, ?_, hp, reciprocal_counts hj hs hp⟩
    by_contra hn
    have hh (i : Fin T) := (hp i).resolve_right (fun h => hn ⟨i, h⟩)
    obtain ⟨i, k, hik⟩ := hnc
    exact hik ((hh i).trans (hh k).symm)
  · rintro ⟨a, _, _, _, hp, _⟩
    have he (i : Fin T) : x lam i + 1 / x lam i = Real.sqrt a + 1 / Real.sqrt a := by
      unfold x
      rcases hp i with h | h
      · rw [h]
      · rw [h, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div, add_comm]
    intro i
    calc
      _ = Real.sqrt a + 1 / Real.sqrt a := he i
      _ = ∑ k, w lam k * (Real.sqrt a + 1 / Real.sqrt a) := by
        rw [← Finset.sum_mul, w_sum T lam hT hl, one_mul]
      _ = ∑ k, (w lam k * x lam k + w lam k / x lam k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← he k, mul_add, ← mul_div_assoc, mul_one]
      _ = 2 * c lam := by
        rw [Finset.sum_add_distrib, sum_w_mul_x T lam hT hl hs, sum_w_div_x T lam hT hl,
          two_mul]

/-- The diagonalization of the Gram matrix follows from the supplied SVD. -/
theorem gram_diagonalization {V P : Matrix (Fin d) (Fin T) ℝ}
    {Q : Matrix (Fin T) (Fin T) ℝ} (hP : Pᵀ * P = 1)
    (hV : V = P * diagonal (fun i => Real.sqrt (lam i)) * Qᵀ)
    (hl : ∀ i, 0 < lam i) :
    Vᵀ * V = Q * diagonal lam * Qᵀ := by
  let D := diagonal (fun i => Real.sqrt (lam i))
  have hd : D * D = diagonal lam := by
    unfold D
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    exact (sq (Real.sqrt (lam i))).symm.trans (Real.sq_sqrt (hl i).le)
  calc
    _ = Q * (D * ((Pᵀ * P) * (D * Qᵀ))) := by
      rw [hV]
      simp only [D, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    _ = _ := by
      rw [hP, Matrix.one_mul, ← Matrix.mul_assoc D D Qᵀ, hd, Matrix.mul_assoc]

/-- Trace normalization and a Gram matrix different from the identity give
exactly the hypotheses needed in the nontrivial spectral comparison. -/
theorem gram_hypotheses {V P : Matrix (Fin d) (Fin T) ℝ}
    {Q : Matrix (Fin T) (Fin T) ℝ}
    (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hV : V = P * diagonal (fun i => Real.sqrt (lam i)) * Qᵀ)
    (hl : ∀ i, 0 < lam i) (htr : trace (Vᵀ * V) = (T : ℝ)) (hne : Vᵀ * V ≠ 1) :
    (∑ i, lam i = (T : ℝ)) ∧ ∃ i j, lam i ≠ lam j := by
  have hg := gram_diagonalization hP hV hl
  have hs : ∑ i, lam i = (T : ℝ) := by
    rwa [hg, trace_mul_comm _ Qᵀ, ← Matrix.mul_assoc, hQ, Matrix.one_mul,
      trace_diagonal] at htr
  refine ⟨hs, ?_⟩
  have hT : 0 < T := by
    apply Nat.pos_of_ne_zero
    intro ht
    subst T
    apply hne
    ext i j
    exact Fin.elim0 i
  by_contra h
  let j : Fin T := ⟨0, hT⟩
  have hc (i : Fin T) : lam i = lam j := by
    by_contra hi
    exact h ⟨i, j, hi⟩
  have hsum : ∑ _i : Fin T, lam j = (T : ℝ) := by
    calc
      _ = ∑ i, lam i := Finset.sum_congr rfl fun i _ => (hc i).symm
      _ = _ := hs
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hj : lam j = 1 := mul_left_cancel₀ (Nat.cast_pos.mpr hT : (0 : ℝ) < T).ne'
    (hsum.trans (mul_one _).symm)
  have he : lam = fun _ => 1 := funext fun i => (hc i).trans hj
  apply hne
  rw [hg, he, diagonal_one, Matrix.mul_one, hQ']

/-- The multiplier a uniquely minimizes the loss over this family and
the attained risk is b. -/
def minimum (R : (ℝ → ℝ) → ℝ) (family : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  R (family a) = b ∧ (∀ α, b ≤ R (family α)) ∧ (∀ α, R (family α) = b ↔ α = a)

/-- The three optimal fits, direct strict comparisons with all global
multipliers, and the sharp width including the multiplicity criterion. -/
def window (R : (ℝ → ℝ) → ℝ) (lam : Fin T → ℝ) (ν : ℝ) : Prop :=
  minimum R taFilter (taAlphaStar lam ν) (taRiskStar lam ν) ∧
  minimum R tsvFilter (tsvAlphaStar lam ν) (tsvRiskStar lam ν) ∧
  minimum R jlsFilter (jlsAlphaStar lam ν) (jlsRiskStar lam ν) ∧
  0 < nuTsvJls lam ∧ 0 < nuTaTsv lam ∧
  (((∀ α, R (tsvFilter (tsvAlphaStar lam ν)) < R (jlsFilter α)) ∧
    (∀ α, R (tsvFilter (tsvAlphaStar lam ν)) < R (taFilter α))) ↔
    nuTsvJls lam < ν ∧ ν < nuTaTsv lam) ∧
  9 ≤ nuTaTsv lam / nuTsvJls lam ∧
  (nuTaTsv lam / nuTsvJls lam = 9 ↔ balanced lam)

private lemma transfer_window {R : (ℝ → ℝ) → ℝ}
    (hl : ∀ i, 0 < lam i) (hs : ∑ i, lam i = (T : ℝ))
    (hnc : ∃ i j, lam i ≠ lam j) (hν : 0 < ν)
    (hr : ∀ g, R g = Risk.spectralRisk lam ν g) :
    window R lam ν := by
  have hT : 0 < T := by
    obtain ⟨i, _, _⟩ := hnc
    exact Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  rw [show R = Risk.spectralRisk lam ν from funext hr]
  obtain ⟨hta, htsv, hjls, hlo, hhi, _, _, hiff, hratio⟩ :=
    four_regime_risk_bridge T lam ν hT hl hs hnc hν
  refine ⟨hta, htsv, hjls, hlo, hhi, ?_, hratio, nine_iff_balanced hl hs hnc⟩
  simp only [htsv.1]
  constructor
  · rintro ⟨hj, ha⟩
    apply hiff.mp
    have hj' := hj (jlsAlphaStar lam ν)
    have ha' := ha (taAlphaStar lam ν)
    rw [hjls.1] at hj'
    rw [hta.1] at ha'
    exact ⟨hj', ha'⟩
  · intro h
    obtain ⟨hj, ha⟩ := hiff.mpr h
    exact ⟨fun α => lt_of_lt_of_le hj (hjls.2.1 α), fun α => lt_of_lt_of_le ha (hta.2.1 α)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete finite-spectrum window under general weight-noise laws. -/
theorem weight_window (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Matrix (Fin m) (Fin d) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (V P : Matrix (Fin d) (Fin T) ℝ)
    (Q : Matrix (Fin T) (Fin T) ℝ) (lam : Fin T → ℝ) (ν : ℝ)
    (hU : Uᵀ * U = 1) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hV : V = P * diagonal (fun i => Real.sqrt (lam i)) * Qᵀ)
    (hl : ∀ i, 0 < lam i) (htr : trace (Vᵀ * V) = (T : ℝ)) (hne : Vᵀ * V ≠ 1)
    (hν : 0 < ν) (he : Law.HasMean μ E 0)
    (hc : Law.HasMean μ (fun ω => (E ω)ᵀ * E ω)
      (ν • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    window (Law.weightRisk μ E U V P lam) lam ν := by
  obtain ⟨hs, hnc⟩ := gram_hypotheses hP hQ hQ' hV hl htr hne
  exact transfer_window hl hs hnc hν
    (Law.weightRisk_eq_spectralRisk μ E U V P Q lam ν hU hP hQ hQ' hV hl he hc)

/-- The same result for clean targets under input noise. Cross-task
dependence is unrestricted. -/
theorem input_window (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Matrix (Fin d) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (V P : Matrix (Fin d) (Fin T) ℝ)
    (Q : Matrix (Fin T) (Fin T) ℝ) (lam : Fin T → ℝ) (ν : ℝ)
    (hU : Uᵀ * U = 1) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hV : V = P * diagonal (fun i => Real.sqrt (lam i)) * Qᵀ)
    (hl : ∀ i, 0 < lam i) (htr : trace (Vᵀ * V) = (T : ℝ)) (hne : Vᵀ * V ≠ 1)
    (hν : 0 < ν) (hz : Law.HasMean μ Z 0)
    (hcol : ∀ (j : Fin T) (a b : Fin d),
      Integrable (fun ω => Z ω a j * Z ω b j) μ ∧
      (∫ ω, Z ω a j * Z ω b j ∂μ) =
        (ν / (T : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b) :
    window (Law.inputRisk μ Z U V P lam) lam ν := by
  obtain ⟨hs, hnc⟩ := gram_hypotheses hP hQ hQ' hV hl htr hne
  have hT : 0 < T := by
    obtain ⟨i, _, _⟩ := hnc
    exact Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  exact transfer_window hl hs hnc hν
    (Law.inputRisk_eq_spectralRisk μ Z U V P Q lam ν hU hP hQ hQ' hV hl hT hz hcol)

/-- The comparison holds almost everywhere under supplied conditional
weight-noise laws, with the three scalars chosen for the observed design. -/
theorem conditional_window {Θ : Type*} [MeasurableSpace Θ]
    (ρ : Measure Θ) (κ : Θ → Measure Ω) (E : Θ → Ω → Matrix (Fin m) (Fin d) ℝ)
    (U : Θ → Matrix (Fin m) (Fin T) ℝ) (V P : Θ → Matrix (Fin d) (Fin T) ℝ)
    (Q : Θ → Matrix (Fin T) (Fin T) ℝ) (lam : Θ → Fin T → ℝ) (hν : 0 < ν)
    (hdesign : ∀ᵐ θ ∂ρ, (U θ)ᵀ * U θ = 1 ∧ (P θ)ᵀ * P θ = 1 ∧
      (Q θ)ᵀ * Q θ = 1 ∧ Q θ * (Q θ)ᵀ = 1 ∧
      V θ = P θ * diagonal (fun i => Real.sqrt (lam θ i)) * (Q θ)ᵀ ∧
      (∀ i, 0 < lam θ i) ∧ trace ((V θ)ᵀ * V θ) = (T : ℝ) ∧ (V θ)ᵀ * V θ ≠ 1)
    (hlaw : ∀ᵐ θ ∂ρ, IsProbabilityMeasure (κ θ) ∧ Law.HasMean (κ θ) (E θ) 0 ∧
      Law.HasMean (κ θ) (fun ω => (E θ ω)ᵀ * E θ ω)
        (ν • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    ∀ᵐ θ ∂ρ, window (Law.weightRisk (κ θ) (E θ) (U θ) (V θ) (P θ) (lam θ)) (lam θ) ν := by
  apply (hdesign.and hlaw).mono
  intro θ h
  obtain ⟨⟨hU, hP, hQ, hQ', hV, hl, htr, hne⟩, hμ, he, hc⟩ := h
  let _ : IsProbabilityMeasure (κ θ) := hμ
  exact weight_window (κ θ) (E θ) (U θ) (V θ) (P θ) (Q θ) (lam θ) ν
    hU hP hQ hQ' hV hl htr hne hν he hc

end
end Spectrum

end

end Papers.other_polar_noise_window
