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

public import Papers.other_polar_noise_window.Moments

/-!
# Scalar optimization and endpoints

In Sections 2–4 the three scalar rules are summation (`taFilter`), polar filtering
(`tsvFilter`) and least squares (`jlsFilter`). Completing each square gives its unique
optimal multiplier. The two strict comparisons determine an open interval whose
endpoints are positive and whose ratio is at least nine.
-/

namespace Papers.other_polar_noise_window

@[expose] public section

namespace Risk

open SpectralTight.Unweighted (x m m₂ mneg c w)

/-- Mean squared bias plus noise variance as in equation (3.1). -/
noncomputable def spectralRisk {T : ℕ} (lam : Fin T → ℝ) (nu : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∑ i, ((lam i * g (lam i) - 1) ^ 2 + nu * lam i * (g (lam i)) ^ 2)) / (T : ℝ)

/-- Linear Task Arithmetic (TA) constant spectral filter `g(l) = α`. -/
def taFilter (α : ℝ) : ℝ → ℝ := fun _ => α

/-- TSV / Polar inverse-square-root spectral filter `g(l) = α / √l`. -/
noncomputable def tsvFilter (α : ℝ) : ℝ → ℝ := fun l => α / Real.sqrt l

/-- RegMean / JLS reciprocal spectral filter `g(l) = α / l`. -/
noncomputable def jlsFilter (α : ℝ) : ℝ → ℝ := fun l => α / l

/-- Optimal global scalar for TA: `α_TA* = 1 / (m₂ + nu)`. -/
noncomputable def taAlphaStar {T : ℕ} (lam : Fin T → ℝ) (nu : ℝ) : ℝ :=
  1 / (m₂ lam + nu)

/-- Optimal global scalar for TSV / Polar: `α_TSV* = m / (1 + nu)`. -/
noncomputable def tsvAlphaStar {T : ℕ} (lam : Fin T → ℝ) (nu : ℝ) : ℝ :=
  m lam / (1 + nu)

/-- Optimal global scalar for RegMean / JLS: `α_JLS* = 1 / (1 + nu * mneg)`. -/
noncomputable def jlsAlphaStar {T : ℕ} (lam : Fin T → ℝ) (nu : ℝ) : ℝ :=
  1 / (1 + nu * mneg lam)

/-- Optimal scalar TA risk: `R_TA*(nu) = 1 - 1 / (m₂ + nu)`. -/
noncomputable def taRiskStar {T : ℕ} (lam : Fin T → ℝ) (nu : ℝ) : ℝ :=
  1 - 1 / (m₂ lam + nu)

/-- Optimal scalar TSV / Polar risk: `R_TSV*(nu) = 1 - m ^ 2 / (1 + nu)`. -/
noncomputable def tsvRiskStar {T : ℕ} (lam : Fin T → ℝ) (nu : ℝ) : ℝ :=
  1 - (m lam) ^ 2 / (1 + nu)

/-- Optimal scalar RegMean / JLS risk: `R_JLS*(nu) = 1 - 1 / (1 + nu * mneg)`. -/
noncomputable def jlsRiskStar {T : ℕ} (lam : Fin T → ℝ) (nu : ℝ) : ℝ :=
  1 - 1 / (1 + nu * mneg lam)

/-- Lower crossover threshold `nu_{TSV/JLS} = (1 - m ^ 2) / (m ^ 2 * mneg - 1)`. -/
noncomputable def nuTsvJls {T : ℕ} (lam : Fin T → ℝ) : ℝ :=
  (1 - (m lam) ^ 2) / ((m lam) ^ 2 * mneg lam - 1)

/-- Upper crossover threshold `nu_{TA/TSV} = (m ^ 2 * m₂ - 1) / (1 - m ^ 2)`. -/
noncomputable def nuTaTsv {T : ℕ} (lam : Fin T → ℝ) : ℝ :=
  ((m lam) ^ 2 * m₂ lam - 1) / (1 - (m lam) ^ 2)

private lemma sum_one_fin (T : ℕ) : (∑ _i : Fin T, (1 : ℝ)) = (T : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma single_le_sum {T : ℕ} {f : Fin T → ℝ}
    (hnonneg : ∀ i, 0 ≤ f i) (i : Fin T) : f i ≤ ∑ j : Fin T, f j := by
  have hle : ∑ j : Fin T, (if j = i then f j else 0) ≤ ∑ j : Fin T, f j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact hnonneg j
  have hite : (∑ j : Fin T, (if j = i then f j else 0)) = f i := by simp
  linarith

private lemma inv_ne_zero_of_ne_zero {a : ℝ} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro hinv
  have h01 : (1 : ℝ) = 0 := by
    calc (1 : ℝ) = a * a⁻¹ := (mul_inv_cancel₀ ha).symm
      _ = a * 0 := by rw [hinv]
      _ = 0 := by ring
  linarith

private lemma inv_mul_of_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    calc (a * b) * (a⁻¹ * b⁻¹)
        = (a * a⁻¹) * (b * b⁻¹) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
      _ = 1 := one_mul 1
  calc (a * b)⁻¹
      = (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹)) := by rw [h1, mul_one]
    _ = ((a * b)⁻¹ * (a * b)) * (a⁻¹ * b⁻¹) := by ring
    _ = ((a * b) * (a * b)⁻¹) * (a⁻¹ * b⁻¹) := by rw [mul_comm (a * b)⁻¹]
    _ = a⁻¹ * b⁻¹ := by rw [mul_inv_cancel₀ hab, one_mul]

private lemma div_div_div_eq {a b p q : ℝ} (hb : b ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    (a / b) / (p / q) = (a * q) / (b * p) := by
  have hpq_inv : (p / q)⁻¹ = q * p⁻¹ := by
    rw [div_eq_mul_inv p q, inv_mul_of_ne_zero hp (inv_ne_zero_of_ne_zero hq), inv_inv, mul_comm]
  calc (a / b) / (p / q)
      = (a * b⁻¹) * (p / q)⁻¹ := by rw [div_eq_mul_inv (a / b) (p / q), div_eq_mul_inv a b]
    _ = (a * b⁻¹) * (q * p⁻¹) := by rw [hpq_inv]
    _ = (a * q) * (b⁻¹ * p⁻¹) := by ring
    _ = (a * q) * (b * p)⁻¹ := by rw [← inv_mul_of_ne_zero hb hp]
    _ = (a * q) / (b * p) := by rw [← div_eq_mul_inv (a * q) (b * p)]

private lemma mul_lt_mul_pos_right {a b d : ℝ} (hab : a < b) (hd : 0 < d) : a * d < b * d := by
  have h : 0 < (b - a) * d := mul_pos (by linarith) hd
  have heq : (b - a) * d = b * d - a * d := by ring
  linarith

private lemma lt_of_mul_lt_mul_pos_right {a b d : ℝ} (h : a * d < b * d) (hd : 0 < d) : a < b := by
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hinv : 0 < 1 / d := div_pos zero_lt_one hd
  have hmul : (a * d) * (1 / d) < (b * d) * (1 / d) := mul_lt_mul_pos_right h hinv
  have ha : (a * d) * (1 / d) = a := by
    rw [one_div, mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
  have hb : (b * d) * (1 / d) = b := by
    rw [one_div, mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
  rw [ha, hb] at hmul
  exact hmul

private lemma div_lt_iff_of_pos {a b d : ℝ} (hb : 0 < b) : a / b < d ↔ a < d * b := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hab : (a / b) * b = a := by
    rw [div_eq_mul_inv a b, mul_assoc, mul_comm b⁻¹ b, mul_inv_cancel₀ hb_ne, mul_one]
  constructor
  · intro h
    have hmul := mul_lt_mul_pos_right h hb
    rw [hab] at hmul
    exact hmul
  · intro h
    refine lt_of_mul_lt_mul_pos_right ?_ hb
    rw [hab]
    exact h

private lemma lt_div_iff_of_pos {a b d : ℝ} (hb : 0 < b) : d < a / b ↔ d * b < a := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hab : (a / b) * b = a := by
    rw [div_eq_mul_inv a b, mul_assoc, mul_comm b⁻¹ b, mul_inv_cancel₀ hb_ne, mul_one]
  constructor
  · intro h
    have hmul := mul_lt_mul_pos_right h hb
    rw [hab] at hmul
    exact hmul
  · intro h
    refine lt_of_mul_lt_mul_pos_right ?_ hb
    rw [hab]
    exact h

private lemma div_lt_div_iff_of_pos {a b p q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    a / b < p / q ↔ a * q < p * b := by
  rw [div_lt_iff_of_pos hb]
  have hrew : (p / q) * b = (p * b) / q := by
    rw [div_eq_mul_inv p q, div_eq_mul_inv (p * b) q]; ring
  rw [hrew, lt_div_iff_of_pos hq]

private lemma quad_complete_square {A B α : ℝ} (hA : A ≠ 0) :
    A * α ^ 2 - 2 * B * α + 1 = (1 - B ^ 2 / A) + A * (α - B / A) ^ 2 := by
  have hA1 : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  calc A * α ^ 2 - 2 * B * α + 1
      = (1 - B ^ 2 * A⁻¹) + A * α ^ 2 - 2 * B * α * (A * A⁻¹) +
          B ^ 2 * A⁻¹ * (A * A⁻¹) := by rw [hA1]; ring
    _ = (1 - B ^ 2 * A⁻¹) + A * (α - B * A⁻¹) ^ 2 := by ring
    _ = (1 - B ^ 2 / A) + A * (α - B / A) ^ 2 := by
          rw [← div_eq_mul_inv (B ^ 2) A, ← div_eq_mul_inv B A]

private lemma quad_complete_square_one {A α : ℝ} (hA : A ≠ 0) :
    A * α ^ 2 - 2 * α + 1 = (1 - 1 / A) + A * (α - 1 / A) ^ 2 := by
  have h := @quad_complete_square A 1 α hA
  have h1 : (1 : ℝ) ^ 2 = 1 := by ring
  calc A * α ^ 2 - 2 * α + 1
      = A * α ^ 2 - 2 * 1 * α + 1 := by ring
    _ = (1 - 1 ^ 2 / A) + A * (α - 1 / A) ^ 2 := h
    _ = (1 - 1 / A) + A * (α - 1 / A) ^ 2 := by rw [h1]

private lemma quad_min_eq_iff {Rstar A αstar α : ℝ} (hA : 0 < A) :
    Rstar + A * (α - αstar) ^ 2 = Rstar ↔ α = αstar := by
  constructor
  · intro h
    have hprod : A * (α - αstar) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hA0 | hsq0
    · exact absurd hA0 (ne_of_gt hA)
    · rw [sq] at hsq0
      rcases mul_eq_zero.mp hsq0 with h0 | h0 <;> linarith
  · intro h
    rw [h]
    ring

/-- Any non-constant spectrum on `Fin T` takes at least one value different from `1`. -/
theorem exists_ne_one_of_nonconst (T : ℕ) (lam : Fin T → ℝ)
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    ∃ i : Fin T, lam i ≠ 1 := by
  obtain ⟨i, j, hij⟩ := hlam_nc
  by_contra h
  have h1 : ∀ k : Fin T, lam k = 1 := fun k => by
    by_contra hk
    exact h ⟨k, hk⟩
  exact hij ((h1 i).trans (h1 j).symm)

/-- Under `T > 0` and `∑ i, lam i = T`, having some `lam i ≠ 1` implies non-constancy. -/
theorem nonconst_of_exists_ne_one (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_sum : ∑ i, lam i = (T : ℝ)) (hlam_ne : ∃ i : Fin T, lam i ≠ 1) :
    ∃ i j : Fin T, lam i ≠ lam j := by
  obtain ⟨i, hi⟩ := hlam_ne
  by_contra h
  have hconst : ∀ j : Fin T, lam j = lam i := fun j => by
    by_contra hj
    exact h ⟨i, j, fun hij => hj hij.symm⟩
  have hsum : ∑ j : Fin T, lam j = (T : ℝ) * lam i := by
    calc ∑ j : Fin T, lam j
        = ∑ _j : Fin T, lam i * (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hconst j, mul_one]
      _ = lam i * ∑ _j : Fin T, (1 : ℝ) := by rw [← Finset.mul_sum]
      _ = (T : ℝ) * lam i := by rw [sum_one_fin T]; ring
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have heq : (T : ℝ) * lam i = (T : ℝ) := hsum.symm.trans hlam_sum
  have hTeq : (T : ℝ) * (lam i - 1) = 0 := by
    calc (T : ℝ) * (lam i - 1)
        = (T : ℝ) * lam i - (T : ℝ) := by ring
      _ = (T : ℝ) - (T : ℝ) := by rw [heq]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hTeq with hT0 | hli
  · exact absurd hT0 (ne_of_gt hT_pos)
  · exact hi (by linarith)

/-- Under `T > 0` and `∑ i, lam i = T`, non-constancy is equivalent to `∃ i, lam i ≠ 1`. -/
theorem nonconst_iff_exists_ne_one (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_sum : ∑ i, lam i = (T : ℝ)) :
    (∃ i j : Fin T, lam i ≠ lam j) ↔ ∃ i : Fin T, lam i ≠ 1 :=
  ⟨exists_ne_one_of_nonconst T lam, nonconst_of_exists_ne_one T lam hT hlam_sum⟩

/-- Strict positivity `0 < m₂ lam` for `T > 0` and positive spectrum `lam`. -/
theorem m₂_pos (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) :
    0 < m₂ lam := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let i₀ : Fin T := ⟨0, hT⟩
  have hterm_pos : 0 < (lam i₀) ^ 2 := pow_pos (hlam_pos i₀) 2
  have hle : (lam i₀) ^ 2 ≤ ∑ i : Fin T, (lam i) ^ 2 :=
    single_le_sum (fun i => sq_nonneg (lam i)) i₀
  exact div_pos (lt_of_lt_of_le hterm_pos hle) hT_pos

/-- Strict positivity `0 < mneg lam` for `T > 0` and positive spectrum `lam`. -/
theorem mneg_pos (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) :
    0 < mneg lam := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let i₀ : Fin T := ⟨0, hT⟩
  have hterm_pos : 0 < 1 / lam i₀ := div_pos zero_lt_one (hlam_pos i₀)
  have hle : 1 / lam i₀ ≤ ∑ i : Fin T, 1 / lam i :=
    single_le_sum (fun i => le_of_lt (div_pos zero_lt_one (hlam_pos i))) i₀
  exact div_pos (lt_of_lt_of_le hterm_pos hle) hT_pos

/-- Substituting `g(l) = α` into `spectralRisk` yields `(m₂ + nu) * α ^ 2 - 2 * α + 1`. -/
theorem spectralRisk_ta (T : ℕ) (lam : Fin T → ℝ) (nu α : ℝ)
    (hT : 0 < T) (hlam_sum : ∑ i, lam i = (T : ℝ)) :
    spectralRisk lam nu (taFilter α) = (m₂ lam + nu) * α ^ 2 - 2 * α + 1 := by
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hT)
  have hsum :
      ∑ i, ((lam i * taFilter α (lam i) - 1) ^ 2 + nu * lam i * (taFilter α (lam i)) ^ 2) =
        α ^ 2 * (∑ i, (lam i) ^ 2) + ((nu * α ^ 2 - 2 * α) * (T : ℝ) + (T : ℝ)) := by
    calc ∑ i, ((lam i * taFilter α (lam i) - 1) ^ 2 + nu * lam i * (taFilter α (lam i)) ^ 2)
        = ∑ i, (α ^ 2 * (lam i) ^ 2 + ((nu * α ^ 2 - 2 * α) * lam i + (1 : ℝ))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [taFilter]; ring
      _ = (∑ i, α ^ 2 * (lam i) ^ 2) +
            ((∑ i, (nu * α ^ 2 - 2 * α) * lam i) + ∑ _i : Fin T, (1 : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = α ^ 2 * (∑ i, (lam i) ^ 2) +
            ((nu * α ^ 2 - 2 * α) * (∑ i, lam i) + (T : ℝ)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, sum_one_fin T]
      _ = α ^ 2 * (∑ i, (lam i) ^ 2) + ((nu * α ^ 2 - 2 * α) * (T : ℝ) + (T : ℝ)) := by
            rw [hlam_sum]
  dsimp [spectralRisk, m₂]
  rw [hsum]
  calc (α ^ 2 * (∑ i, (lam i) ^ 2) + ((nu * α ^ 2 - 2 * α) * (T : ℝ) + (T : ℝ))) / (T : ℝ)
      = α ^ 2 * ((∑ i, (lam i) ^ 2) * (T : ℝ)⁻¹) +
          (nu * α ^ 2 - 2 * α + 1) * ((T : ℝ) * (T : ℝ)⁻¹) := by
          rw [div_eq_mul_inv]; ring
    _ = α ^ 2 * ((∑ i, (lam i) ^ 2) / (T : ℝ)) + (nu * α ^ 2 - 2 * α + 1) * 1 := by
          rw [mul_inv_cancel₀ hT_ne, ← div_eq_mul_inv (∑ i, (lam i) ^ 2) (T : ℝ)]
    _ = ((∑ i, (lam i) ^ 2) / (T : ℝ) + nu) * α ^ 2 - 2 * α + 1 := by ring

/-- Completed-square decomposition of the TA scalar risk. -/
theorem spectralRisk_ta_eq_star_add_sq (T : ℕ) (lam : Fin T → ℝ) (nu α : ℝ)
    (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hnu : 0 < nu) :
    spectralRisk lam nu (taFilter α) =
      taRiskStar lam nu + (m₂ lam + nu) * (α - taAlphaStar lam nu) ^ 2 := by
  have hA_pos : 0 < m₂ lam + nu := add_pos (m₂_pos T lam hT hlam_pos) hnu
  rw [spectralRisk_ta T lam nu α hT hlam_sum]
  dsimp [taRiskStar, taAlphaStar]
  exact quad_complete_square_one (ne_of_gt hA_pos)

/-- Exact TA quadratic minimization from `spectralRisk`: attainment, global lower bound,
and unique minimizer `taAlphaStar`. -/
theorem spectralRisk_ta_min (T : ℕ) (lam : Fin T → ℝ) (nu : ℝ)
    (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hnu : 0 < nu) :
    spectralRisk lam nu (taFilter (taAlphaStar lam nu)) = taRiskStar lam nu ∧
      (∀ α : ℝ, taRiskStar lam nu ≤ spectralRisk lam nu (taFilter α)) ∧
      (∀ α : ℝ, spectralRisk lam nu (taFilter α) = taRiskStar lam nu ↔
        α = taAlphaStar lam nu) := by
  have hA_pos : 0 < m₂ lam + nu := add_pos (m₂_pos T lam hT hlam_pos) hnu
  refine ⟨?_, ?_, ?_⟩
  · rw [spectralRisk_ta_eq_star_add_sq T lam nu (taAlphaStar lam nu) hT hlam_pos hlam_sum hnu]
    ring
  · intro α
    rw [spectralRisk_ta_eq_star_add_sq T lam nu α hT hlam_pos hlam_sum hnu]
    have hsq : 0 ≤ (m₂ lam + nu) * (α - taAlphaStar lam nu) ^ 2 :=
      mul_nonneg (le_of_lt hA_pos) (sq_nonneg _)
    linarith
  · intro α
    rw [spectralRisk_ta_eq_star_add_sq T lam nu α hT hlam_pos hlam_sum hnu]
    exact quad_min_eq_iff hA_pos

/-- Substituting `g(l) = α / √l` into `spectralRisk` yields `(1 + nu) * α ^ 2 - 2 * m * α + 1`. -/
theorem spectralRisk_tsv (T : ℕ) (lam : Fin T → ℝ) (nu α : ℝ)
    (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ)) :
    spectralRisk lam nu (tsvFilter α) = (1 + nu) * α ^ 2 - 2 * m lam * α + 1 := by
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hT)
  have hterm : ∀ i : Fin T,
      (lam i * tsvFilter α (lam i) - 1) ^ 2 + nu * lam i * (tsvFilter α (lam i)) ^ 2 =
        α ^ 2 * lam i + ((-2 * α) * x lam i + (nu * α ^ 2 + 1) * (1 : ℝ)) := by
    intro i
    have hxi_ne : x lam i ≠ 0 := ne_of_gt (SpectralTight.Unweighted.x_pos T lam hlam_pos i)
    have hxi_sq : (x lam i) ^ 2 = lam i := SpectralTight.Unweighted.x_sq T lam hlam_pos i
    have hxi_inv : x lam i * (x lam i)⁻¹ = 1 := mul_inv_cancel₀ hxi_ne
    have hlg : lam i * tsvFilter α (lam i) = α * x lam i := by
      dsimp [tsvFilter]
      change lam i * (α / x lam i) = α * x lam i
      calc lam i * (α / x lam i)
          = (x lam i) ^ 2 * (α * (x lam i)⁻¹) := by rw [← hxi_sq, div_eq_mul_inv]
        _ = α * x lam i * (x lam i * (x lam i)⁻¹) := by ring
        _ = α * x lam i := by rw [hxi_inv, mul_one]
    have hng2 : nu * lam i * (tsvFilter α (lam i)) ^ 2 = nu * α ^ 2 := by
      dsimp [tsvFilter]
      change nu * lam i * (α / x lam i) ^ 2 = nu * α ^ 2
      calc nu * lam i * (α / x lam i) ^ 2
          = nu * (x lam i) ^ 2 * (α * (x lam i)⁻¹) ^ 2 := by rw [← hxi_sq, div_eq_mul_inv]
        _ = nu * α ^ 2 * (x lam i * (x lam i)⁻¹) ^ 2 := by ring
        _ = nu * α ^ 2 := by rw [hxi_inv]; ring
    calc (lam i * tsvFilter α (lam i) - 1) ^ 2 + nu * lam i * (tsvFilter α (lam i)) ^ 2
        = (α * x lam i - 1) ^ 2 + nu * α ^ 2 := by rw [hlg, hng2]
      _ = α ^ 2 * (x lam i) ^ 2 + ((-2 * α) * x lam i + (nu * α ^ 2 + 1) * (1 : ℝ)) := by ring
      _ = α ^ 2 * lam i + ((-2 * α) * x lam i + (nu * α ^ 2 + 1) * (1 : ℝ)) := by rw [hxi_sq]
  have hsum :
      ∑ i, ((lam i * tsvFilter α (lam i) - 1) ^ 2 + nu * lam i * (tsvFilter α (lam i)) ^ 2) =
        α ^ 2 * (T : ℝ) + ((-2 * α) * (∑ i, x lam i) + (nu * α ^ 2 + 1) * (T : ℝ)) := by
    calc ∑ i, ((lam i * tsvFilter α (lam i) - 1) ^ 2 + nu * lam i * (tsvFilter α (lam i)) ^ 2)
        = ∑ i, (α ^ 2 * lam i + ((-2 * α) * x lam i + (nu * α ^ 2 + 1) * (1 : ℝ))) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i, α ^ 2 * lam i) +
            ((∑ i, (-2 * α) * x lam i) + ∑ _i : Fin T, (nu * α ^ 2 + 1) * (1 : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = α ^ 2 * (∑ i, lam i) +
            ((-2 * α) * (∑ i, x lam i) + (nu * α ^ 2 + 1) * ∑ _i : Fin T, (1 : ℝ)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = α ^ 2 * (T : ℝ) + ((-2 * α) * (∑ i, x lam i) + (nu * α ^ 2 + 1) * (T : ℝ)) := by
            rw [hlam_sum, sum_one_fin T]
  dsimp [spectralRisk, m]
  rw [hsum]
  calc (α ^ 2 * (T : ℝ) + ((-2 * α) * (∑ i, x lam i) + (nu * α ^ 2 + 1) * (T : ℝ))) / (T : ℝ)
      = ((1 + nu) * α ^ 2 + 1) * ((T : ℝ) * (T : ℝ)⁻¹) -
          2 * ((∑ i, x lam i) * (T : ℝ)⁻¹) * α := by
          rw [div_eq_mul_inv]; ring
    _ = ((1 + nu) * α ^ 2 + 1) * 1 - 2 * ((∑ i, x lam i) / (T : ℝ)) * α := by
          rw [mul_inv_cancel₀ hT_ne, ← div_eq_mul_inv (∑ i, x lam i) (T : ℝ)]
    _ = (1 + nu) * α ^ 2 - 2 * ((∑ i, x lam i) / (T : ℝ)) * α + 1 := by ring

/-- Completed-square decomposition of the TSV / Polar scalar risk. -/
theorem spectralRisk_tsv_eq_star_add_sq (T : ℕ) (lam : Fin T → ℝ) (nu α : ℝ)
    (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hnu : 0 < nu) :
    spectralRisk lam nu (tsvFilter α) =
      tsvRiskStar lam nu + (1 + nu) * (α - tsvAlphaStar lam nu) ^ 2 := by
  have hA_pos : 0 < 1 + nu := by linarith
  rw [spectralRisk_tsv T lam nu α hT hlam_pos hlam_sum]
  dsimp [tsvRiskStar, tsvAlphaStar]
  exact quad_complete_square (ne_of_gt hA_pos)

/-- Exact TSV / Polar quadratic minimization from `spectralRisk`: attainment, global lower bound,
and unique minimizer `tsvAlphaStar`. -/
theorem spectralRisk_tsv_min (T : ℕ) (lam : Fin T → ℝ) (nu : ℝ)
    (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hnu : 0 < nu) :
    spectralRisk lam nu (tsvFilter (tsvAlphaStar lam nu)) = tsvRiskStar lam nu ∧
      (∀ α : ℝ, tsvRiskStar lam nu ≤ spectralRisk lam nu (tsvFilter α)) ∧
      (∀ α : ℝ, spectralRisk lam nu (tsvFilter α) = tsvRiskStar lam nu ↔
        α = tsvAlphaStar lam nu) := by
  have hA_pos : 0 < 1 + nu := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [spectralRisk_tsv_eq_star_add_sq T lam nu (tsvAlphaStar lam nu) hT hlam_pos hlam_sum hnu]
    ring
  · intro α
    rw [spectralRisk_tsv_eq_star_add_sq T lam nu α hT hlam_pos hlam_sum hnu]
    have hsq : 0 ≤ (1 + nu) * (α - tsvAlphaStar lam nu) ^ 2 :=
      mul_nonneg (le_of_lt hA_pos) (sq_nonneg _)
    linarith
  · intro α
    rw [spectralRisk_tsv_eq_star_add_sq T lam nu α hT hlam_pos hlam_sum hnu]
    exact quad_min_eq_iff hA_pos

/-- Substituting `g(l) = α / l` into `spectralRisk` yields `(1 + nu * mneg) * α ^ 2 - 2 * α + 1`. -/
theorem spectralRisk_jls (T : ℕ) (lam : Fin T → ℝ) (nu α : ℝ)
    (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) :
    spectralRisk lam nu (jlsFilter α) = (1 + nu * mneg lam) * α ^ 2 - 2 * α + 1 := by
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hT)
  have hterm : ∀ i : Fin T,
      (lam i * jlsFilter α (lam i) - 1) ^ 2 + nu * lam i * (jlsFilter α (lam i)) ^ 2 =
        (α ^ 2 - 2 * α + 1) * (1 : ℝ) + (nu * α ^ 2) * (1 / lam i) := by
    intro i
    have hli_ne : lam i ≠ 0 := ne_of_gt (hlam_pos i)
    have hli_inv : lam i * (lam i)⁻¹ = 1 := mul_inv_cancel₀ hli_ne
    have hlg : lam i * jlsFilter α (lam i) = α := by
      dsimp [jlsFilter]
      calc lam i * (α / lam i)
          = α * (lam i * (lam i)⁻¹) := by rw [div_eq_mul_inv]; ring
        _ = α := by rw [hli_inv, mul_one]
    have hng2 : nu * lam i * (jlsFilter α (lam i)) ^ 2 = (nu * α ^ 2) * (1 / lam i) := by
      dsimp [jlsFilter]
      calc nu * lam i * (α / lam i) ^ 2
          = (nu * α ^ 2) * (lam i)⁻¹ * (lam i * (lam i)⁻¹) := by rw [div_eq_mul_inv]; ring
        _ = (nu * α ^ 2) * (1 / lam i) := by rw [hli_inv, mul_one, one_div]
    rw [hlg, hng2]
    ring
  have hsum :
      ∑ i, ((lam i * jlsFilter α (lam i) - 1) ^ 2 + nu * lam i * (jlsFilter α (lam i)) ^ 2) =
        (α ^ 2 - 2 * α + 1) * (T : ℝ) + (nu * α ^ 2) * ∑ i, 1 / lam i := by
    calc ∑ i, ((lam i * jlsFilter α (lam i) - 1) ^ 2 + nu * lam i * (jlsFilter α (lam i)) ^ 2)
        = ∑ i, ((α ^ 2 - 2 * α + 1) * (1 : ℝ) + (nu * α ^ 2) * (1 / lam i)) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ _i : Fin T, (α ^ 2 - 2 * α + 1) * (1 : ℝ)) +
            ∑ i, (nu * α ^ 2) * (1 / lam i) := Finset.sum_add_distrib
      _ = (α ^ 2 - 2 * α + 1) * (∑ _i : Fin T, (1 : ℝ)) +
            (nu * α ^ 2) * ∑ i, 1 / lam i := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (α ^ 2 - 2 * α + 1) * (T : ℝ) + (nu * α ^ 2) * ∑ i, 1 / lam i := by
            rw [sum_one_fin T]
  dsimp [spectralRisk, mneg]
  rw [hsum]
  calc ((α ^ 2 - 2 * α + 1) * (T : ℝ) + (nu * α ^ 2) * ∑ i, 1 / lam i) / (T : ℝ)
      = (α ^ 2 - 2 * α + 1) * ((T : ℝ) * (T : ℝ)⁻¹) +
          (nu * α ^ 2) * ((∑ i, 1 / lam i) * (T : ℝ)⁻¹) := by
          rw [div_eq_mul_inv]; ring
    _ = (α ^ 2 - 2 * α + 1) * 1 + (nu * α ^ 2) * ((∑ i, 1 / lam i) / (T : ℝ)) := by
          rw [mul_inv_cancel₀ hT_ne, ← div_eq_mul_inv (∑ i, 1 / lam i) (T : ℝ)]
    _ = (1 + nu * ((∑ i, 1 / lam i) / (T : ℝ))) * α ^ 2 - 2 * α + 1 := by ring

/-- Completed-square decomposition of the RegMean / JLS scalar risk. -/
theorem spectralRisk_jls_eq_star_add_sq (T : ℕ) (lam : Fin T → ℝ) (nu α : ℝ)
    (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) (hnu : 0 < nu) :
    spectralRisk lam nu (jlsFilter α) =
      jlsRiskStar lam nu + (1 + nu * mneg lam) * (α - jlsAlphaStar lam nu) ^ 2 := by
  have hA_pos : 0 < 1 + nu * mneg lam := by
    have hmul : 0 < nu * mneg lam := mul_pos hnu (mneg_pos T lam hT hlam_pos)
    linarith
  rw [spectralRisk_jls T lam nu α hT hlam_pos]
  dsimp [jlsRiskStar, jlsAlphaStar]
  exact quad_complete_square_one (ne_of_gt hA_pos)

/-- Exact RegMean / JLS quadratic minimization from `spectralRisk`: attainment, global lower bound,
and unique minimizer `jlsAlphaStar`. -/
theorem spectralRisk_jls_min (T : ℕ) (lam : Fin T → ℝ) (nu : ℝ)
    (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) (hnu : 0 < nu) :
    spectralRisk lam nu (jlsFilter (jlsAlphaStar lam nu)) = jlsRiskStar lam nu ∧
      (∀ α : ℝ, jlsRiskStar lam nu ≤ spectralRisk lam nu (jlsFilter α)) ∧
      (∀ α : ℝ, spectralRisk lam nu (jlsFilter α) = jlsRiskStar lam nu ↔
        α = jlsAlphaStar lam nu) := by
  have hA_pos : 0 < 1 + nu * mneg lam := by
    have hmul : 0 < nu * mneg lam := mul_pos hnu (mneg_pos T lam hT hlam_pos)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [spectralRisk_jls_eq_star_add_sq T lam nu (jlsAlphaStar lam nu) hT hlam_pos hnu]
    ring
  · intro α
    rw [spectralRisk_jls_eq_star_add_sq T lam nu α hT hlam_pos hnu]
    have hsq : 0 ≤ (1 + nu * mneg lam) * (α - jlsAlphaStar lam nu) ^ 2 :=
      mul_nonneg (le_of_lt hA_pos) (sq_nonneg _)
    linarith
  · intro α
    rw [spectralRisk_jls_eq_star_add_sq T lam nu α hT hlam_pos hnu]
    exact quad_min_eq_iff hA_pos

/-- Strict inequality `m ^ 2 < 1` for any non-constant positive mean-one spectrum. -/
theorem m_sq_lt_one (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    (m lam) ^ 2 < 1 := by
  have hlam_ne : ∃ i : Fin T, lam i ≠ 1 := exists_ne_one_of_nonconst T lam hlam_nc
  obtain ⟨hm_pos, hm_lt⟩ :=
    SpectralTight.Unweighted.m_pos_and_lt_one T lam hT hlam_pos hlam_sum hlam_ne
  have hprod : 0 < (1 - m lam) * (1 + m lam) := mul_pos (by linarith) (by linarith)
  have heq : (1 - m lam) * (1 + m lam) = 1 - (m lam) ^ 2 := by ring
  linarith

/-- Strict inequality `1 < m ^ 2 * m₂` for any non-constant positive mean-one spectrum,
derived via `SpectralTight.U_pos` and `SpectralTight.Unweighted.U_eq`. -/
theorem one_lt_m_sq_mul_m₂ (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    1 < (m lam) ^ 2 * m₂ lam := by
  have hlam_ne : ∃ i : Fin T, lam i ≠ 1 := exists_ne_one_of_nonconst T lam hlam_nc
  have hm_pos : 0 < m lam := SpectralTight.Unweighted.m_pos T lam hT hlam_pos
  have hm_ne : m lam ≠ 0 := ne_of_gt hm_pos
  have hmc : m lam * c lam = 1 := by
    dsimp [c]
    rw [one_div, mul_inv_cancel₀ hm_ne]
  have hU_pos : 0 < SpectralTight.U (x lam) (w lam) (c lam) :=
    SpectralTight.U_pos T (x lam) (w lam) (c lam)
      (SpectralTight.Unweighted.x_pos T lam hlam_pos)
      (SpectralTight.Unweighted.w_pos T lam hT hlam_pos)
      (SpectralTight.Unweighted.w_sum T lam hT hlam_pos)
      (SpectralTight.Unweighted.sum_w_mul_x T lam hT hlam_pos hlam_sum)
      (SpectralTight.Unweighted.sum_w_div_x T lam hT hlam_pos)
      (SpectralTight.Unweighted.one_lt_c T lam hT hlam_pos hlam_sum hlam_ne)
  have hU_eq : SpectralTight.U (x lam) (w lam) (c lam) = m₂ lam / m lam - (c lam) ^ 3 :=
    SpectralTight.Unweighted.U_eq T lam hT hlam_pos
  have hprod_pos : 0 < (m lam) ^ 3 * SpectralTight.U (x lam) (w lam) (c lam) :=
    mul_pos (pow_pos hm_pos 3) hU_pos
  have hmul : (m lam) ^ 3 * SpectralTight.U (x lam) (w lam) (c lam) = (m lam) ^ 2 * m₂ lam - 1 := by
    calc (m lam) ^ 3 * SpectralTight.U (x lam) (w lam) (c lam)
        = (m lam) ^ 3 * (m₂ lam * (m lam)⁻¹ - (c lam) ^ 3) := by
            rw [hU_eq, div_eq_mul_inv]
      _ = (m lam) ^ 2 * m₂ lam * (m lam * (m lam)⁻¹) - (m lam * c lam) ^ 3 := by ring
      _ = (m lam) ^ 2 * m₂ lam * 1 - 1 ^ 3 := by rw [mul_inv_cancel₀ hm_ne, hmc]
      _ = (m lam) ^ 2 * m₂ lam - 1 := by ring
  linarith

/-- Strict inequality `1 < m ^ 2 * mneg` for any non-constant positive mean-one spectrum,
derived via `SpectralTight.V_pos` and `SpectralTight.Unweighted.V_eq`. -/
theorem one_lt_m_sq_mul_mneg (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    1 < (m lam) ^ 2 * mneg lam := by
  have hlam_ne : ∃ i : Fin T, lam i ≠ 1 := exists_ne_one_of_nonconst T lam hlam_nc
  have hm_pos : 0 < m lam := SpectralTight.Unweighted.m_pos T lam hT hlam_pos
  have hm_ne : m lam ≠ 0 := ne_of_gt hm_pos
  have hmc : m lam * c lam = 1 := by
    dsimp [c]
    rw [one_div, mul_inv_cancel₀ hm_ne]
  have hV_pos : 0 < SpectralTight.V (x lam) (w lam) (c lam) :=
    SpectralTight.V_pos T (x lam) (w lam) (c lam)
      (SpectralTight.Unweighted.x_pos T lam hlam_pos)
      (SpectralTight.Unweighted.w_pos T lam hT hlam_pos)
      (SpectralTight.Unweighted.w_sum T lam hT hlam_pos)
      (SpectralTight.Unweighted.sum_w_mul_x T lam hT hlam_pos hlam_sum)
      (SpectralTight.Unweighted.sum_w_div_x T lam hT hlam_pos)
      (SpectralTight.Unweighted.one_lt_c T lam hT hlam_pos hlam_sum hlam_ne)
  have hV_eq : SpectralTight.V (x lam) (w lam) (c lam) = mneg lam / m lam - (c lam) ^ 3 :=
    SpectralTight.Unweighted.V_eq T lam hT hlam_pos
  have hprod_pos : 0 < (m lam) ^ 3 * SpectralTight.V (x lam) (w lam) (c lam) :=
    mul_pos (pow_pos hm_pos 3) hV_pos
  have hmul : (m lam) ^ 3 * SpectralTight.V (x lam) (w lam) (c lam) =
      (m lam) ^ 2 * mneg lam - 1 := by
    calc (m lam) ^ 3 * SpectralTight.V (x lam) (w lam) (c lam)
        = (m lam) ^ 3 * (mneg lam * (m lam)⁻¹ - (c lam) ^ 3) := by
            rw [hV_eq, div_eq_mul_inv]
      _ = (m lam) ^ 2 * mneg lam * (m lam * (m lam)⁻¹) - (m lam * c lam) ^ 3 := by ring
      _ = (m lam) ^ 2 * mneg lam * 1 - 1 ^ 3 := by rw [mul_inv_cancel₀ hm_ne, hmc]
      _ = (m lam) ^ 2 * mneg lam - 1 := by ring
  linarith

/-- Strict positivity of the lower crossover threshold `nu_{TSV/JLS} > 0`. -/
theorem nuTsvJls_pos (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    0 < nuTsvJls lam := by
  have hnum : 0 < 1 - (m lam) ^ 2 := by
    linarith [m_sq_lt_one T lam hT hlam_pos hlam_sum hlam_nc]
  have hden : 0 < (m lam) ^ 2 * mneg lam - 1 := by
    linarith [one_lt_m_sq_mul_mneg T lam hT hlam_pos hlam_sum hlam_nc]
  exact div_pos hnum hden

/-- Strict positivity of the upper crossover threshold `nu_{TA/TSV} > 0`. -/
theorem nuTaTsv_pos (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    0 < nuTaTsv lam := by
  have hnum : 0 < (m lam) ^ 2 * m₂ lam - 1 := by
    linarith [one_lt_m_sq_mul_m₂ T lam hT hlam_pos hlam_sum hlam_nc]
  have hden : 0 < 1 - (m lam) ^ 2 := by
    linarith [m_sq_lt_one T lam hT hlam_pos hlam_sum hlam_nc]
  exact div_pos hnum hden

/-- Exact crossover equivalence for TSV strictly beating RegMean / JLS:
`R_TSV*(nu) < R_JLS*(nu) ↔ nu_{TSV/JLS} < nu`. -/
theorem tsv_lt_jls_iff (T : ℕ) (lam : Fin T → ℝ) (nu : ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) (hnu : 0 < nu) :
    tsvRiskStar lam nu < jlsRiskStar lam nu ↔ nuTsvJls lam < nu := by
  have h1nu : 0 < 1 + nu := by linarith
  have h1numneg : 0 < 1 + nu * mneg lam := by
    have hmul : 0 < nu * mneg lam := mul_pos hnu (mneg_pos T lam hT hlam_pos)
    linarith
  have hden : 0 < (m lam) ^ 2 * mneg lam - 1 := by
    linarith [one_lt_m_sq_mul_mneg T lam hT hlam_pos hlam_sum hlam_nc]
  have hsub :
      1 - (m lam) ^ 2 / (1 + nu) < 1 - 1 / (1 + nu * mneg lam) ↔
        1 / (1 + nu * mneg lam) < (m lam) ^ 2 / (1 + nu) := by
    constructor <;> intro h <;> linarith
  have hlin :
      1 * (1 + nu) < (m lam) ^ 2 * (1 + nu * mneg lam) ↔
        1 - (m lam) ^ 2 < nu * ((m lam) ^ 2 * mneg lam - 1) := by
    have h1 :
        (m lam) ^ 2 * (1 + nu * mneg lam) - 1 * (1 + nu) =
          nu * ((m lam) ^ 2 * mneg lam - 1) - (1 - (m lam) ^ 2) := by ring
    constructor <;> intro h <;> linarith
  dsimp [tsvRiskStar, jlsRiskStar, nuTsvJls]
  calc 1 - (m lam) ^ 2 / (1 + nu) < 1 - 1 / (1 + nu * mneg lam)
      ↔ 1 / (1 + nu * mneg lam) < (m lam) ^ 2 / (1 + nu) := hsub
    _ ↔ 1 * (1 + nu) < (m lam) ^ 2 * (1 + nu * mneg lam) :=
        div_lt_div_iff_of_pos h1numneg h1nu
    _ ↔ 1 - (m lam) ^ 2 < nu * ((m lam) ^ 2 * mneg lam - 1) := hlin
    _ ↔ (1 - (m lam) ^ 2) / ((m lam) ^ 2 * mneg lam - 1) < nu :=
        (div_lt_iff_of_pos hden).symm

/-- Exact crossover equivalence for RegMean / JLS strictly beating TSV:
`R_JLS*(nu) < R_TSV*(nu) ↔ nu < nu_{TSV/JLS}`. -/
theorem jls_lt_tsv_iff (T : ℕ) (lam : Fin T → ℝ) (nu : ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) (hnu : 0 < nu) :
    jlsRiskStar lam nu < tsvRiskStar lam nu ↔ nu < nuTsvJls lam := by
  have h1nu : 0 < 1 + nu := by linarith
  have h1numneg : 0 < 1 + nu * mneg lam := by
    have hmul : 0 < nu * mneg lam := mul_pos hnu (mneg_pos T lam hT hlam_pos)
    linarith
  have hden : 0 < (m lam) ^ 2 * mneg lam - 1 := by
    linarith [one_lt_m_sq_mul_mneg T lam hT hlam_pos hlam_sum hlam_nc]
  have hsub :
      1 - 1 / (1 + nu * mneg lam) < 1 - (m lam) ^ 2 / (1 + nu) ↔
        (m lam) ^ 2 / (1 + nu) < 1 / (1 + nu * mneg lam) := by
    constructor <;> intro h <;> linarith
  have hlin :
      (m lam) ^ 2 * (1 + nu * mneg lam) < 1 * (1 + nu) ↔
        nu * ((m lam) ^ 2 * mneg lam - 1) < 1 - (m lam) ^ 2 := by
    have h1 :
        1 * (1 + nu) - (m lam) ^ 2 * (1 + nu * mneg lam) =
          (1 - (m lam) ^ 2) - nu * ((m lam) ^ 2 * mneg lam - 1) := by ring
    constructor <;> intro h <;> linarith
  dsimp [jlsRiskStar, tsvRiskStar, nuTsvJls]
  calc 1 - 1 / (1 + nu * mneg lam) < 1 - (m lam) ^ 2 / (1 + nu)
      ↔ (m lam) ^ 2 / (1 + nu) < 1 / (1 + nu * mneg lam) := hsub
    _ ↔ (m lam) ^ 2 * (1 + nu * mneg lam) < 1 * (1 + nu) :=
        div_lt_div_iff_of_pos h1nu h1numneg
    _ ↔ nu * ((m lam) ^ 2 * mneg lam - 1) < 1 - (m lam) ^ 2 := hlin
    _ ↔ nu < (1 - (m lam) ^ 2) / ((m lam) ^ 2 * mneg lam - 1) :=
        (lt_div_iff_of_pos hden).symm

/-- Exact crossover equivalence for TSV strictly beating TA:
`R_TSV*(nu) < R_TA*(nu) ↔ nu < nu_{TA/TSV}`. -/
theorem tsv_lt_ta_iff (T : ℕ) (lam : Fin T → ℝ) (nu : ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) (hnu : 0 < nu) :
    tsvRiskStar lam nu < taRiskStar lam nu ↔ nu < nuTaTsv lam := by
  have h1nu : 0 < 1 + nu := by linarith
  have hm2nu : 0 < m₂ lam + nu := add_pos (m₂_pos T lam hT hlam_pos) hnu
  have hden : 0 < 1 - (m lam) ^ 2 := by
    linarith [m_sq_lt_one T lam hT hlam_pos hlam_sum hlam_nc]
  have hsub :
      1 - (m lam) ^ 2 / (1 + nu) < 1 - 1 / (m₂ lam + nu) ↔
        1 / (m₂ lam + nu) < (m lam) ^ 2 / (1 + nu) := by
    constructor <;> intro h <;> linarith
  have hlin :
      1 * (1 + nu) < (m lam) ^ 2 * (m₂ lam + nu) ↔
        nu * (1 - (m lam) ^ 2) < (m lam) ^ 2 * m₂ lam - 1 := by
    have h1 :
        (m lam) ^ 2 * (m₂ lam + nu) - 1 * (1 + nu) =
          ((m lam) ^ 2 * m₂ lam - 1) - nu * (1 - (m lam) ^ 2) := by ring
    constructor <;> intro h <;> linarith
  dsimp [tsvRiskStar, taRiskStar, nuTaTsv]
  calc 1 - (m lam) ^ 2 / (1 + nu) < 1 - 1 / (m₂ lam + nu)
      ↔ 1 / (m₂ lam + nu) < (m lam) ^ 2 / (1 + nu) := hsub
    _ ↔ 1 * (1 + nu) < (m lam) ^ 2 * (m₂ lam + nu) :=
        div_lt_div_iff_of_pos hm2nu h1nu
    _ ↔ nu * (1 - (m lam) ^ 2) < (m lam) ^ 2 * m₂ lam - 1 := hlin
    _ ↔ nu < ((m lam) ^ 2 * m₂ lam - 1) / (1 - (m lam) ^ 2) :=
        (lt_div_iff_of_pos hden).symm

/-- Exact conjunction equivalence: TSV strictly beats both RegMean / JLS and TA if and only if
`nu` lies strictly inside the open crossover window `(nu_{TSV/JLS}, nu_{TA/TSV})`. -/
theorem tsv_beats_both_iff (T : ℕ) (lam : Fin T → ℝ) (nu : ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) (hnu : 0 < nu) :
    (tsvRiskStar lam nu < jlsRiskStar lam nu ∧ tsvRiskStar lam nu < taRiskStar lam nu) ↔
      (nuTsvJls lam < nu ∧ nu < nuTaTsv lam) := by
  have h1 := tsv_lt_jls_iff T lam nu hT hlam_pos hlam_sum hlam_nc hnu
  have h2 := tsv_lt_ta_iff T lam nu hT hlam_pos hlam_sum hlam_nc hnu
  exact ⟨fun ⟨hj, ht⟩ => ⟨h1.mp hj, h2.mp ht⟩, fun ⟨hj, ht⟩ => ⟨h1.mpr hj, h2.mpr ht⟩⟩

/-- Exact algebraic identification of the actual crossover threshold ratio
`nu_{TA/TSV} / nu_{TSV/JLS}` with the ratio in `SpectralTight.Unweighted`. -/
theorem threshold_ratio_eq (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    nuTaTsv lam / nuTsvJls lam =
      (((m lam) ^ 2 * m₂ lam - 1) * ((m lam) ^ 2 * mneg lam - 1)) / (1 - (m lam) ^ 2) ^ 2 := by
  have hd_ne : 1 - (m lam) ^ 2 ≠ 0 :=
    ne_of_gt (by linarith [m_sq_lt_one T lam hT hlam_pos hlam_sum hlam_nc])
  have hb_ne : (m lam) ^ 2 * mneg lam - 1 ≠ 0 :=
    ne_of_gt (by linarith [one_lt_m_sq_mul_mneg T lam hT hlam_pos hlam_sum hlam_nc])
  dsimp [nuTaTsv, nuTsvJls]
  rw [div_div_div_eq hd_ne hd_ne hb_ne, ← sq (1 - (m lam) ^ 2)]

/-- Universal `9x` lower bound on the actual crossover threshold ratio `nu_{TA/TSV} / nu_{TSV/JLS}`,
derived via `SpectralTight.Unweighted.unweighted_nine_ratio_ge_nine`. -/
theorem threshold_ratio_ge_nine (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    nuTaTsv lam / nuTsvJls lam ≥ 9 := by
  have hlam_ne : ∃ i : Fin T, lam i ≠ 1 := exists_ne_one_of_nonconst T lam hlam_nc
  rw [threshold_ratio_eq T lam hT hlam_pos hlam_sum hlam_nc]
  exact SpectralTight.Unweighted.unweighted_nine_ratio_ge_nine T lam hT hlam_pos hlam_sum hlam_ne

/-- Exact equality characterization for the `9x` threshold ratio via
`SpectralTight.Unweighted.unweighted_nine_ratio_eq_iff`. -/
theorem threshold_ratio_eq_nine_iff (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    nuTaTsv lam / nuTsvJls lam = 9 ↔ ∀ i, x lam i + 1 / x lam i = 2 * c lam := by
  have hlam_ne : ∃ i : Fin T, lam i ≠ 1 := exists_ne_one_of_nonconst T lam hlam_nc
  rw [threshold_ratio_eq T lam hT hlam_pos hlam_sum hlam_nc]
  exact SpectralTight.Unweighted.unweighted_nine_ratio_eq_iff T lam hT hlam_pos hlam_sum hlam_ne

/-- Multiplicative form of the universal `9x` window bound: `9 * nu_{TSV/JLS} ≤ nu_{TA/TSV}`. -/
theorem nine_mul_nuTsvJls_le_nuTaTsv (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    9 * nuTsvJls lam ≤ nuTaTsv lam := by
  have hlo_pos : 0 < nuTsvJls lam := nuTsvJls_pos T lam hT hlam_pos hlam_sum hlam_nc
  have hratio : 9 ≤ nuTaTsv lam / nuTsvJls lam :=
    threshold_ratio_ge_nine T lam hT hlam_pos hlam_sum hlam_nc
  have hmul := mul_le_mul_of_nonneg_right hratio (le_of_lt hlo_pos)
  have hcancel : (nuTaTsv lam / nuTsvJls lam) * nuTsvJls lam = nuTaTsv lam := by
    rw [div_eq_mul_inv, mul_assoc, mul_comm (nuTsvJls lam)⁻¹ (nuTsvJls lam),
        mul_inv_cancel₀ (ne_of_gt hlo_pos), mul_one]
  rw [hcancel] at hmul
  exact hmul

/-- For every positive, nonconstant mean-one spectrum, some positive noise level
makes polar filtering strictly better than both summation and least squares. -/
theorem exists_nu_tsv_beats_both (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) :
    ∃ nu : ℝ, 0 < nu ∧
      tsvRiskStar lam nu < jlsRiskStar lam nu ∧ tsvRiskStar lam nu < taRiskStar lam nu := by
  have hlo_pos : 0 < nuTsvJls lam := nuTsvJls_pos T lam hT hlam_pos hlam_sum hlam_nc
  have h9 : 9 * nuTsvJls lam ≤ nuTaTsv lam :=
    nine_mul_nuTsvJls_le_nuTaTsv T lam hT hlam_pos hlam_sum hlam_nc
  refine ⟨2 * nuTsvJls lam, by linarith, ?_⟩
  exact (tsv_beats_both_iff T lam (2 * nuTsvJls lam) hT hlam_pos hlam_sum hlam_nc
    (by linarith)).mpr ⟨by linarith, by linarith⟩

/-- Bundled risk-bridge theorem combining all three quadratic minimizations from `spectralRisk`,
strict positivity of both crossover thresholds, exact TSV-dominance equivalences (individual
and conjunction), and the universal `nu_{TA/TSV} / nu_{TSV/JLS} ≥ 9` bound. -/
theorem four_regime_risk_bridge (T : ℕ) (lam : Fin T → ℝ) (nu : ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_nc : ∃ i j : Fin T, lam i ≠ lam j) (hnu : 0 < nu) :
    (spectralRisk lam nu (taFilter (taAlphaStar lam nu)) = taRiskStar lam nu ∧
      (∀ α : ℝ, taRiskStar lam nu ≤ spectralRisk lam nu (taFilter α)) ∧
      (∀ α : ℝ, spectralRisk lam nu (taFilter α) = taRiskStar lam nu ↔
        α = taAlphaStar lam nu)) ∧
    (spectralRisk lam nu (tsvFilter (tsvAlphaStar lam nu)) = tsvRiskStar lam nu ∧
      (∀ α : ℝ, tsvRiskStar lam nu ≤ spectralRisk lam nu (tsvFilter α)) ∧
      (∀ α : ℝ, spectralRisk lam nu (tsvFilter α) = tsvRiskStar lam nu ↔
        α = tsvAlphaStar lam nu)) ∧
    (spectralRisk lam nu (jlsFilter (jlsAlphaStar lam nu)) = jlsRiskStar lam nu ∧
      (∀ α : ℝ, jlsRiskStar lam nu ≤ spectralRisk lam nu (jlsFilter α)) ∧
      (∀ α : ℝ, spectralRisk lam nu (jlsFilter α) = jlsRiskStar lam nu ↔
        α = jlsAlphaStar lam nu)) ∧
    0 < nuTsvJls lam ∧
    0 < nuTaTsv lam ∧
    (tsvRiskStar lam nu < jlsRiskStar lam nu ↔ nuTsvJls lam < nu) ∧
    (tsvRiskStar lam nu < taRiskStar lam nu ↔ nu < nuTaTsv lam) ∧
    ((tsvRiskStar lam nu < jlsRiskStar lam nu ∧ tsvRiskStar lam nu < taRiskStar lam nu) ↔
      (nuTsvJls lam < nu ∧ nu < nuTaTsv lam)) ∧
    nuTaTsv lam / nuTsvJls lam ≥ 9 :=
  ⟨spectralRisk_ta_min T lam nu hT hlam_pos hlam_sum hnu,
   spectralRisk_tsv_min T lam nu hT hlam_pos hlam_sum hnu,
   spectralRisk_jls_min T lam nu hT hlam_pos hnu,
   nuTsvJls_pos T lam hT hlam_pos hlam_sum hlam_nc,
   nuTaTsv_pos T lam hT hlam_pos hlam_sum hlam_nc,
   tsv_lt_jls_iff T lam nu hT hlam_pos hlam_sum hlam_nc hnu,
   tsv_lt_ta_iff T lam nu hT hlam_pos hlam_sum hlam_nc hnu,
   tsv_beats_both_iff T lam nu hT hlam_pos hlam_sum hlam_nc hnu,
   threshold_ratio_ge_nine T lam hT hlam_pos hlam_sum hlam_nc⟩

end Risk

end

end Papers.other_polar_noise_window
