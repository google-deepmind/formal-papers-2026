module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Manji-Jung, "The real roots of the
   Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France",
   arXiv:2612.15830 (v1), https://arxiv.org/abs/2612.15830. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2612_15830.Main
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The conjecture of Doche and Mendès France (abstract)

The abstract states the conjecture of Doche and Mendès France: the number of real roots of `P_n`
equals the number of zeros of the Chebyshev polynomial `S_n` in `(-√2, √2)` (OEIS A285869). The
paper identifies the latter with the closed form `A(n)`; here we prove that identification
directly and combine it with Theorem 1.

* `hasCount_S_roots`: `S_n` has exactly `A(n)` zeros in `(-√2, √2)`.
* `doche_mendesFrance`: the number of real roots of `P_n` equals the number of zeros of `S_n` in
  `(-√2, √2)`.
-/

public section

namespace Papers.arxiv_2612_15830

open Polynomial Polynomial.Chebyshev Real

lemma twoCos_strictAntiOn :
    StrictAntiOn (fun θ : ℝ => 2 * cos θ) (Set.Icc (π / 4) (3 * π / 4)) := by
  intro a ha b hb hab
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hπ := pi_pos
  have h := strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hab
  dsimp only
  linarith

lemma image_twoCos :
    (fun θ : ℝ => 2 * cos θ) '' Set.Ioo (π / 4) (3 * π / 4) = Set.Ioo (-√2) √2 := by
  rw [image_Ioo_of_strictAntiOn (by linarith [pi_pos]) (by fun_prop) twoCos_strictAntiOn]
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  congr 1 <;> ring

lemma S_isRoot_two_mul_cos_iff (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / 4) (3 * π / 4)) :
    (S ℝ (n : ℤ)).IsRoot (2 * cos θ) ↔ sin (((n : ℝ) + 1) * θ) = 0 := by
  obtain ⟨h1, h2⟩ := hθ
  have hπ := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h := S_two_mul_real_cos θ (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [IsRoot.def, ← h]
  constructor
  · intro h0
    rw [h0, zero_mul]
  · intro h0
    exact (mul_eq_zero.mp h0).resolve_right hs.ne'

lemma linPhase_strictMonoOn (n : ℕ) :
    StrictMonoOn (fun θ : ℝ => ((n : ℝ) + 1) * θ) (Set.Icc (π / 4) (3 * π / 4)) :=
  fun _ _ _ _ hab => mul_lt_mul_of_pos_left hab (by positivity)

lemma image_linPhase (n : ℕ) :
    (fun θ : ℝ => ((n : ℝ) + 1) * θ) '' Set.Ioo (π / 4) (3 * π / 4) =
      Set.Ioo ((((n : ℤ) + 1 : ℤ) : ℝ) * π / 4) (((3 * ((n : ℤ) + 1) : ℤ) : ℝ) * π / 4) := by
  rw [image_Ioo_of_strictMonoOn (by linarith [pi_pos]) (by fun_prop) (linPhase_strictMonoOn n)]
  push_cast
  congr 1 <;> ring

lemma int_set_S_roots (n : ℕ) :
    {k : ℤ | (((n : ℤ) + 1 : ℤ) : ℝ) * π / 4 < k * π ∧
        k * π < (((3 * ((n : ℤ) + 1) : ℤ) : ℝ) * π / 4)} =
      {k : ℤ | ((n : ℤ) + 1) / 4 + 1 ≤ k ∧ k < (3 * (n : ℤ) + 2) / 4 + 1} := by
  ext k
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lt_int_mul_pi_iff, int_mul_pi_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor <;> omega

lemma encard_S_roots_param (n : ℕ) :
    {θ | θ ∈ Set.Ioo (π / 4) (3 * π / 4) ∧ (S ℝ (n : ℤ)).IsRoot (2 * cos θ)}.encard =
      ((((3 * (n : ℤ) + 2) / 4 + 1) - (((n : ℤ) + 1) / 4 + 1)).toNat : ℕ∞) := by
  have e1 : {θ | θ ∈ Set.Ioo (π / 4) (3 * π / 4) ∧ (S ℝ (n : ℤ)).IsRoot (2 * cos θ)} =
      {θ | θ ∈ Set.Ioo (π / 4) (3 * π / 4) ∧ sin ((fun θ : ℝ => ((n : ℝ) + 1) * θ) θ) = 0} := by
    ext θ
    constructor
    · rintro ⟨hθ, h⟩
      exact ⟨hθ, (S_isRoot_two_mul_cos_iff n hθ).mp h⟩
    · rintro ⟨hθ, h⟩
      exact ⟨hθ, (S_isRoot_two_mul_cos_iff n hθ).mpr h⟩
  have hinj := (linPhase_strictMonoOn n).injOn.mono Set.Ioo_subset_Icc_self
  rw [e1, encard_sin_eq_zero hinj (image_linPhase n), int_set_S_roots, encard_int_Ico]

/-- **The zeros of `S_n` in `(-√2, √2)`.** For every `n`, the Chebyshev polynomial `S_n` has
exactly `A(n) = 2 b(n) + (n mod 2)` zeros in `(-√2, √2)` (the closed form of OEIS A285869). -/
theorem hasCount_S_roots (n : ℕ) :
    HasCount {x : ℝ | x ∈ Set.Ioo (-√2) √2 ∧ (S ℝ (n : ℤ)).IsRoot x} (A n) := by
  have hinj : Set.InjOn (fun θ : ℝ => 2 * cos θ) (Set.Ioo (π / 4) (3 * π / 4)) :=
    twoCos_strictAntiOn.injOn.mono Set.Ioo_subset_Icc_self
  have e1 : {x : ℝ | x ∈ (fun θ : ℝ => 2 * cos θ) '' Set.Ioo (π / 4) (3 * π / 4) ∧
        (S ℝ (n : ℤ)).IsRoot x}.encard =
      {θ | θ ∈ Set.Ioo (π / 4) (3 * π / 4) ∧ (S ℝ (n : ℤ)).IsRoot (2 * cos θ)}.encard :=
    encard_image_filter hinj _
  rw [image_twoCos, encard_S_roots_param] at e1
  refine (hasCount_of_encard ?_ e1).congr_val ?_
  · omega
  · rw [A, b_eq]
    omega

/-- **The conjecture of Doche and Mendès France** (abstract; proved via Theorem 1). For every
`n`, the number of real roots of `P_n` equals the number of zeros of the Chebyshev polynomial
`S_n` in `(-√2, √2)`; both sets are finite. -/
theorem doche_mendesFrance (n : ℕ) :
    {y : ℝ | (PR n).IsRoot y}.Finite ∧
      {y : ℝ | (PR n).IsRoot y}.encard =
        {x : ℝ | x ∈ Set.Ioo (-√2) √2 ∧ (S ℝ (n : ℤ)).IsRoot x}.encard := by
  obtain ⟨-, ⟨m, hm, hmA⟩, -⟩ := theorem1 n
  obtain ⟨k, hk, hkA⟩ := hasCount_S_roots n
  have hmk : m = k := by omega
  refine ⟨Set.finite_of_encard_eq_coe hm, ?_⟩
  rw [hm, hk, hmk]

end Papers.arxiv_2612_15830
