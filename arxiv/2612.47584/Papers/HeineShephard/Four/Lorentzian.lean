/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Four.Family
public import Papers.HeineShephard.Lorentzian.Signature
public import Papers.HeineShephard.PlanarRealization.Reflections

/-!
# The Lorentzian inequalities for the cubic (4.1)

We use the support and Hessian characterization of Lorentzian polynomials
[10, Theorem 2.25]. The support consists of all degree-three exponents
with each coordinate bounded by two. The three Hessians are constant
matrices. We check their spectral signatures by the principal minor
criterion from §3.
-/

@[expose] public section

noncomputable section

open MvPolynomial
namespace Papers.HeineShephard.VolumePolynomials.SectionFour

variable {R u b : ℝ}

private def exponent (i j k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

private theorem eq_exponent (a : Fin 3 →₀ ℕ) (i j k : ℕ) :
    a = exponent i j k ↔ a 0 = i ∧ a 1 = j ∧ a 2 = k := by
  constructor
  · rintro rfl
    simp [exponent]
  · rintro ⟨h₀, h₁, h₂⟩
    ext x
    fin_cases x <;> simp [exponent, h₀, h₁, h₂]

private theorem seven_terms (R u b : ℝ) :
    polynomial R u b =
      monomial (exponent 2 1 0) u + monomial (exponent 2 0 1) u +
      monomial (exponent 1 2 0) b + monomial (exponent 0 2 1) b +
      monomial (exponent 1 0 2) (b * R) + monomial (exponent 0 1 2) b +
      monomial (exponent 1 1 1) (R + 1) := by
  simp only [polynomial, exponent, monomial_add_single, ← C_mul_X_pow_eq_monomial, map_mul]
  ring

theorem coefficients_nonneg (hR : 0 ≤ R) (hu : 0 ≤ u) (hb : 0 ≤ b) (a : Fin 3 →₀ ℕ) :
    0 ≤ (polynomial R u b).coeff a := by
  rw [seven_terms]
  simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial]
  have h (m : Fin 3 →₀ ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ if a = m then t else 0 := by
    split <;> first | assumption | exact le_rfl
  repeat' apply add_nonneg
  all_goals exact h _ (by positivity)

/-- The seven monomials occurring in (4.1), characterized by their exponents. -/
theorem mem_support (hR : 0 < R) (hu : 0 < u) (hb : 0 < b) (a : Fin 3 →₀ ℕ) :
    a ∈ (polynomial R u b).support ↔
      a 0 + a 1 + a 2 = 3 ∧ a 0 ≤ 2 ∧ a 1 ≤ 2 ∧ a 2 ≤ 2 := by
  have he : a ∈ (polynomial R u b).support ↔
      a = exponent 2 1 0 ∨ a = exponent 2 0 1 ∨
      a = exponent 1 2 0 ∨ a = exponent 0 2 1 ∨
      a = exponent 1 0 2 ∨ a = exponent 0 1 2 ∨ a = exponent 1 1 1 := by
    rw [mem_support_iff, seven_terms]
    simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial]
    constructor
    · contrapose!
      rintro ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩
      simp [h₀, h₁, h₂, h₃, h₄, h₅, h₆]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals
        simp only [eq_exponent]
        norm_num [exponent, hu.ne', hb.ne', hR.ne', (show 0 < R + 1 by positivity).ne']
  simp only [he, eq_exponent]
  omega

/-- Symmetric exchange of one unit of exponent between two monomials. -/
theorem support_exchange (hR : 0 < R) (hu : 0 < u) (hb : 0 < b) :
    let S := (polynomial R u b).support
    ∀ a ∈ S, ∀ c ∈ S, ∀ i, c i < a i → ∃ j, a j < c j ∧
      a - Finsupp.single i 1 + Finsupp.single j 1 ∈ S ∧
      c - Finsupp.single j 1 + Finsupp.single i 1 ∈ S := by
  dsimp only
  have transfer {a : Fin 3 →₀ ℕ} (ha : a ∈ (polynomial R u b).support) (i j : Fin 3)
      (hi : 0 < a i) (hj : a j < 2) :
      a - Finsupp.single i 1 + Finsupp.single j 1 ∈ (polynomial R u b).support := by
    rw [mem_support hR hu hb] at ha ⊢
    fin_cases i <;> fin_cases j <;>
      simp at hi hj ⊢ <;> omega
  intro a ha c hc i hi
  obtain ⟨j, hj⟩ : ∃ j, a j < c j := by
    by_contra! h
    have hh := (mem_support hR hu hb a).mp ha
    have hh' := (mem_support hR hu hb c).mp hc
    have := h 0
    have := h 1
    have := h 2
    fin_cases i <;> simp at hi <;> omega
  have hle (x) (hx : x ∈ (polynomial R u b).support) (k) : x k ≤ 2 := by
    rw [mem_support hR hu hb] at hx
    fin_cases k <;> simp <;> omega
  exact ⟨j, hj, transfer ha i j (Nat.zero_le _ |>.trans_lt hi) (hj.trans_le (hle _ hc j)),
    transfer hc j i (Nat.zero_le _ |>.trans_lt hj) (hi.trans_le (hle _ ha i))⟩

theorem support_mConvex (hR : 0 < R) (hu : 0 < u) (hb : 0 < b) :
    IsMConvex ((polynomial R u b).support : Set (Fin 3 →₀ ℕ)) := by
  intro a ha c hc i hi
  obtain ⟨j, hj, he, _⟩ := support_exchange hR hu hb a ha c hc i hi
  exact ⟨j, hj, he⟩

/-- The Hessian of a first partial derivative at an arbitrary point. -/
def derivativeHessian (p : MvPolynomial (Fin 3) ℝ) (i : Fin 3) (t : Fin 3 → ℝ) :
    Planar.Mat 3 :=
  (eval t).mapMatrix (hessianMatrix (pderiv i p))

/-- Constant Hessians of the x, y and z derivatives of (4.1), in that order. -/
def hessians (R u b : ℝ) : Fin 3 → Planar.Mat 3 := ![
  !![0, 2 * u, 2 * u; 2 * u, 2 * b, R + 1; 2 * u, R + 1, 2 * b * R],
  !![2 * u, 2 * b, R + 1; 2 * b, 0, 2 * b; R + 1, 2 * b, 2 * b],
  !![2 * u, R + 1, 2 * b * R; R + 1, 2 * b, 2 * b; 2 * b * R, 2 * b, 0]]

theorem derivativeHessian_eq (R u b : ℝ) (i : Fin 3) (t : Fin 3 → ℝ) :
    derivativeHessian (polynomial R u b) i t = hessians R u b i := by
  have hd (j : Fin 3) : pderiv j (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa using (pderiv j (R := ℝ)).map_natCast 2
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [derivativeHessian, RingHom.mapMatrix_apply, hessianMatrix, polynomial,
      hessians, hd, sq, pderiv_mul, pderiv_C, pderiv_X, Pi.single_apply] <;> ring

private theorem hessians_symm (R u b : ℝ) (i : Fin 3) : (hessians R u b i).IsSymm := by
  have hd (j : Fin 3) : pderiv j (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa using (pderiv j (R := ℝ)).map_natCast 2
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private theorem hessians_nonnegative (hR : 0 < R) (hu : 0 < u) (hb : 0 < b) (i : Fin 3) :
    Planar.Nonnegative (hessians R u b i) := by
  intro j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [hessians] <;> positivity

theorem hessian_determinants (R u b : ℝ) :
    (hessians R u b 0).det = 8 * u ^ 2 * (R + 1) * (1 - b) ∧
    (hessians R u b 1).det = 8 * b ^ 2 * (R + 1 - u - b) ∧
    (hessians R u b 2).det = 8 * b ^ 2 * (R * (R + 1) - u - b * R ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [hessians, Matrix.det_fin_three] <;> ring

/-- All three Hessian tests reduce to the two scalar inequalities on p. 14. -/
theorem hessian_tests (hR : 1 < R) (hu : 0 < u) (hb : 0 < b) :
    (∀ i, Planar.AtMostOnePositive (hessians R u b i)) ↔ b ≤ 1 ∧ u + b ≤ R + 1 := by
  have hr := zero_lt_one.trans hR
  have ht (i) := Planar.signature_three (hessians_symm R u b i) (hessians_nonnegative hr hu hb i)
  obtain ⟨h₀, h₁, h₂⟩ := hessian_determinants R u b
  constructor
  · intro h
    have hx := ((ht 0).mp (h 0)).2
    have hy := ((ht 1).mp (h 1)).2
    rw [h₀] at hx
    rw [h₁] at hy
    have h₃ := nonneg_of_mul_nonneg_right hx (by positivity)
    have h₄ := nonneg_of_mul_nonneg_right hy (by positivity)
    exact ⟨by linarith, by linarith⟩
  rintro ⟨h, h'⟩ i
  apply (ht i).mpr
  constructor
  · have hu₁ : 4 * u * b ≤ (R + 1) ^ 2 := by
      nlinarith only [sq_nonneg (u - b), pow_le_pow_left₀ (by positivity) h' 2]
    have hb₁ : 4 * b ^ 2 * R ≤ (R + 1) ^ 2 := by
      nlinarith only [sq_nonneg (R - 1), mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hb.le h 2) hr.le]
    intro j k hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at hjk
    all_goals norm_num [hessians]
    all_goals first | positivity | linarith only [hu₁, hb₁]
  · have hz : 0 ≤ R * (R + 1) - u - b * R ^ 2 := by
      nlinarith only [h', mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (one_le_pow₀ hR.le (n := 2)))]
    fin_cases i
    · refine LE.le.trans_eq ?_ h₀.symm
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
    · refine LE.le.trans_eq ?_ h₁.symm
      exact mul_nonneg (by positivity) (by linarith)
    · refine LE.le.trans_eq ?_ h₂.symm
      exact mul_nonneg (by positivity) hz

private theorem scalar_hessian (R u b : ℝ) (i : Fin 3) :
    scalarHessian (pderiv i (polynomial R u b)) = hessians R u b i := by
  rw [← derivativeHessian_eq _ _ _ i 0, derivativeHessian, MvPolynomial.eval_zero]
  rfl

/-- Brändén–Huh's criterion [10, Theorem 2.25] on the seven-term family,
using PaperLib's general definition of Lorentzianity. -/
theorem lorentzian_iff (hR : 1 < R) (hu : 0 < u) (hb : 0 < b) :
    (polynomial R u b).IsLorentzian 3 ↔ b ≤ 1 ∧ u + b ≤ R + 1 := by
  have hr := zero_lt_one.trans hR
  rw [← hessian_tests hR hu hb]
  have hs (i) :
      (scalarHessian (pderiv i (polynomial R u b))).HasLorentzianSignature ↔
        Planar.AtMostOnePositive (hessians R u b i) := by
    rw [scalar_hessian, Lorentzian.signature_iff, Planar.indexOne_iff (hessians_symm R u b i)]
  constructor
  · intro h i
    exact (hs i).mp ((isLorentzian_two_iff.mp (h.pderiv i)).2.2.1)
  · intro h
    refine ⟨⟨homogeneous _ _ _, coefficients_nonneg hr.le hu.le hb.le, ?_⟩,
      support_mConvex hr hu hb⟩
    intro α hα
    obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff α).mp (by omega)
    rw [iterPDeriv_single, pow_one]
    exact (hs i).mpr (h i)

/-- The Lorentzian gain in the range of Theorem 4.1 is exactly ε. -/
theorem lorentzian_gain {ε : ℝ} (hR : 1 < R) (hε : 0 ≤ ε) (hε' : ε < 1) :
    (polynomial R (R + ε) (1 - ε)).IsLorentzian 3 ∧
    ∀ u b, R ≤ u → 1 - ε ≤ b → (polynomial R u b).IsLorentzian 3 → u - R ≤ ε := by
  refine ⟨(lorentzian_iff hR (by linarith) (by linarith)).mpr ⟨by linarith, by linarith⟩, ?_⟩
  intro u b hu hb h
  have hh := ((lorentzian_iff hR (by linarith) (by linarith)).mp h).2
  linarith

end Papers.HeineShephard.VolumePolynomials.SectionFour

end

end
