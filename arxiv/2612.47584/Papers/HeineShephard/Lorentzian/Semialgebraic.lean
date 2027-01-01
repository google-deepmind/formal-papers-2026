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

public import Papers.HeineShephard.Lorentzian.Closure
public import Papers.HeineShephard.PlanarRealization.HeineForms

/-!
# Finite polynomial tests for Lorentzian polynomials

The support is determined by the zero coefficients. For a fixed derivative
the Hessian entries are integer multiples of individual coefficients.
The hyperplane test expresses the signature bound over the ordered field.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Lorentzian

open MvPolynomial VolumePolynomials Planar Planar.Projection Planar.RationalSigns

variable {n d : ℕ}

theorem form_coordinates (f : Form n) (x : Vec n) :
    f x = ∑ i, f (unitVec i) * x i := by
  have he : x = ∑ i, x i • unitVec i := by
    ext j
    simp [Finset.sum_apply, unitVec, Pi.single_apply]
  conv_lhs => rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem signature_coordinates (B : Mat n) :
    B.HasLorentzianSignature ↔ ∃ u : Vec n, ∀ x : Vec n,
      (∑ i, u i * x i) = 0 → (∑ i, ∑ j, x i * B i j * x j) ≤ 0 := by
  rw [signature_iff]
  simp_rw [← pairing_sum]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f (unitVec i), fun x hx => hf x ((form_coordinates f x).trans hx)⟩
  · rintro ⟨u, hu⟩
    exact ⟨coeffForm u, hu⟩

private theorem fixed_signature (a : MultiIndex n d) :
    SA (fun c : Coefficients n (d + 2) =>
      Matrix.HasLorentzianSignature
        (scalarHessian (iterPDeriv (exponent a) (coefficientPolynomial c)))) := by
  simp_rw [signature_coordinates, hessian_entry]
  apply SA.existsVec
  apply SA.forallVec
  simp only [Function.comp_apply]
  refine SA.imp (PF.eq (PF.sum fun i => (PF.coord _).mul (PF.coord _)) PF.zero) ?_
  refine PF.le (PF.sum fun i => PF.sum fun j =>
    ((PF.coord _).mul ((PF.coord _).mul (PF.prod fun l => ?_))).mul (PF.coord _)) PF.zero
  exact ⟨(((augment a i j).val l : ℕ).factorial : MvPolynomial _ ℚ), by simp⟩

private theorem support_control :
    Controlled (fun c : Coefficients n d => IsMConvex
      ((coefficientPolynomial c).support : Set (Fin n →₀ ℕ))) := by
  have hz : Controlled (fun c : Coefficients n d => fun a => c a = 0) :=
    Controlled.finite fun a => (PF.coord a).eq PF.zero
  apply hz.map
  intro c e he
  congr 1
  ext m
  rw [Finset.mem_coe, Finset.mem_coe, mem_support_iff, mem_support_iff]
  by_cases hm : m.degree = d
  · rw [← exponent_multiIndexOfDegree m hm, coefficientPolynomial_coeff,
      coefficientPolynomial_coeff]
    exact not_congr (iff_of_eq (congrFun he _))
  · rw [(coefficientPolynomial_homogeneous c).coeff_eq_zero hm,
      (coefficientPolynomial_homogeneous e).coeff_eq_zero hm]

private theorem derivatives_control :
    SA (fun c : Coefficients n d => (coefficientPolynomial c).HasLorentzianQuadDerivs d) := by
  have hn : SA (fun c : Coefficients n d => ∀ a, 0 ≤ c a) :=
    SA.all fun i => PF.zero.le (PF.coord i)
  have he (c : Coefficients n d) :
      (coefficientPolynomial c).HasLorentzianQuadDerivs d ↔
      (∀ a, 0 ≤ c a) ∧ ∀ α : Fin n →₀ ℕ, α.degree + 2 = d →
        (scalarHessian (iterPDeriv α (coefficientPolynomial c))).HasLorentzianSignature :=
    ⟨fun h => ⟨fun a => (h.2.1 (exponent a)).trans_eq (coefficientPolynomial_coeff _ _), h.2.2⟩,
      fun h => ⟨coefficientPolynomial_homogeneous c,
        polynomialNonnegativeCoefficients_coefficientPolynomial h.1, h.2⟩⟩
  simp_rw [he]
  refine hn.and ?_
  by_cases hd : d < 2
  · simp only [show ∀ α : Fin n →₀ ℕ, α.degree + 2 ≠ d by intro α; omega,
      false_implies, forall_const]
    exact SA.const _
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  apply Controlled.map (SA.all (fixed_signature (n := n) (d := k)))
  intro c e he
  refine propext ⟨fun h α hα => ?_, fun h α hα => ?_⟩
  · have hc (a : MultiIndex n k) := h (exponent a) (by simp)
    have h' := (Eq.mp he hc) (multiIndexOfDegree α (by omega))
    simpa only [exponent_multiIndexOfDegree] using h'
  · have hc (a : MultiIndex n k) := h (exponent a) (by simp)
    have h' := (Eq.mpr he hc) (multiIndexOfDegree α (by omega))
    simpa only [exponent_multiIndexOfDegree] using h'

theorem semialgebraic_Q (n d : ℕ) : IsSemialgebraicOverQ (locus n d) :=
  controlled_iff.mp (SA.and derivatives_control support_control)

theorem semialgebraic (n d : ℕ) : TauCeti.IsSemialgebraic (locus n d) :=
  RationalSigns.semialgebraic (semialgebraic_Q n d)

end Papers.HeineShephard.Lorentzian

end
end
