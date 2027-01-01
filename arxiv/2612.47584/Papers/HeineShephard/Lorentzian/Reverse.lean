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

public import Papers.HeineShephard.Lorentzian.Cylinder
public import Papers.HeineShephard.Lorentzian.Signature
public import Papers.HeineShephard.PlanarRealization.Reflections

/-!
# An explicit Lorentzian violation of the reverse mixed-volume inequality

This gives an independent example for the comparison on p. 2.
The support consists of all degree-three monomials with y-degree
at most two and z-degree at most one. The Hessians of the three
derivatives have determinants 864, 0 and 0.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace Papers.HeineShephard.Lorentzian.Reverse

open VolumePolynomials

/-- Exponent of the monomial `x^i y^j z^k`. -/
def powers (i j k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

private theorem eq_powers (a : Fin 3 →₀ ℕ) (i j k : ℕ) :
    a = powers i j k ↔ a 0 = i ∧ a 1 = j ∧ a 2 = k := by
  simp [Finsupp.ext_iff, Fin.forall_fin_succ, powers]

private theorem terms :
    cubic 1 9 3 3 30 10 =
      monomial (powers 3 0 0) 1 + monomial (powers 2 1 0) 9 +
      monomial (powers 2 0 1) 3 + monomial (powers 1 2 0) 3 +
      monomial (powers 1 1 1) 30 + monomial (powers 0 2 1) 10 := by
  simp only [cubic, powers, monomial_add_single, ← C_mul_X_pow_eq_monomial]
  ring

private theorem mem (u : Fin 3 →₀ ℕ) :
    u ∈ (cubic 1 9 3 3 30 10).support ↔ u 0 + u 1 + u 2 = 3 ∧ u 1 ≤ 2 ∧ u 2 ≤ 1 := by
  rw [mem_support_iff, terms]
  simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial, eq_powers]
  split_ifs <;> norm_num <;> omega

private theorem exchange : IsMConvex ((cubic 1 9 3 3 30 10).support : Set (Fin 3 →₀ ℕ)) := by
  intro u hu v hv i hi
  have ha := (mem u).mp hu
  have hb := (mem v).mp hv
  obtain ⟨j, hj⟩ : ∃ j, u j < v j := by
    by_contra! h
    have := h 0
    have := h 1
    have := h 2
    fin_cases i <;> simp at hi <;> omega
  refine ⟨j, hj, (mem _).mpr ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> omega

private def matrices : Fin 3 → Planar.Mat 3 := ![
  !![6, 18, 6; 18, 6, 30; 6, 30, 0],
  !![18, 6, 30; 6, 0, 20; 30, 20, 0],
  !![6, 30, 0; 30, 20, 0; 0, 0, 0]]

private theorem hessians (i : Fin 3) :
    scalarHessian (pderiv i (cubic 1 9 3 3 30 10)) = matrices i := by
  have h2 : constantCoeff (2 : MvPolynomial (Fin 3) ℝ) = 2 := by
    simpa using map_natCast (constantCoeff (σ := Fin 3) (R := ℝ)) 2
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [scalarHessian, hessianMatrix, cubic, matrices, pow_succ, pderiv_mul,
      pderiv_C, pderiv_X, Pi.single_apply, h2]

private theorem signature (i : Fin 3) : (matrices i).HasLorentzianSignature := by
  have hs : (matrices i).IsSymm := by ext j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have hn : Planar.Nonnegative (matrices i) := by
    intro j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [matrices]
  rw [signature_iff, Planar.indexOne_iff hs, Planar.signature_three hs hn]
  constructor
  · intro j k hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at hjk
    all_goals norm_num [matrices]
  · fin_cases i <;> norm_num [matrices, Matrix.det_fin_three]

theorem lorentzian : (cubic 1 9 3 3 30 10).IsLorentzian 3 := by
  refine ⟨⟨homogeneous _ _ _ _ _ _, ?_, ?_⟩, exchange⟩
  · intro a
    rw [terms]
    simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial]
    positivity
  · intro α hα
    obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff α).mp (by omega)
    rw [iterPDeriv_single, pow_one]
    exact (hessians i).symm ▸ signature i

/-- A ternary Lorentzian cubic violating the reverse inequality and hence
admitting no realization by three compact convex bodies. -/
theorem counterexample :
    let P := cubic 1 9 3 3 30 10
    P.IsLorentzian 3 ∧
      P.coeff (powers 2 0 1) * P.coeff (powers 1 2 0) <
        P.coeff (powers 3 0 0) * P.coeff (powers 0 2 1) ∧
      coefficientsOfPolynomial P ∉ VolumeLocus 3 3 := by
  refine ⟨lorentzian, ?_, fun h => ?_⟩
  · rw [terms]
    simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial, eq_powers]
    norm_num [powers]
  · have := reverse_mixed_volume h
    norm_num at this

end Papers.HeineShephard.Lorentzian.Reverse

end
end
