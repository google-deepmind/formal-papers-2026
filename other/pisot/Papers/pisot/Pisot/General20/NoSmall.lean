/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.General20.TensorSpectrum
public import Papers.pisot.Pisot.General20.StableColumns
public import Papers.pisot.Pisot.AlgebraLeading
public import Papers.pisot.Pisot.GeneralProduct

public section

namespace Papers.pisot.Pisot.General20

open Matrix Polynomial
open scoped BigOperators

variable {G ι τ : Type*} [AddCommMonoid G] [Fintype ι] [DecidableEq ι]
  [Fintype τ] [DecidableEq τ] [Nonempty τ]

/-- The rational group algebra homomorphism taking every group monomial to one. -/
noncomputable def augmentationHom (G : Type*) [AddCommMonoid G] : AddMonoidAlgebra ℚ G →+* ℚ :=
  (PowerSeries.constantCoeff (R := ℚ)).comp (Algebra.exponentialCurve (0 : G →+ ℚ)).toRingHom

theorem augmentationHom_apply (p : AddMonoidAlgebra ℚ G) :
    augmentationHom G p = Algebra.augmentation p := by
  change PowerSeries.constantCoeff (R := ℚ) (Algebra.exponentialCurve (0 : G →+ ℚ) p) = _
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, Rat.cast_id] using
    Algebra.coeff_zero_exponentialCurve (0 : G →+ ℚ) p

/-- The Perron Taylor coefficient excludes integral eigenlines of every tensor
power whose number of factors lies strictly between zero and d-1. -/
theorem no_small_tensor_eigenline (h : G →+ ℂ) (hh : Function.Injective h)
    (m : G →+ G) (β : ℂ) (hm : ∀ u, h (m u) = β * h u)
    (J : Matrix ι ι (AddMonoidAlgebra ℚ G))
    (hmin : minpoly ℚ β = (J.map Algebra.augmentation).charpoly)
    (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0)
    (hcontract : ∀ x : ℂ, aeval x (minpoly ℚ β) = 0 → x ≠ β → ‖x‖ < 1)
    (hdim : Fintype.card τ + 1 < Fintype.card ι)
    (Q : (τ → ι) → AddMonoidAlgebra ℚ G) (hQ : Q ≠ 0) (c : AddMonoidAlgebra ℚ G) :
    ¬ ∀ i, semilinearMatrix (AddMonoidAlgebra.mapDomainRingHom ℚ m) (tensorMatrix J) Q i =
      c * Q i := by
  classical
  intro heq
  obtain ⟨k,v,hv,hlin⟩ := Algebra.leadingVector_equation h hh m β hm
    (tensorMatrix (τ := τ) J) Q hQ c heq
  let M := J.map Algebra.augmentation
  let ζ : ℂ := (Algebra.augmentation c : ℂ) / β ^ k
  have hentry (i j : τ → ι) :
      tensorMatrix (M.map (algebraMap ℚ ℂ)) i j =
        (Algebra.augmentation (tensorMatrix J i j) : ℂ) := by
    simp [tensorMatrix, M, ← augmentationHom_apply]
  have heigen : (tensorMatrix (M.map (algebraMap ℚ ℂ))).mulVec v = ζ • v := by
    funext i
    change (∑ j, tensorMatrix (M.map (algebraMap ℚ ℂ)) i j * v j) = ζ * v i
    simp only [hentry]
    dsimp [ζ]
    field_simp [pow_ne_zero _ hβ0]
    linear_combination hlin i
  have hirr : Irreducible M.charpoly := hmin ▸ minpoly.irreducible (hβ.tower_top (A := ℚ))
  obtain ⟨roots,hroots,hζ⟩ := tensor_eigenvalue_of_irreducible M hirr v hv ζ heigen
  have hdeg : Fintype.card τ + 1 < (minpoly ℚ β).natDegree := by
    rw [hmin, Matrix.charpoly_natDegree_eq_dim]
    exact hdim
  apply GeneralAlgebra.complex_power_mul_conjugateProduct_ne_rat hβ hβ0 hdeg hcontract roots
    (fun i ↦ hmin.symm ▸ hroots i) k (Algebra.augmentation c)
  rw [← hζ]
  dsimp [ζ]
  field_simp

omit [DecidableEq τ] in
/-- A family of r independent integral columns cannot have all its substituted
columns in its fraction-field span for 0 < r < d-1. -/
theorem no_small_stable_columns {F : Type*} [Field F] [Nonempty ι]
    [IsDomain (AddMonoidAlgebra ℚ G)] [UniqueFactorizationMonoid (AddMonoidAlgebra ℚ G)]
    [Algebra (AddMonoidAlgebra ℚ G) F] [IsFractionRing (AddMonoidAlgebra ℚ G) F]
    (h : G →+ ℂ) (hh : Function.Injective h)
    (m : G →+ G) (β : ℂ) (hm : ∀ u, h (m u) = β * h u)
    (J : Matrix ι ι (AddMonoidAlgebra ℚ G))
    (hmin : minpoly ℚ β = (J.map Algebra.augmentation).charpoly)
    (hβ : IsIntegral ℤ β) (hb0 : β ≠ 0)
    (hcontract : ∀ x : ℂ, aeval x (minpoly ℚ β) = 0 → x ≠ β → ‖x‖ < 1)
    (hdim : Fintype.card τ + 1 < Fintype.card ι)
    (B : Matrix ι τ (AddMonoidAlgebra ℚ G))
    (hind : LinearIndependent F (B.map (algebraMap (AddMonoidAlgebra ℚ G) F)).col) :
    ¬ ∀ a, ((J * B.map (AddMonoidAlgebra.mapDomainRingHom ℚ m)).map
      (algebraMap (AddMonoidAlgebra ℚ G) F)).col a ∈ Submodule.span F
        (Set.range (B.map (algebraMap (AddMonoidAlgebra ℚ G) F)).col) := by
  classical
  intro hc
  have hmi : Function.Injective m := by
    intro u v huv
    apply hh
    apply mul_left_cancel₀ hb0
    rw [← hm, huv, hm]
  have ha : Function.Injective (AddMonoidAlgebra.mapDomainRingHom ℚ m) :=
    AddMonoidAlgebra.mapDomain_injective hmi
  obtain ⟨Q,c,hQ,heq⟩ := stable_columns_tensor_eigenline
    (AddMonoidAlgebra.mapDomainRingHom ℚ m) ha J B hind hc
  exact no_small_tensor_eigenline h hh m β hm J hmin hβ hb0 hcontract hdim Q hQ c heq

end Papers.pisot.Pisot.General20
