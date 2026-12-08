/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Perron
public import Papers.pisot.Pisot.Target
public import Papers.pisot.Pisot.StripNative
public import Mathlib.Algebra.Polynomial.RingDivision

public section

/-! The coordinate and strip lemmas instantiated for the original native
Pisot hypotheses. This module contains no spectral assertion. -/
noncomputable section
open scoped BigOperators
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- The additive height of a population vector computed with the tile lengths. -/
@[expose] def physicalHeight (ℓ : Letter → ℝ) : Population →+ ℝ :=
  Perron.populationHeight ℓ

@[simp] theorem physicalHeight_step (ℓ : Letter → ℝ) (i : Letter) :
    physicalHeight ℓ (step i) = ℓ i := by
  classical
  simp [physicalHeight, Perron.populationHeight, step, Pi.single_apply]

theorem real_root_of_isIrreduciblePisot (σ : Substitution) (β : ℝ)
    (hPisot : IsIrreduciblePisot σ β) :
    Polynomial.aeval β (rationalCharpoly σ) = 0 := by
  have hmap := Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℚ ℝ ℂ) β (rationalCharpoly σ)
  have hz : (IsScalarTower.toAlgHom ℚ ℝ ℂ)
      (Polynomial.aeval β (rationalCharpoly σ)) = 0 := hmap.symm.trans hPisot.2.2.1
  exact (IsScalarTower.toAlgHom ℚ ℝ ℂ).injective (hz.trans (map_zero _).symm)

/-- The specified real eigenvalue cannot be rational in any alphabet size at least two. -/
theorem native_pisot_root_ne_rat [Nat.AtLeastTwo AlphabetSize.card] (σ : Substitution) (β : ℝ)
    (hPisot : IsIrreduciblePisot σ β) (q : ℚ) : β ≠ (q : ℝ) := by
  intro h
  have hdeg : (rationalCharpoly σ).natDegree ≠ 1 := by
    rw [rationalCharpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.AtLeastTwo.ne_one
  exact hPisot.1.aeval_ne_zero_of_natDegree_ne_one hdeg ⟨q, h.symm⟩
    (real_root_of_isIrreduciblePisot σ β hPisot)

theorem perron_eigenrelation (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hlen : IsPerronLength σ β ℓ) (j : Letter) :
    β * ℓ j = ∑ i, (incidence σ i j : ℚ) • ℓ i := by
  simpa [Algebra.smul_def, mul_comm] using (hlen.2 j).symm

theorem perron_coordinates_independent (σ : Substitution) (β : ℝ)
    (ℓ : Letter → ℝ) (hPisot : IsIrreduciblePisot σ β)
    (hlen : IsPerronLength σ β ℓ) :
    LinearIndependent ℚ ℓ := by
  apply Perron.independent_of_irreducible_charpoly β ℓ
    ((incidence σ).map (Int.castRingHom ℚ))
  · exact hPisot.1
  · exact real_root_of_isIrreduciblePisot σ β hPisot
  · intro hzero
    have h := hlen.1 0
    simp [hzero] at h
  · exact perron_eigenrelation σ β ℓ hlen

theorem physicalHeight_injective (σ : Substitution) (β : ℝ)
    (ℓ : Letter → ℝ) (hPisot : IsIrreduciblePisot σ β)
    (hlen : IsPerronLength σ β ℓ) :
    Function.Injective (physicalHeight ℓ) :=
  Perron.populationHeight_injective ℓ
    (perron_coordinates_independent σ β ℓ hPisot hlen)

theorem physicalHeight_pushPopulation (σ : Substitution) (β : ℝ)
    (ℓ : Letter → ℝ) (hlen : IsPerronLength σ β ℓ) (u : Population) :
    physicalHeight ℓ (pushPopulation σ u) = β * physicalHeight ℓ u :=
  Perron.populationHeight_mulVec β ℓ (incidence σ)
    (perron_eigenrelation σ β ℓ hlen) u

/-- Uniform division on every inflation of a fixed native signed chain.
The height, its injectivity, and all support bounds are derived internally
from the original matrix hypotheses and positive Perron lengths. -/
theorem native_pisot_iterate_band_division
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hPisot : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (A : Laurent) (hA : A ≠ 0) (C : Chain) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      Strip.chainL1 ((edgeSubstitution σ)^[n] C) ≤
        K * Strip.chainL1 (fun i => (alpha σ)^[n] A *
          ((edgeSubstitution σ)^[n] C) i) := by
  obtain ⟨K, hK, h⟩ := Strip.native_iterate_band_division
    (physicalHeight ℓ) (physicalHeight_injective σ β ℓ hPisot hlen)
    (fun i => by simpa using (hlen.1 i).le) A hA C
  exact ⟨K, hK, h σ β (lt_trans zero_lt_one hPisot.2.1)
    (physicalHeight_pushPopulation σ β ℓ hlen)⟩


end Papers.pisot.Pisot.Native
