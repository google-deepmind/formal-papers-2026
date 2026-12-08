/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Target
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Zero

public section

/-! # Complex eigenspaces of a native Pisot incidence matrix

Irreducibility over ℚ makes the characteristic polynomial separable.
Cayley–Hamilton then gives a semisimple complex endomorphism, and each
of its characteristic roots has multiplicity one.
-/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

theorem incidence_complex_charpoly (σ : Substitution) :
    ((incidence σ).map (Int.castRingHom ℂ)).mulVecLin.charpoly =
      (rationalCharpoly σ).map (algebraMap ℚ ℂ) := by
  rw [Matrix.charpoly_mulVecLin, rationalCharpoly, ← Matrix.charpoly_map]
  apply congrArg Matrix.charpoly
  ext i j
  simp

theorem incidence_complex_charpoly_separable (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) :
    ((incidence σ).map (Int.castRingHom ℂ)).mulVecLin.charpoly.Separable := by
  rw [incidence_complex_charpoly]
  exact hP.1.separable.map

theorem incidence_iSup_eigenspace_eq_top (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) :
    (⨆ z : ℂ, Module.End.eigenspace ((incidence σ).map (Int.castRingHom ℂ)).mulVecLin z) = ⊤ :=
  (Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (incidence_complex_charpoly_separable σ β hP).squarefree
    (LinearMap.aeval_self_charpoly _)).iSup_eigenspace_eq_top

theorem incidence_eigenspace_finrank_le_one (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) (z : ℂ) :
    Module.finrank ℂ
      (Module.End.eigenspace ((incidence σ).map (Int.castRingHom ℂ)).mulVecLin z) ≤ 1 :=
  (LinearMap.finrank_eigenspace_le _ z).trans
    (Polynomial.rootMultiplicity_le_one_of_separable
      (incidence_complex_charpoly_separable σ β hP) z)

theorem incidence_eigenspace_exists_smul (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) (z : ℂ) {u v : Letter → ℂ}
    (hu : u ∈ Module.End.eigenspace ((incidence σ).map (Int.castRingHom ℂ)).mulVecLin z)
    (hu0 : u ≠ 0)
    (hv : v ∈ Module.End.eigenspace ((incidence σ).map (Int.castRingHom ℂ)).mulVecLin z) :
    ∃ c : ℂ, c • u = v := by
  let E := Module.End.eigenspace ((incidence σ).map (Int.castRingHom ℂ)).mulVecLin z
  have huE : (⟨u, hu⟩ : E) ≠ 0 := fun he ↦ hu0 (congrArg Subtype.val he)
  have hpos : 0 < Module.finrank ℂ E := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, huE⟩
  have hdim : Module.finrank ℂ E = 1 :=
    Nat.le_antisymm (incidence_eigenspace_finrank_le_one σ β hP z) hpos
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim huE (⟨v, hv⟩ : E)
  exact ⟨c, congrArg Subtype.val hc⟩


end Papers.pisot.Pisot.Native
