/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum

/-! # Ordered eigenvalues of the complexification of a real symmetric matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

variable {d : Type*} {H : Matrix d d ℝ}

/-- Entrywise inclusion into the complex numbers takes a real symmetric matrix
to a Hermitian matrix. -/
theorem realMatrix_complex_isHermitian (hH : H.IsHermitian) :
    (H.map Complex.ofReal).IsHermitian :=
  hH.map _ (fun x ↦ by simp)

/-- The ordered eigenvalues are unchanged by complexification, including multiplicities. -/
theorem realMatrix_complex_orderedEigenvalues [Fintype d] [DecidableEq d] (hH : H.IsHermitian) :
    (realMatrix_complex_isHermitian hH).eigenvalues₀ = hH.eigenvalues₀ := by
  have hroots : (H.map Complex.ofReal).charpoly.roots = H.charpoly.roots.map Complex.ofReal := by
    change (H.map Complex.ofRealHom).charpoly.roots = H.charpoly.roots.map Complex.ofRealHom
    rw [Matrix.charpoly_map, hH.splits_charpoly.roots_map_of_injective Complex.ofReal_injective]
  rw [← List.ofFn_inj, ← (realMatrix_complex_isHermitian hH).sort_roots_charpoly_eq_eigenvalues₀,
    ← hH.sort_roots_charpoly_eq_eigenvalues₀, hroots, Multiset.map_map]
  rfl

end Papers.arxiv_2612_50207
