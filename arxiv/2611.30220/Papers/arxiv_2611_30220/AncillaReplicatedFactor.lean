/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Determinant factor for a spectrum repeated over a uniform ancillary space. -/
public section
noncomputable section
open scoped BigOperators
namespace Papers.arxiv_2611_30220.AncillaLimit

/-- The reciprocal determinant after adjoining a uniform ancilla of dimension `k + 1`. -/
@[expose] def replicatedFactor {I : Type*} [Fintype I] (w : I → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (∏ i, (1 + t * w i / (k + 1 : ℕ)))⁻¹ ^ (k + 1)

end Papers.arxiv_2611_30220.AncillaLimit
