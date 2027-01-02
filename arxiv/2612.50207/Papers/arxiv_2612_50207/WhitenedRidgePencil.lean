/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeRoots
public import Papers.arxiv_2612_50207.RidgeWhiteningBounds

/-! # The symmetric matrix associated with the ridge pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- The whitened matrix H in Appendix B.1, formed from the two marginal ridge
matrices and the off-diagonal blocks of the joint Gram matrix. -/
noncomputable def whitenedRidgePencil (S : Matrix I I ℝ) (x y : ℝ) : Matrix I I ℝ :=
  let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
  W * ridgeCrossMatrix S * W

end Papers.arxiv_2612_50207
