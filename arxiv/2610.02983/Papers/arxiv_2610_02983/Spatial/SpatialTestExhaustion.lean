module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.SubdomainRestriction

/-! Every original compactly supported test lies eventually inside an
increasing open exhaustion. The index is allowed to depend on the test. -/
public noncomputable section

open MeasureTheory Filter Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem SpatialTest.eventually_support_subset (φ : SpatialTest S)
    (T : ℕ → Set (SpatialCoordinates d)) (hT : ∀ n, IsOpen (T n))
    (hm : Monotone T) (hc : S ⊆ ⋃ n, T n) :
    ∀ᶠ n in atTop, tsupport φ.value ⊆ T n := by
  obtain ⟨N,hN⟩ := φ.compact.elim_directed_cover T hT (φ.support.trans hc)
    (fun i j => ⟨max i j,hm (le_max_left i j),hm (le_max_right i j)⟩)
  exact eventually_atTop.mpr ⟨N,fun n hn => hN.trans (hm hn)⟩

end Papers.arxiv_2610_02983
