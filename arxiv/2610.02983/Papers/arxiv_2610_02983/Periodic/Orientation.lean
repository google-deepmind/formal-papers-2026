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

public import Papers.arxiv_2610_02983.Transfer.Residual

/-! One orientation parameter, with the original signs and half-open cells. -/
public section

namespace Papers.arxiv_2610_02983
/-- The two orientations selecting the periodic time difference and its corresponding cell
extension. -/
inductive Orientation where
  | plus
  | minus
  deriving DecidableEq

namespace Orientation

/-- The real sign of an orientation, positive one for plus and negative one for minus. -/
@[expose] def sign : Orientation → ℝ
  | plus => 1
  | minus => -1

/-- The periodic cellwise constant extension of a nodal sequence using the endpoint selected by
the orientation. -/
@[expose] noncomputable def extension (s : Orientation) (g : TimeGrid) {E : Type*}
    (u : g.Sequence E) : ℝ → E :=
  match s with
  | plus => g.extensionPlus u
  | minus => g.extensionMinus u

/-- The discrete time difference selected by the orientation on a periodic grid sequence. -/
@[expose] noncomputable def difference (s : Orientation) (g : TimeGrid) {E : Type*}
    [AddCommGroup E] [Module ℝ E] (u : g.Sequence E) : g.Sequence E :=
  match s with
  | plus => g.dPlus u
  | minus => g.dMinus u

theorem extension_apply (s : Orientation) (g : TimeGrid) {E F : Type*}
    (f : E → F) (u : g.Sequence E) (t : ℝ) :
    s.extension g (fun i => f (u i)) t = f (s.extension g u t) := by cases s <;> rfl

variable {H X F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {V : Submodule ℝ H} {r : Reconstruction V X}

theorem state_solves_shifted (s : Orientation) (g : TimeGrid) (l : LoadInterface r F)
    (A : X →ₗ[ℝ] X) (μ : g.Sequence ℝ) (f : g.Sequence F) (z : g.Sequence X)
    (hz : s.difference g z + g.map A z = fun i => l.Γ (f i)) :
    s.difference g z + r.shiftedSpatial g A μ z =
      g.map r.J (l.transferLoad g μ f z) := by
  cases s
  · exact l.state_solves_shifted_dPlus g A μ f z hz
  · exact l.state_solves_shifted_dMinus g A μ f z hz

end Orientation
end Papers.arxiv_2610_02983
