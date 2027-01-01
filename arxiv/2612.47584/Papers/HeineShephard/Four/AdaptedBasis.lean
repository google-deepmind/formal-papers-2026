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

public import Papers.HeineShephard.VolumePolynomial.Foundation

/-!
# Product coordinates for a subspace and a prescribed part of it

Enlarging the space of the other summands to dimension `d` is harmless.
The first factor of the resulting coordinates will contain the horizontal
parts of the fibres, even when that subspace is zero-dimensional.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.QuadraticLift

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem extend_dimension (P : Submodule ℝ V) {d : ℕ}
    (h : finrank ℝ P ≤ d) (hd : d ≤ finrank ℝ V) :
    ∃ W : Submodule ℝ V, P ≤ W ∧ finrank ℝ W = d := by
  induction d, h using Nat.le_induction with
  | base => exact ⟨P, le_rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨W, hW, hdim⟩ := ih (by omega)
    have hne : ¬ ∀ x : V, x ∈ W := by
      intro he
      have htop : W = ⊤ := eq_top_iff.mpr (fun x _ => he x)
      rw [htop, finrank_top] at hdim
      omega
    obtain ⟨x, hx⟩ := not_forall.mp hne
    exact ⟨_, hW.trans le_sup_left, (Submodule.finrank_sup_span_singleton hx).trans
      (congrArg (· + 1) hdim)⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Split off a given complement, keeping track of the two axes. -/
theorem split_axes (W U : Submodule ℝ V) (hc : IsCompl W U)
    (hw : finrank ℝ W = finrank ℝ E) (hu : finrank ℝ U = finrank ℝ F) :
    ∃ T : V ≃L[ℝ] E × F,
      (∀ v ∈ W, (T v).2 = 0) ∧ (∀ v ∈ U, (T v).1 = 0) ∧
      (∀ v, (T v).2 = 0 → v ∈ W) ∧ (∀ v, (T v).1 = 0 → v ∈ U) := by
  let f := LinearEquiv.ofFinrankEq W E hw
  let g := LinearEquiv.ofFinrankEq U F hu
  let e := W.prodEquivOfIsCompl U hc
  let T := (e.symm.trans (f.prodCongr g)).toContinuousLinearEquiv
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro v hv
    change g (e.symm v).2 = 0
    have he : e.symm v = (⟨v, hv⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left W U hc ⟨v, hv⟩
    rw [he]
    exact map_zero g
  · intro v hv
    change f (e.symm v).1 = 0
    have he : e.symm v = (0, ⟨v, hv⟩) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right W U hc ⟨v, hv⟩
    rw [he]
    exact map_zero f
  · intro v hv
    have h : (e.symm v).2 = 0 := (map_eq_zero_iff g g.injective).mp hv
    have he : ((e.symm v).1 : V) + ((e.symm v).2 : V) = v := e.apply_symm_apply v
    rw [h, Submodule.coe_zero, add_zero] at he
    exact he ▸ (e.symm v).1.property
  · intro v hv
    have h : (e.symm v).1 = 0 := (map_eq_zero_iff f f.injective).mp hv
    have he : ((e.symm v).1 : V) + ((e.symm v).2 : V) = v := e.apply_symm_apply v
    rw [h, Submodule.coe_zero, zero_add] at he
    exact he ▸ (e.symm v).2.property

/-- The subspace need only fit inside the first factor. -/
theorem flatten (P : Submodule ℝ V) (h : finrank ℝ P ≤ finrank ℝ E)
    (hd : finrank ℝ V = finrank ℝ E + finrank ℝ F) :
    ∃ T : V ≃L[ℝ] E × F, ∀ v ∈ P, (T v).2 = 0 := by
  obtain ⟨W, hW, hw⟩ := extend_dimension P h (by omega)
  obtain ⟨U, hc⟩ := Submodule.exists_isCompl W
  have hdim := Submodule.finrank_add_eq_of_isCompl hc
  obtain ⟨T, hT, _⟩ := split_axes W U hc hw (show finrank ℝ U = finrank ℝ F by omega)
  exact ⟨T, fun v hv => hT v (hW hv)⟩

end VolumePolynomials.QuadraticLift

end

end

end Papers.HeineShephard
