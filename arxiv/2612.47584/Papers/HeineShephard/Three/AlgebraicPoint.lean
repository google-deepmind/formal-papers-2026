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

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Rat
public import Papers.HeineShephard.PlanarRealization.RationalCAD

/-!
# Algebraic points of rational semialgebraic sets

Project out the first coordinate and choose an algebraic point in the
projection by induction. Above that point the remaining sign tests are
univariate polynomials over the real algebraic numbers. At a transcendental
lift each nonzero polynomial has locally constant sign, so a nearby rational
lift works. This argument also treats lower-dimensional and isolated cells.
-/

@[expose] public section

noncomputable section

open MvPolynomial TauCeti Filter
open scoped Topology
namespace Papers.HeineShephard.Planar.RationalSigns

variable {n : ℕ}

private theorem specialize {x : Fin n → ℝ} (hx : ∀ i, IsAlgebraic ℚ (x i))
    (p : MvPolynomial (Fin (n + 1)) ℚ) :
    ∃ q : Polynomial (algebraicClosure ℚ ℝ),
      ∀ t : ℝ, ev (Fin.cons t x) p = Polynomial.aeval t q := by
  let A := algebraicClosure ℚ ℝ
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C (algebraMap ℚ A a), fun t => ?_⟩
    rw [ev, eval₂Hom_C, Polynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply ℚ A ℝ a
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨f + g, fun t => by rw [map_add, hf, hg, map_add]⟩
  | mul_X p i hp =>
    obtain ⟨f, hf⟩ := hp
    cases i using Fin.cases with
    | zero =>
      refine ⟨f * Polynomial.X, fun t => ?_⟩
      rw [map_mul, hf, map_mul, Polynomial.aeval_X, ev, eval₂Hom_X', Fin.cons_zero]
    | succ i =>
      let a : A := ⟨x i, mem_algebraicClosure_iff.mpr (hx i)⟩
      refine ⟨f * Polynomial.C a, fun t => ?_⟩
      rw [map_mul, hf, map_mul, Polynomial.aeval_C, ev, eval₂Hom_X', Fin.cons_succ]
      rfl

private theorem signs_near {x : Fin n → ℝ} (hx : ∀ i, IsAlgebraic ℚ (x i))
    {t : ℝ} (ht : Transcendental ℚ t)
    (F : Finset (MvPolynomial (Fin (n + 1)) ℚ)) :
    ∀ᶠ u in 𝓝 t, Agree F (Fin.cons t x) (Fin.cons u x) := by
  unfold Agree
  apply (eventually_all_finset F).mpr
  intro p _
  obtain ⟨q, hq⟩ := specialize hx p
  simp_rw [hq]
  by_cases hz : q = 0
  · simp [hz]
  have hne : Polynomial.aeval t q ≠ 0 :=
    fun h => ht.algebraicClosure ⟨q, hz, h⟩
  have hc : ContinuousAt (fun u : ℝ => Polynomial.aeval u q) t := q.continuousAt_aeval
  rcases hne.lt_or_gt with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with u hu
    exact (sign_eq_neg_one_iff.mpr h).trans (sign_eq_neg_one_iff.mpr hu).symm
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with u hu
    exact (sign_eq_one_iff.mpr h).trans (sign_eq_one_iff.mpr hu).symm

private theorem algebraic_fin {s : Set (Fin n → ℝ)} (hs : Controlled (fun x => x ∈ s))
    (hne : s.Nonempty) : ∃ x ∈ s, ∀ i, IsAlgebraic ℚ (x i) := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨_, ⟨z, hz, rfl⟩, hx⟩ := ih hs.tail (hne.image Fin.tail)
    obtain ⟨F, hF⟩ := hs
    have hlift : ∃ t : ℝ, IsAlgebraic ℚ t ∧ Agree F z (Fin.cons t (Fin.tail z)) := by
      by_cases ht : IsAlgebraic ℚ (z 0)
      · exact ⟨z 0, ht, by rw [Fin.cons_self_tail]; exact fun _ _ => rfl⟩
      have ha := signs_near hx (t := z 0) ht F
      rw [Fin.cons_self_tail] at ha
      have hd : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
      obtain ⟨_, hy, q, rfl⟩ := mem_closure_iff_nhds.mp (hd (z 0)) _ ha
      exact ⟨q, isAlgebraic_ratCast ℚ q, hy⟩
    obtain ⟨t, ht, ha⟩ := hlift
    refine ⟨_, (hF _ _ ha).mp hz, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact ht
    | succ j => simpa only [Fin.cons_succ] using hx j

/-- A nonempty predicate controlled by finitely many rational polynomial
signs has a point all of whose coordinates are algebraic over ℚ. -/
theorem Controlled.algebraic {σ : Type} [Finite σ] {P : (σ → ℝ) → Prop}
    (h : Controlled P) (hne : ∃ x, P x) : ∃ x, P x ∧ ∀ i, IsAlgebraic ℚ (x i) := by
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let s := {x : Fin d → ℝ | P (x ∘ e)}
  have hs : Controlled (fun x => x ∈ s) := h.reindex e
  obtain ⟨x, hx⟩ := hne
  have hmem : x ∘ e.symm ∈ s := by simpa [s, Function.comp_def] using hx
  obtain ⟨y, hy, ha⟩ := algebraic_fin hs ⟨_, hmem⟩
  exact ⟨y ∘ e, hy, fun i => ha (e i)⟩

end Papers.HeineShephard.Planar.RationalSigns

end

end
