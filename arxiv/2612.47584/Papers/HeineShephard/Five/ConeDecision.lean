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

public import Papers.HeineShephard.Five.ZonotopeList
public import Papers.HeineShephard.Decidability.PolytopeSearch.Certificates
public import Papers.HeineShephard.VolumePolynomial.RationalPolytopeRepresentation

/-!
# Testing inequalities on an integer normal cone

A vector w is nonnegative on the whole cone precisely when its value
cannot be made at most −1. Homogeneity removes the strict inequality,
so the same rational Fourier–Motzkin procedure applies.
-/

namespace Papers.HeineShephard

@[expose] public section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials BodySupport

namespace GridAlgorithm

variable {d : ℕ}

open RationalElimination PolytopeSearch

/-- Lists of lattice vectors, with coordinates indexed by a finite ordinal. -/
abbrev Points (d : ℕ) := List (Fin d → ℤ)

/-- Membership in the cone presented by a list of rows. -/
def Allowed (R : Points d) (u : Normal d) : Prop :=
  ∀ z ∈ R, 0 ≤ u (latticeCast d z)

/-- Feasibility of a finite rational system over the reals. -/
def feasible (S : List (Inequality d)) : Bool :=
  (eliminateAll S).all fun p => decide (0 ≤ p.bound)

theorem feasible_iff (S : List (Inequality d)) :
    feasible S = true ↔ ∃ x, Satisfies S x := by
  rw [← eliminateAll_correct]
  simp [feasible, Satisfies, Inequality.Holds, Inequality.value]

/-- Row for the test u(z) ≥ b. -/
def atLeast (z : Fin d → ℤ) (b : ℚ) : Inequality d := ⟨fun i => -(z i : ℚ), -b⟩

theorem atLeast_iff (z : Fin d → ℤ) (b : ℚ) (x : Space d) :
    (atLeast z b).Holds x ↔ b ≤ normal x (latticeCast d z) := by
  simp [atLeast, Inequality.Holds, Inequality.value, normal_apply, mul_comm]

/-- Check whether u(w) ≥ 0 is implied by the given rows. -/
def implied (R : Points d) (w : Fin d → ℤ) : Bool :=
  !feasible (atLeast (-w) 1 :: R.map (fun z => atLeast z 0))

theorem implied_iff (R : Points d) (w : Fin d → ℤ) :
    implied R w = true ↔ ∀ u : Normal d, Allowed R u → 0 ≤ u (latticeCast d w) := by
  simp only [implied, Bool.not_eq_true', ← Bool.not_eq_true, feasible_iff, Satisfies,
    List.forall_mem_cons, List.forall_mem_map, atLeast_iff, Rat.cast_zero, Rat.cast_one, map_neg]
  constructor
  · intro h u hu
    by_contra! hneg
    let a := -u (latticeCast d w)
    have ha : 0 < a := neg_pos.mpr hneg
    obtain ⟨x, hx⟩ := normal_surjective (a⁻¹ • u)
    apply h
    refine ⟨x, ?_, ?_⟩
    · rw [hx]
      change 1 ≤ -(a⁻¹ * u (latticeCast d w))
      rw [← mul_neg, inv_mul_cancel₀ ha.ne']
    · intro z hz
      rw [hx]
      exact mul_nonneg (inv_nonneg.mpr ha.le) (hu z hz)
  · rintro h ⟨x, hx, hr⟩
    linarith [h (normal x) hr]

end GridAlgorithm

end Comparison

end

end Papers.HeineShephard
