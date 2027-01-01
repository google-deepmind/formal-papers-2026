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

public import Papers.HeineShephard.Effective.EffectiveNets
public import Papers.HeineShephard.Reduction.BoundaryStep

namespace Papers.HeineShephard

/-!
# Exact rational arithmetic for the dimensional lift

Casting the coefficients commutes with the two operations used to
pass from (17,3) to all larger pairs. Both preserve effective coding.
-/

@[expose] public section Reduction
noncomputable section
open VolumePolynomials
open MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace Arithmetic

/-- Cast a rational homogeneous coefficient array to real entries. -/
def realArray {n d : ℕ} (c : RationalArray n d) : Coefficients n d :=
  fun α => (c α : ℝ)

theorem shifted_cast {n d : ℕ} (i : Fin n) (k : ℕ) (c : RationalArray n d) :
    realArray (shifted i k c) = shifted i k (realArray c) := by
  funext β
  simp only [realArray, shifted, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro α _
  split <;> simp

theorem pad_cast {n d : ℕ} (k : ℕ) (c : RationalArray n d) :
    realArray (pad k c) = pad k (realArray c) := by
  funext β
  simp only [realArray, pad, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro α _
  split <;> simp

theorem shifted_primrec {α : Type} [Primcodable α] {n d : ℕ}
    {c : α → RationalArray n d} (h : ∀ β, RationalPrimrec (fun x => c x β))
    (i : Fin n) (k : ℕ) (β : MultiIndex n (d + k)) :
    RationalPrimrec (fun x => shifted i k (c x) β) := by
  unfold shifted
  apply finite_sum
  intro γ
  by_cases hc : shift i k γ = β
  · simp only [ite_eq_left hc]
    exact h γ
  · simp only [ite_eq_right hc]
    exact const _

theorem pad_primrec {α : Type} [Primcodable α] {n d : ℕ}
    {c : α → RationalArray n d} (h : ∀ β, RationalPrimrec (fun x => c x β))
    (k : ℕ) (β : MultiIndex (n + k) d) :
    RationalPrimrec (fun x => pad k (c x) β) := by
  unfold pad
  apply finite_sum
  intro γ
  by_cases hc : Finsupp.mapDomain (Fin.castAdd k) (exponent γ) = exponent β
  · simp only [ite_eq_left hc]
    exact h γ
  · simp only [ite_eq_right hc]
    exact const _

end Arithmetic

end
end Reduction

end Papers.HeineShephard
