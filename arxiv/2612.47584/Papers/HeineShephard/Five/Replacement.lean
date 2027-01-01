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

public import Papers.HeineShephard.Five.Chambers
public import Papers.HeineShephard.Five.PrismVariation

/-!
# Replacing one summand of the last mixed difference

Expand the last difference of (5.2) before compressing any lists.
Only the assignment consisting of d − 1 copies of the distinguished
body changes. Its contribution against a test polytope stays fixed.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry Finset MeasureTheory Sharp
open scoped Pointwise NNReal

variable {m n : ℕ}

private theorem monomial_of_assignment (f : Fin m → Fin n) :
    ∃ a : Fin n → ℕ, (∑ i, a i) = m ∧ ∀ x : Fin n → ℝ, power a x = ∏ j, x (f j) := by
  let a := fun i => ∑ j, if f j = i then 1 else 0
  refine ⟨a, ?_, ?_⟩
  · unfold a
    rw [sum_comm]
    simp
  · intro x
    unfold power a
    simp_rw [← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    rw [prod_eq_single (f j)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

theorem first_expansion (K : Fin n → Body (m + 1)) (X : Body (m + 1))
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    first (weightedSum K x) X = ∑ f : Fin m → Fin n, (∏ j, x (f j)) *
      mixedVolume volume (Fin.cons X (fun j => K (f j))) := by
  let T := (mixedVolumeMultilinear (E := Space (m + 1)) volume (m + 1)).curryLeft X
  have he := T.map_sum (fun (_ : Fin m) (i : Fin n) => x i • K i)
  refine he.trans (sum_congr rfl fun f _ => ?_)
  let r : Fin m → ℝ≥0 := fun j => ⟨x (f j), hx (f j)⟩
  have h := MultilinearMap.map_smul_univ T r (fun j => K (f j))
  change T (fun j => r j • K (f j)) = _
  rw [h]
  change ((∏ j, r j : ℝ≥0) : ℝ) * _ = _
  rw [NNReal.coe_prod]
  rfl

theorem first_weighted (A : Body (m + 1)) (K : Fin n → Body (m + 1))
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    first A (weightedSum K x) = ∑ i, x i * first A (K i) := by
  let T := (mixedVolumeMultilinear (E := Space (m + 1)) volume (m + 1)).curryLeft
  change T (∑ i, x i • K i) (fun _ => A) = _
  rw [map_sum, _root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  let r : ℝ≥0 := ⟨x i, hx i⟩
  change T (r • K i) _ = _
  rw [map_smul]
  rfl

/-- All assignments except the constant one with value i are unchanged. -/
private theorem final_difference (Q : Fan (m + 1)) (K : Fin n → Body (m + 1))
    (hK : ∀ i, IsFiniteHull (K i : Set (Space (m + 1)))) (i : Fin n)
    (Z : Body (m + 1)) (hz : IsFiniteHull (Z : Set (Space (m + 1))))
    (he : ∀ P, Q.IsTest P → first Z P = first (K i) P) :
    Generated Q K (fun x P =>
      (first (weightedSum K x) (weightedSum K x) - first (weightedSum K x) P) +
        x i ^ m * (first Z (weightedSum K x) - first (K i) (weightedSum K x))) := by
  let f₀ : Fin m → Fin n := fun _ => i
  let term (f : Fin m → Fin n) (x : Fin n → ℝ) (P : Body (m + 1)) :=
    (∏ j, x (f j)) * (mixedVolume volume (Fin.cons (weightedSum K x) (fun j => K (f j))) -
      mixedVolume volume (Fin.cons P (fun j => K (f j))))
  have ht (f : Fin m → Fin n) : Generated Q K (term f) := by
    obtain ⟨a, ha, hp⟩ := monomial_of_assignment f
    refine (Generated.mixed Q K (fun j => K (f j)) (fun _ => hK _) a ha).congr ?_
    exact fun x _ _ _ => by rw [hp]
  have hs : Generated Q K (fun x P =>
      x i ^ m * (first Z (weightedSum K x) - first Z P)) := by
    obtain ⟨a, ha, hp⟩ := monomial_of_assignment f₀
    refine (Generated.mixed Q K (fun _ => Z) (fun _ => hz) a ha).congr ?_
    intro x _ P _
    rw [hp]
    simp [f₀, first]
  refine (hs.add (Generated.sum (univ.erase f₀) term (fun f _ => ht f))).congr ?_
  intro x hx P hp
  have hh : first (weightedSum K x) (weightedSum K x) - first (weightedSum K x) P =
      term f₀ x P + ∑ f ∈ univ.erase f₀, term f x P := by
    rw [add_sum_erase univ (fun f => term f x P) (mem_univ f₀),
      first_expansion _ _ hx, first_expansion _ _ hx, ← sum_sub_distrib]
    exact sum_congr rfl fun f _ => (mul_sub _ _ _).symm
  have hh' : term f₀ x P = x i ^ m * (first (K i) (weightedSum K x) - first (K i) P) := by
    simp [term, f₀, first]
  rw [hh, hh', he P hp]
  ring

/-- The modified comparison identity in the proof of Proposition 5.3. -/
theorem Fan.replace (Q : Fan (m + 1)) (K : Fin n → Body (m + 1))
    (hK : ∀ i, IsFiniteHull (K i : Set (Space (m + 1)))) (i : Fin n)
    (Z : Body (m + 1)) (hz : IsFiniteHull (Z : Set (Space (m + 1))))
    (he : ∀ P, Q.IsTest P → first Z P = first (K i) P) :
    Generated Q K (fun x P => volumeFunction K x +
      x i ^ m * (first Z (weightedSum K x) - first (K i) (weightedSum K x)) - bodyVolume P) := by
  let f (k : ℕ) (x : Fin n → ℝ) (P : Body (m + 1)) :=
    mixedVolume volume (blend (m + 1) k (weightedSum K x) P)
  have hg := Generated.sum (range m) (fun k x P => f (k + 1) x P - f k x P)
    (fun _ hk => Q.mixed_difference K hK (mem_range.mp hk).le)
  refine (hg.add (final_difference Q K hK i Z hz he)).congr ?_
  intro x _ P _
  have hdim : Module.finrank ℝ (Space (m + 1)) = m + 1 := by simp
  rw [sum_range_sub (fun k => f k x P)]
  unfold f
  rw [blend_permute_mixed _ _ (le_refl m), blend_full, blend_zero, mixedVolume_diagonal volume hdim]
  have hh (A : Body (m + 1)) : first A A = bodyVolume A := by
    unfold first
    rw [show Fin.cons A (fun _ : Fin m => A) = (fun _ : Fin (m + 1) => A) by
      funext j; exact Fin.cases rfl (fun _ => rfl) j, mixedVolume_diagonal volume hdim]
    rfl
  rw [hh]
  unfold first volumeFunction bodyVolume
  ring

end Papers.HeineShephard.Comparison

end
