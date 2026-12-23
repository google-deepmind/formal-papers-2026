module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PruneEnd

/-!
# Coupling the depth-one retention coins
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- Extra independent bits may be averaged out when the observables agree
whenever the bits in the smaller set agree. This includes θ = 0 and θ = 1. -/
theorem coin_couple (hu : U ⊆ V) (hp : θ ∈ Set.Icc (0 : ℝ) 1)
    (f g : Assignment n → ℝ) (h : ∀ b c, (∀ i ∈ U, b i = c i) → f b = g c) :
    ∑ b, coinMass V θ b * f b = ∑ c, coinMass U θ c * g c := by
  let obs : Assignment n → (↥U → Bool) := fun b i ↦ b i
  rw [← sum_fiberwise univ obs, ← sum_fiberwise univ obs (fun a ↦ coinMass U θ a * g a)]
  refine sum_congr rfl ?_
  intro z _
  let a : Assignment n := fun i ↦ if hi : i ∈ U then z ⟨i, hi⟩ else false
  have ha : obs a = z := by funext i; simp [obs, a]
  have hz : (univ.filter fun b ↦ obs b = z) =
      (univ.filter fun b : Assignment n ↦ ∀ i ∈ U, b i = a i) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, ← ha]
    exact ⟨fun hb i hi ↦ congrFun hb ⟨i, hi⟩, fun hb ↦ funext fun i ↦ hb i i.2⟩
  rw [hz]
  have aux (S : Finset (Fin n)) (u : Assignment n → ℝ)
      (he : ∀ b, (∀ i ∈ U, b i = a i) → u b = g a) :
      (∑ b : Assignment n with ∀ i ∈ U, b i = a i, coinMass S θ b * u b) =
        (∑ b : Assignment n with ∀ i ∈ U, b i = a i, coinMass S θ b) * g a := by
    rw [sum_mul]
    exact sum_congr rfl fun b hb ↦ congrArg _ (he b (mem_filter.mp hb).2)
  rw [aux V f (fun b ↦ h b a), aux U g (fun b hb ↦
    (h b b (fun _ _ ↦ rfl)).symm.trans (h b a hb)), coinMass_cylinder hu hp,
    coinMass_cylinder (Subset.rfl : U ⊆ U) hp]

/-- The full transition law agrees, pointwise on output assignments,
even if the retained clauses are numbered in a different order. -/
theorem Trim.update_eq (h : Trim F I G J o (L + 1) x) (k : ℕ)
    (hp : θ ∈ Set.Icc (0 : ℝ) 1) :
    update F I o k L θ x y = update G J o k L θ x y := by
  unfold update
  exact coin_couple (fun _ hi ↦ h.layer_full (by omega) hi) hp _ _ fun _ _ hb ↦ h.heat_eq k hb

end

end

end Papers.arxiv_2611_05981.Reveal
