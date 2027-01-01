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

public import Papers.arxiv_2611_05981.TreeCountPayoff
public import Papers.arxiv_2611_05981.TreeFlowAverage

/-!
# The labelled and positional coin experiments agree
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {θ : ℝ} {N : ℕ}

theorem positional_bits (hp : θ ∈ Set.Icc (0 : ℝ) 1)
    (p : Fin N × Fin d → Fin n) (hi : Function.Injective p) (hv : ∀ i, p i ∈ V)
    (b : Fin N → Fin d → Bool) :
    (∑ c : Assignment n with (fun j i ↦ c (p (j, i))) = b, coinMass V θ c) =
      ∏ j, ∏ i, bit θ (b j i) := by
  classical
  let a := Function.extend p (Function.uncurry b) (fun _ ↦ false)
  let U := univ.image p
  have he (i) : a (p i) = b i.1 i.2 := hi.extend_apply _ _ _
  have hU : U ⊆ V := image_subset_iff.mpr fun i _ ↦ hv i
  have hg (c : Assignment n) : (fun j i ↦ c (p (j, i))) = b ↔ ∀ i ∈ U, c i = a i := by
    constructor
    · intro h u hu
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      exact (congrFun (congrFun h i.1) i.2).trans (he i).symm
    · intro h
      funext j i
      exact (h _ (mem_image_of_mem p (mem_univ (j, i)))).trans (he (j, i))
  have hh := coinMass_cylinder hU hp a
  rw [show U = univ.image p by rfl, prod_image hi.injOn] at hh
  simp only [hg]
  rw [show U = univ.image p by rfl, hh, Fintype.prod_prod_type]
  simp only [he, bit]

/-- Sampling a positional tape by reading distinct labels has the
product law even if there are other, unused bits. -/
theorem positional_average (hp : θ ∈ Set.Icc (0 : ℝ) 1)
    (p : Fin N × Fin d → Fin n) (hi : Function.Injective p) (hv : ∀ i, p i ∈ V)
    (f : (Fin N → Fin d → Bool) → ℝ) :
    ∑ c : Assignment n, coinMass V θ c * f (fun j i ↦ c (p (j, i))) =
      ∑ b, (∏ j, ∏ i, bit θ (b j i)) * f b := by
  classical
  simp only [← positional_bits hp p hi hv, sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset (Fin N → Fin d → Bool)))]
  simp

/-- On a matching formula, the normalized Hamming flow dominates the
tree's free-size statistic, averaged over all retention tapes. -/
theorem Realizes.flow {S : Finset (Shape d)} {w₀ : Plain S L}
    (h : Realizes S F I o x (L + 1) 0 o w₀) (ha : ForestAt F I o (L + 1))
    (hx : Satisfies F I x) (hp : θ ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    average k θ w₀ ≤ rootFlow F I o k L θ x := by
  classical
  change RowMatch F I o 0 o x (Realizes S F I o x L 1) w₀ at h
  obtain ⟨e, he⟩ := h
  choose l hs hl using he
  let p (i : Fin w₀.1 × Fin d) := (l i.1 i.2).val
  have ho : o ∈ layer F I o 0 := by simp [layer]
  have hv (i) : p i ∈ layer F I o 1 :=
    child_layer ho (e i.1).property (l i.1 i.2).property
  have hi : Function.Injective p := by
    rintro ⟨a, u⟩ ⟨j, w⟩ heq
    change (l a u).val = (l j w).val at heq
    have hw : (l a u).val ∈ (F (e j)).vars.erase o := heq.symm ▸ (l j w).property
    have hj := (incoming_eq ha (by omega : 0 < L + 1) ho (e a).property
      (l a u).property ho (e j).property hw).1
    have hj' := e.injective (Subtype.ext hj)
    subst j
    exact Prod.ext rfl ((l a).injective (Subtype.ext heq))
  have hm (b : Assignment n) :
      RootMatch F I o x b (attach w₀ (fun j i ↦ b (p (j, i)))) :=
    ⟨e, fun j ↦ ⟨l j, hs j, fun i ↦ ⟨rfl, hl j i⟩⟩⟩
  have hh : average k θ w₀ =
      ∑ b : Assignment n, coinMass (layer F I o 1) θ b *
        onTape k w₀ (fun j i ↦ b (p (j, i))) :=
    (positional_average hp p hi hv (onTape k w₀)).symm
  rw [hh, rootFlow_eq]
  exact sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
    ((hm b).payoff ha hx k) (coinMass_nonneg _ hp _)

end

end

end Papers.arxiv_2611_05981.Reveal
