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

public import Papers.arxiv_2611_05981.GraphClause
public import Papers.arxiv_2611_05981.CavityAvoid
public import Papers.arxiv_2611_05981.PoissonComparison

/-!
# The two components of an iid multiset sample given a binomial count
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation Module.End

variable {A B C : Type} [Fintype A] [Fintype B]

/-- Add one independent item to a multiset and average a test of the result. -/
@[expose] def prepend (μ : CoreLaw.Dist A) (g : A → C) : Module.End ℝ (Multiset C → ℝ) where
  toFun f S := E μ (fun x ↦ f ({g x} + S))
  map_add' f h := by funext S; exact E_add _ _ _
  map_smul' c f := by funext S; exact E_mul _ _ _

theorem prepend_apply (μ : CoreLaw.Dist A) (g : A → C) (f : Multiset C → ℝ) (S : Multiset C) :
    prepend μ g f S = E μ (fun x ↦ f ({g x} + S)) := rfl

theorem prepend_commute (μ : CoreLaw.Dist A) (ν : CoreLaw.Dist B) (g : A → C) (h : B → C) :
    Commute (prepend μ g) (prepend ν h) := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [mul_apply_eq_comp, prepend_apply]
  rw [E_comm]
  exact E_congr fun _ _ ↦ E_congr fun _ _ ↦ by rw [add_left_comm]

theorem prepend_pow (μ : CoreLaw.Dist A) (g : A → C) (f : Multiset C → ℝ) (S : Multiset C)
    (m : ℕ) :
    (prepend μ g ^ m) f S = E (iid μ m) (fun x ↦ f (bag (g ∘ x) + S)) := by
  induction m generalizing S with
  | zero => simp [bag, E_const]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, prepend_apply, E_iid_cons, E_pair]
    refine E_congr fun a _ ↦ ?_
    rw [ih]
    exact E_congr fun x _ ↦ by
      simp only [bag, Fin.sum_univ_succ, Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
      rw [add_assoc, add_left_comm]

/-- Mass of the degree after a Bernoulli split. -/
@[expose] def bin (m : ℕ) (p : ℝ) (j : ℕ) :=
  (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)

theorem split_sample [Fintype C] (ρ : CoreLaw.Dist C) (μ : CoreLaw.Dist A) (ν : CoreLaw.Dist B)
    (g : A → C) (h : B → C) (p : ℝ)
    (he : ∀ f : C → ℝ, E ρ f = p * E μ (f ∘ g) + (1 - p) * E ν (f ∘ h))
    (m : ℕ) (f : Multiset C → ℝ) :
    E (iid ρ m) (fun x ↦ f (bag x)) =
      ∑ j ∈ range (m + 1), bin m p j *
        E (iid ν (m - j)) (fun y ↦ E (iid μ j) fun x ↦ f (bag (h ∘ y) + bag (g ∘ x))) := by
  have hs : prepend ρ id = p • prepend μ g + (1 - p) • prepend ν h := by
    apply LinearMap.ext
    intro φ
    funext S
    exact he (fun x ↦ φ ({x} + S))
  have hc := ((prepend_commute μ ν g h).smul_left p).smul_right (1 - p)
  have hr := prepend_pow ρ id f 0 m
  simp only [Function.id_comp, add_zero] at hr
  rw [← hr, hs, hc.add_pow, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, Pi.smul_apply, nsmul_eq_mul,
    mul_apply_eq_comp, smul_pow, smul_pow, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, prepend_pow]
  simp only [add_zero, prepend_pow, bin, mul_assoc]
  rw [E_comm]

end

end

end Papers.arxiv_2611_05981.GraphLaw
