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

public import Papers.arxiv_2611_05981.OrdinaryObservable
public import Papers.arxiv_2611_05981.OrdinaryStar

/-!
# Multilinearity of both weights conditional on the unconditioned data
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A : Type} {d N : ℕ} {p Q : A → ℝ}

/-- Apply the unconditioned marginal to the first component and preserve the sign. -/
@[expose] def tag (p : A → ℝ) (z : A × Bool) := (p z.1, z.2)

/-- Project an incident clause to its marginals and literal signs. -/
@[expose] def observe (p : A → ℝ) (z : Row A d) : Row ℝ d := (tag p ∘ z.1, z.2)

/-- Product of clause acceptance factors, retaining the root sign. -/
@[expose] def rowFactor (p : A → ℝ) (b : Bool) (z : Row A d) :=
  if z.2 = b then 1 - risk (flip p) z.1 else 1

theorem row_product (x : Fin N → Row A d) (b : Bool) :
    weight b (array p x) (labels x) = ∏ j, rowFactor p b (x j) := rfl

variable [Fintype A] {μ : CoreLaw.Dist A}

theorem Same.flip (h : Same μ p Q p) :
    Same (Ordinary.pair μ fair) (tag p) (Ordinary.flip Q) (Ordinary.flip p) := by
  intro φ
  rw [E_pair, E_pair, E_comm μ, E_comm μ]
  exact E_congr fun b _ ↦ h.sign b (fun r ↦ φ (r, b))

theorem Same.row (h : Same μ p Q p) (d : ℕ) (b : Bool) :
    Same (Ordinary.row μ d) (observe p) (rowFactor Q b) (rowFactor p b) := by
  intro φ
  rw [Ordinary.row, E_pair, E_pair, E_comm (Pinning.iid _ d), E_comm (Pinning.iid _ d)]
  refine E_congr fun c _ ↦ ?_
  by_cases he : c = b
  · simp only [rowFactor, he, ↓reduceIte]
    exact (h.flip.iid d).compl (fun z ↦ φ (z, b))
  simp only [rowFactor, he, ↓reduceIte]

theorem Same.weight (h : Same μ p Q p) (d N : ℕ) (b : Bool) :
    Same (Pinning.iid (Ordinary.row μ d) N) (fun x ↦ observe p ∘ x)
      (fun x ↦ TreeUpdate.weight b (array Q x) (labels x))
      (fun x ↦ TreeUpdate.weight b (array p x) (labels x)) :=
  (h.row d b).iid N

theorem Same.normalizer (h : Same μ p Q p) (d N : ℕ) :
    Same (Pinning.iid (Ordinary.row μ d) N) (fun x ↦ observe p ∘ x)
      (fun x ↦ TreeUpdate.normalizer (array Q x) (labels x))
      (fun x ↦ TreeUpdate.normalizer (array p x) (labels x)) :=
  (h.weight d N false).add (h.weight d N true)

theorem Same.reweight (h : Same μ p Q p) (hq : ∀ a, p a ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : 0 < d) (N : ℕ) (f : (Fin N → Row ℝ d) → ℝ) :
    E (Pinning.iid (Ordinary.row μ d) N) (fun x ↦
      TreeUpdate.normalizer (array Q x) (labels x) /
      TreeUpdate.normalizer (array p x) (labels x) * f (observe p ∘ x)) =
      E (Pinning.iid (Ordinary.row μ d) N) (fun x ↦ f (observe p ∘ x)) := by
  let G := fun x : Fin N → Row ℝ d ↦ f x / TreeUpdate.normalizer (values x) (labels x)
  apply Eq.trans _ (Eq.trans (h.normalizer d N G) _)
  · refine E_congr fun x _ ↦ ?_
    change _ = f (observe p ∘ x) / TreeUpdate.normalizer (array p x) (labels x) *
      TreeUpdate.normalizer (array Q x) (labels x)
    ring
  refine E_congr fun x _ ↦ ?_
  have hn : 0 < TreeUpdate.normalizer (array p x) (labels x) :=
    add_pos (weight_pos h₁ _ _ _ (fun _ _ ↦ hq _)) (weight_pos h₁ _ _ _ (fun _ _ ↦ hq _))
  exact div_mul_cancel₀ _ hn.ne'

end

end

end Papers.arxiv_2611_05981.Ordinary
