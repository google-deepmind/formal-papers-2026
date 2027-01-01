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

public import Papers.arxiv_2611_05981.UniformProximity
public import Papers.arxiv_2611_05981.HallRepair
import Papers.arxiv_2611_05981.TreeSensitivity

/-!
# Local tree failure under independent uniform scopes

In Lemma 7.6 the literal signs can be chosen arbitrarily, even as functions of
all the scopes. Compute the failure indicator using the all-positive signing.
-/

namespace Papers.arxiv_2611_05981

open Finset

variable {n m k D : ℕ} {η : ℝ}

/-- The local tree condition is unchanged by replacing all signs. -/
public theorem LocalTreeStructure.congr {F G : Formula n m}
    (he : ∀ j, (F j).vars = (G j).vars) :
    LocalTreeStructure F k D η ↔ LocalTreeStructure G k D η := by
  have ht : LocallyTreeStructured F univ (2 * k + 4) D =
      LocallyTreeStructured G univ (2 * k + 4) D := by
    funext v
    exact propext (locallyTreeStructured_congr (fun j _ ↦ he j) _ _ v)
  unfold LocalTreeStructure
  rw [ht]

open scoped Classical in
/-- Lemma 7.6 has exactly the same failure probability for any law with
independent uniform scopes as for the random signed formula. -/
public theorem IndependentUniformScopes.tree_failure_eq {Ω : Type*} [Fintype Ω]
    {μ : Ω → ℝ} {F : Ω → Formula n m} (h : IndependentUniformScopes μ F k) (hkn : k ≤ n) :
    (∑ ω with ¬LocalTreeStructure (F ω) k D η, μ ω) =
      ∑ d : FormulaDraw n k m with ¬LocalTreeStructure (drawFormula d) k D η, drawMass hkn d := by
  let positive (s : Fin m → Finset (Fin n)) : Formula n m := fun j ↦ ⟨s j, fun _ ↦ true⟩
  let g (s : Fin m → Finset (Fin n)) :=
    if ¬LocalTreeStructure (positive s) k D η then (1 : ℝ) else 0
  have he (w : ℝ) (A : Formula n m) :
      (if ¬LocalTreeStructure A k D η then w else 0) = w * g (fun j ↦ (A j).vars) := by
    have hsame : LocalTreeStructure A k D η ↔
        LocalTreeStructure (positive (fun j ↦ (A j).vars)) k D η :=
      LocalTreeStructure.congr fun _ ↦ rfl
    simp only [g, ← hsame, mul_ite, mul_one, mul_zero]
  simp only [sum_filter, he]
  exact h.scope_average_eq hkn g

end Papers.arxiv_2611_05981
