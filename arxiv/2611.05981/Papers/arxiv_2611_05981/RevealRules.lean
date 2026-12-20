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

public import Papers.arxiv_2611_05981.RevealTranscript
public import Papers.arxiv_2611_05981.BallSensitivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bottom-up subtree tests in Algorithm 1
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m : ℕ}

/-- The window endpoints are a and 1-a, with the width-dependent a of Algorithm 1. -/
@[expose] def window (k : ℕ) : ℝ :=
  (1 + Real.exp (2 * (max 1 (Real.log (Real.log k))) ^ (3 / 4 : ℝ)))⁻¹

variable (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)

/-- Variables at exactly the specified distance from the root. -/
@[expose] def layer : ℕ → Finset (Fin n)
  | 0 => {o}
  | r + 1 => variableBall (coVariables F I) (r + 1) o \ variableBall (coVariables F I) r o

/-- At a vertex v of depth r, the child clauses are the incident clauses
with all other variables strictly farther from the root. -/
@[expose] def branches (r : ℕ) (v : Fin n) : Finset (Fin m) :=
  (incidentClauses F I v).filter fun j ↦
    Disjoint ((F j).vars.erase v) (variableBall (coVariables F I) r o)

/-- Descendants of v, including v, through t further levels. -/
@[expose] def below : ℕ → ℕ → Fin n → Finset (Fin n)
  | 0, _, v => {v}
  | t + 1, r, v => insert v ((branches F I o r v).biUnion fun j ↦
      ((F j).vars.erase v).biUnion (below t (r + 1)))

/-- The conditional support in a subtree U given the revealed bits in U.
All assignments outside U are counted with the same multiplicity. -/
@[expose] def extensions (U R : Finset (Fin n)) (a : ↥R → Bool) : Finset (Assignment n) :=
  (solutions F (I.filter fun j ↦ (F j).vars ⊆ U)).filter fun y ↦
    ∀ i : ↥R, i.val ∈ U → y i = a i

/-- Probability of a specified bit under the conditional uniform law.
Empty support has probability zero in this definition. -/
@[expose] def marginal (U R : Finset (Fin n)) (a : ↥R → Bool) (v : Fin n) (b : Bool) : ℝ :=
  let E := extensions F I U R a
  if E.Nonempty then ((E.filter fun y ↦ y v = b).card : ℝ) / E.card else 0

theorem extensions_self {x : Assignment n} (hx : Satisfies F I x) (U R : Finset (Fin n)) :
    x ∈ extensions F I U R (fun i ↦ x i) :=
  mem_filter.mpr ⟨mem_solutions.mpr fun j hj ↦ hx j (mem_filter.mp hj).1, fun _ _ ↦ rfl⟩

/-- Freeze all children of the clause when at least two have positive
probability of making their respective literals true. -/
@[expose] def clauseRule (t r : ℕ) (v : Fin n) (j : Fin m) : Rule n := fun R a ↦
  let C := (F j).vars.erase v
  let U := below F I o t (r + 1)
  if 2 ≤ (C.filter fun u ↦ 0 < marginal F I (U u) R a u ((F j).sign u)).card
    then C.biUnion U else ∅

/-- At v, use the reveals from the child clauses before testing the window. -/
@[expose] def windowRule (k t r : ℕ) (v : Fin n) : Rule n := fun R a ↦
  let U := below F I o t r v
  let q := marginal F I U R a v true
  if window k ≤ q ∧ q ≤ 1 - window k then ∅ else U

/-- Rules for a single variable with t further levels available. -/
@[expose] def vertexRules (k t r : ℕ) (v : Fin n) : List (Rule n) :=
  (match t with
    | 0 => []
    | s + 1 => (branches F I o r v).toList.map (clauseRule F I o s r v)) ++
  [windowRule F I o k t r v]

/-- For a ball of depth L+1, visit the layers from the boundary to the root. -/
@[expose] def rules (k L : ℕ) : List (Rule n) :=
  (List.range (L + 2)).reverse.flatMap fun r ↦
    (layer F I o r).toList.flatMap (vertexRules F I o k (L + 1 - r) r)

/-- Freeze the boundary and all variables outside the ball. For each failed
retention coin also freeze its entire depth-one subtree. -/
@[expose] def initial (L : ℕ) (b : Assignment n) : Finset (Fin n) :=
  (variableBall (coVariables F I) L o)ᶜ ∪
    ((layer F I o 1).filter fun v ↦ b v = false).biUnion (below F I o L 1)

end

end

end Papers.arxiv_2611_05981.Reveal
