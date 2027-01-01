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

public import Papers.arxiv_2611_05981.PlantedRecJoint

/-!
# The planted distributional recursion at every finite depth
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Ordinary

/-- A uniformly random revealed spin. -/
@[expose] def pinned : Process leaf where
  law := pack fair id
  joint _ := 1 / 2
  nonneg _ := by norm_num
  atoms t := by
    refine (atom_pack fair t).trans ?_
    change fair.wt t = 1 / 2 * (Fintype.card Unit : ℝ)
    simp only [one_div, Fintype.card_unique, Nat.cast_one, mul_one]
    exact GraphLaw.fair_wt t

/-- Law of a fully revealed uniform bit, viewed as a random posterior. -/
@[expose] def initial := pack fair (fun b ↦ if b then (1 : BitProb) else 0)

theorem initial_eq : pinned.rootLaw = initial := by
  refine measure_eq fun f _ hf ↦ ?_
  change mean ((pack fair id).map (fun b ↦ if b then (1 : BitProb) else 0)) f = _
  rw [mean_map _ (measurable_of_finite _) hf.continuous.measurable, mean_pack,
    initial, mean_pack]
  rfl

/-- Planted tree to depth `r`. The entire law factors over the root spin,
degree, satisfying sign patterns and independent children by `Process.joint_step`. -/
@[expose] def plantedTree (d : ℕ) {L : ℝ} (hl : 0 ≤ L) :
    (r : ℕ) → Process (tree d r)
  | 0 => pinned
  | r + 1 => (plantedTree d hl r).extend d hl

/-- Iterating Definition 4.1 from the pinned boundary gives exactly the law of
the conditional root probability. -/
theorem distributional_iteration (d : ℕ) {L : ℝ} (hl : 0 ≤ L) (r : ℕ) :
    (plantedTree d hl r).rootLaw =
      (fun μ ↦ planted μ d hl)^[r] initial := by
  induction r with
  | zero => exact initial_eq
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact (plantedTree d hl r).step d hl

/-- Every positive-probability observation has at least one compatible solution,
and the conditional probability is the uniform solution count ratio. -/
theorem boundary_count (d : ℕ) {L : ℝ} (hl : 0 ≤ L) (r : ℕ)
    (t : (tree d r).Sample) (ht : 0 < atom (plantedTree d hl r).law t) :
    let T := tree d r
    let P := plantedTree d hl r
    Nonempty (T.Config t) ∧
    (∑ x : T.Config t, if T.bit t x then P.full ⟨t, x⟩ else 0) / atom P.law t =
      (∑ x : T.Config t, if T.bit t x then (1 : ℝ) else 0) / T.total t := by
  have hh := (plantedTree d hl r).has_solution ht
  exact ⟨hh, ((plantedTree d hl r).conditional t ht).symm.trans
    ((tree d r).posterior_exact t hh)⟩

end

end

end Papers.arxiv_2611_05981.PlantedRec
