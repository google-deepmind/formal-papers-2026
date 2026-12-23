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

public import Papers.arxiv_2611_05981.GraphMix
public import Papers.arxiv_2611_05981.GraphPerturb

/-!
# Rooted graph expectations as averages over the restored degree
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation Filter
open scoped Topology

/-- Formula on the sites numbered at index `i`. -/
abbrev Graph (d : ℕ) (i : Index) := Instance (size d i.1) (d + 1)

/-- Site in such a graph. -/
abbrev Vertex (d : ℕ) (i : Index) := Fin (size d i.1)

/-- A random collection of clause occurrences, kept as a multiset. -/
@[expose] def random (d : ℕ) (i : Index) (f : Graph d i → ℝ) :=
  E (formulaLaw (fits d i.1) i.2) (fun y ↦ f (bag y))

/-- Sample a formula and a uniform site, independently. -/
@[expose] def rooted (d : ℕ) (i : Index) (f : Graph d i → Vertex d i → ℝ) :=
  random d i fun F ↦ E (uniformIdx (positive d i.1)) (f F)

/-- The row experiment, with a cavity formula and independently ordered incident clauses. -/
@[expose] def sample (d : ℕ) (i : Index) (N : ℕ)
    (f : Vertex d (more 1 i) → FormulaDraw (size d i.1) (d + 1) (i.2 - N) →
      (Fin N → Ordered (size d i.1) d) → ℝ) :=
  E (uniformIdx (positive d (more 1 i).1)) fun v ↦
    E (formulaLaw (fits d i.1) (i.2 - N)) fun y ↦
      E (iid (ordered (Nat.le_of_succ_le (fits d i.1))) N) (f v y)

/-- Rooted observable conditional on the number of incident clauses. -/
@[expose] def slice (d : ℕ) (i : Index) (N : ℕ)
    (f : Graph d (more 1 i) → Vertex d (more 1 i) → ℝ) :=
  sample d i N fun v y x ↦ f (restore v y (Prod.snd ∘ x)) v

theorem rooted_eq (d : ℕ) (i : Index) (f : Graph d (more 1 i) → Vertex d (more 1 i) → ℝ) :
    rooted d (more 1 i) f = combine d i fun j ↦ slice d i j f := by
  rw [rooted, random, E_comm]
  let h := fits d i.1
  have he (v : Vertex d (more 1 i)) :
      E (formulaLaw (fits d (more 1 i).1) (more 1 i).2) (fun y ↦ f (bag y) v) =
        ∑ j ∈ range (i.2 + 1), degree d i j *
          E (formulaLaw h (i.2 - j)) (fun y ↦
            E (iid (ordered (Nat.le_of_succ_le h)) j)
              (fun x ↦ f (restore v y (Prod.snd ∘ x)) v)) := by
    have hx := split_formula (n := size d i.1) v h i.2 (fun G ↦ f G v)
    refine hx.trans (sum_congr rfl fun j _ ↦ ?_)
    exact congrArg (degree d i j * ·) (E_congr fun y _ ↦
      E_ordered _ (fun x ↦ f (restore v y x) v))
  simp only [he, E_sum, E_mul, combine, slice, sample]

variable {d : ℕ} {i : Index} {N : ℕ} {α c b : ℝ}

theorem slice_bound (f : Graph d (more 1 i) → Vertex d (more 1 i) → ℝ)
    (hf : ∀ F v, |f F v| ≤ b) : |slice d i N f| ≤ b := by
  unfold slice sample
  apply le_trans (abs_E _ _)
  refine E_le fun _ _ ↦ ?_
  apply le_trans (abs_E _ _)
  refine E_le fun _ _ ↦ ?_
  exact le_trans (abs_E _ _) (E_le fun _ _ ↦ hf _ _)

theorem rooted_limit {f : ∀ i, Graph d i → Vertex d i → ℝ} {g : ℕ → ℝ}
    (hf : ∀ i F v, |f i F v| ≤ b)
    (hg : ∀ j, Tendsto (fun i ↦ slice d i j (f (more 1 i))) (density α) (𝓝 (g j)))
    (hc : Tendsto (fun K ↦ ∑ j ∈ range K, pois ((d + 1) * α) j * g j) atTop (𝓝 c)) :
    Tendsto (fun i ↦ rooted d i (f i)) (density α) (𝓝 c) := by
  have he := combine_limit d (f := fun i j ↦ slice d i j (f (more 1 i)))
    (fun i _ ↦ slice_bound _ (hf (more 1 i))) hg hc
  rw [← map_more α 1, tendsto_map'_iff]
  simp only [Function.comp_def, rooted_eq]
  exact he

end

end

end Papers.arxiv_2611_05981.GraphLaw
