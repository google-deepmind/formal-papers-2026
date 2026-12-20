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

public import Papers.arxiv_2611_05981.LocalSampling

/-!
# Root deletion in the averaged graph experiment at fixed degree
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

open Filter Augmentation
open scoped Topology

variable {n d r b l N : ℕ} {C δ α : ℝ}

/-- Graph average with random sites and exterior observations. -/
@[expose] def graph (d r b : ℕ) (f : Test l) (i : Index) :=
  random d i fun F ↦ E (sites (positive d i.1) l) fun I ↦ view F r b I f

/-- Hold the first of the maximal radius sites fixed and sample the remaining sites. -/
@[expose] def first (hn : 0 < n) (r b : ℕ) (f : Test (l + 1))
    (F : Instance n (d + 1)) (v : Fin n) :=
  E (sites hn l) fun I ↦ view F r (b + 1) (Fin.cons v I) f

/-- Graph experiment given the number of occurrences incident to the first site. -/
@[expose] def fixed (d r b : ℕ) (f : Test (l + 1)) (N : ℕ) (i : Index) :=
  slice d i N (first (positive d (more 1 i).1) r b f)

theorem graph_first (d r b : ℕ) (f : Test (l + 1)) (i : Index) :
    graph d r (b + 1) f i = rooted d i (first (positive d i.1) r b f) := by
  unfold graph rooted random
  refine E_congr fun y _ ↦ ?_
  simp only [sites]
  rw [E_iid_cons, E_pair]
  rfl

theorem graph_eq (d r b : ℕ) (f : Test (l + 1)) (i : Index) :
    graph d r (b + 1) f (more 1 i) = combine d i (fun j ↦ fixed d r b f j i) := by
  rw [graph_first, rooted_eq]
  rfl

theorem fixed_abs (d r b : ℕ) {f : Test (l + 1)} (hf : Controls C f) (N : ℕ) (i : Index) :
    |fixed d r b f N i| ≤ C :=
  slice_bound _ fun _ _ ↦ (abs_E _ _).trans (E_le fun _ _ ↦ view_abs _ _ _ _ hf)

theorem fixed_compare (d r : ℕ) (hb : b ≤ l) {f : Test (l + 1)} (hf : Controls C f)
    (N : ℕ) (i : Index) :
    |fixed d r b f N i - E (iid (literals d) N)
      (fun s ↦ graph d r b (pull l s f) (fewer 0 N i))| ≤ sampleError (size d i.1) d N l C := by
  let μ := formulaLaw (fits d i.1) (i.2 - N)
  let ν := uniformIdx (positive d (more 1 i).1)
  let g := fun s (y : FormulaDraw (size d i.1) (d + 1) (i.2 - N)) ↦
    E (sites (positive d i.1) (l + N * d)) fun J ↦ view (bag y) r b J (pull l s f)
  change |E ν _ - E (iid (literals d) N) (fun s ↦ E μ (g s))| ≤ _
  rw [E_comm (iid (literals d) N), ← E_const ν (E μ _), ← E_sub]
  refine (abs_E _ _).trans (E_le fun v _ ↦ ?_)
  rw [← E_sub]
  exact (abs_E _ _).trans (E_le fun y _ ↦ replace_error (positive d i.1)
    (Nat.le_of_succ_le (fits d i.1)) v y r b hb N hf)

theorem graph_pull_error (d r b : ℕ) (s : Fin N → Signs d) {f : Test (l + 1)}
    (hf : Controls C f) (hδ : 0 < δ) (i : Index) :
    |graph d r b (pull l s f) i - graph d r b (cut δ l s f) i| ≤
      C * graph d r b (loss δ l s) i := by
  unfold graph random
  rw [← E_sub, ← E_mul]
  refine (abs_E _ _).trans (E_mono fun y _ ↦ ?_)
  rw [← E_sub, ← E_mul]
  refine (abs_E _ _).trans (E_mono fun J _ ↦ ?_)
  refine trial_error _ J _ hδ s f ?_
  obtain ⟨⟨z, I⟩, he⟩ := (Fin.appendEquiv l (N * d)).surjective J
  change Fin.append z I = J at he
  subst J
  exact view_pull_abs _ _ _ _ _ _ hf

end

end

end Papers.arxiv_2611_05981.LocalLaw
