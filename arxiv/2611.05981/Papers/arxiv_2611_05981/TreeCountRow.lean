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

public import Papers.arxiv_2611_05981.TreeCountJump

/-!
# Matching ordered tree clauses to a formula row
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {A : Type} {S : Finset (Shape d)} {w₀ : Cloud (ClauseSample S A)}

/-- The sample enumerates exactly the child clauses of v, with the
stated truth pattern and a prescribed relation on its child positions. -/
@[expose] def RowMatch (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (r : ℕ)
    (v : Fin n) (x : Assignment n) (rel : Fin n → A → Prop) (w₀ : Cloud (ClauseSample S A)) :=
  ∃ e : Fin w₀.1 ≃ ↥(branches F I o r v), ∀ i, ∃ l : Labels (F (e i)) v d,
    shape (F (e i)) x v l = (w₀.2 i).2.val ∧
    ∀ a, rel (l a) ((w₀.2 i).1 a)

theorem aggregate_eq {K : Finset (Fin m)} (e : Fin w₀.1 ≃ ↥K)
    (g : Fin m → Message) (f : ClauseSample S A → Message)
    (hg : ∀ i, g (e i) = f (w₀.2 i)) (k : ℕ) :
    aggregate k K g = combine (radius k) f w₀ := by
  have hs : ∑ j ∈ K, data (g j) = shift (data ∘ f) w₀ := by
    rw [K.sum_subtype (p := fun j ↦ j ∈ K) (fun _ ↦ Iff.rfl), shift]
    exact (Fintype.sum_equiv e _ _ fun i ↦ congrArg data (hg i).symm).symm
  have hh : (∀ j ∈ K, g j ≠ none) ↔ ∀ i, f (w₀.2 i) ≠ none := by
    constructor
    · intro h i
      exact (hg i) ▸ h _ (e i).property
    · intro h j hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      have he := hg i
      rw [hi] at he
      exact fun hn ↦ h i (he.symm.trans hn)
  simp only [aggregate, combine, hs, hh]

theorem RowMatch.vertex {rel : Fin n → A → Prop} (h : RowMatch F I o r v x rel w₀)
    (ha : ForestAt F I o H) (ht : r + 1 + t = H)
    (hv : v ∈ layer F I o r) (hx : Satisfies F I x) (hR : Inside F I o H R) (hp : v ∉ R)
    (msg : A → Message)
    (he : ∀ u ∈ layer F I o (r + 1),
      below F I o t (r + 1) u ⊆ below F I o (t + 1) r v → ∀ z, rel u z →
      Records F I x (below F I o t (r + 1) u) R u (msg z)) (k : ℕ) :
    Records F I x (below F I o (t + 1) r v)
      (run x (vertexRules F I o k (t + 1) r v) R) v
      (combine (radius k) (contribution S msg) w₀) := by
  obtain ⟨e, hh⟩ := h
  let g (j) := if hj : j ∈ branches F I o r v then
    contribution S msg (w₀.2 (e.symm ⟨j, hj⟩)) else none
  have hg (i) : g (e i) = contribution S msg (w₀.2 i) := by
    simp [g, (e i).property]
  rw [← aggregate_eq e g _ hg, vertex_eq, run_append]
  refine record_aggregate ha ht hv hx (hR.more (subset_run _ _ _))
    (mt (tests_root hv).mp hp) ?_ k
  intro j hj
  obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
  have hi' : (e i).val = j := congrArg Subtype.val hi
  rw [← hi', hg, contribution]
  obtain ⟨l, hs, hl⟩ := hh i
  rw [← hs]
  have hc : ChildRecords F I o t r v x R (e i) l (msg ∘ (w₀.2 i).1) :=
    fun a ↦ he _ (child_layer hv (e i).property (l a).property)
      (child_inside (e i).property (l a).property) _ (hl a)
  exact hc.effectAt ha ht.le hv hx (e i).property

theorem RowMatch.through_step {rel : Fin n → A → Prop} (h : RowMatch F I o r v x rel w₀)
    (ha : ForestAt F I o H) (ht : r + 1 + t = H)
    (hv : v ∈ layer F I o r) (hx : Satisfies F I x) (hR : Inside F I o H R) (hp : v ∉ R)
    (msg : A → Message)
    (he : ∀ u ∈ layer F I o (r + 1),
      below F I o t (r + 1) u ⊆ below F I o (t + 1) r v → ∀ z, rel u z →
      Records F I x (below F I o t (r + 1) u) (run x (through F I o k t (r + 1)) R) u
        (msg z)) :
    Records F I x (below F I o (t + 1) r v)
      (run x (through F I o k (t + 1) r) R) v
      (combine (radius k) (contribution S msg) w₀) := by
  rw [Reveal.through_step, run_append]
  have hp' : v ∉ run x (through F I o k t (r + 1)) R :=
    mt (through_outside (Nat.lt_succ_self r) (layer_near hv)).mp hp
  have hr := h.vertex ha ht hv hx (hR.more (subset_run _ _ _)) hp' msg he k
  exact hr.pins (level_at_vertex ha (by omega) hv).symm (self_below _ _ _ _ _ _)

end

end

end Papers.arxiv_2611_05981.Reveal
