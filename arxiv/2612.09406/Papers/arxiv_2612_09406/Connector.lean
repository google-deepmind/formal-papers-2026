module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2612_09406.Basic

/-!
# Joining two vertex sets by a shortest route

The observation of Section 3 of `arXiv:2612.09406v1` (attributed there to Cheng and Keevash,
Claim 10 of their Lemma 7): a shortest route from `S₁` to `S₂` inside `Z` has its interior in
`Z \ (S₁ ∪ S₂)`, so a path ending at its departure vertex inside `S₁` and a path starting at its
arrival vertex inside `S₂` can be joined to it. The paper uses this to join the openings of two
disjoint cycles (Section 3), to exclude a route from `F` to `J` avoiding `U` (Section 5), and to
precede a vertex of `A` by a path in `T` (Section 5).
-/

public section

namespace Papers.arxiv_2612_09406

open Finset

variable {V : Type*} [DecidableEq V] {G : Digraph V}

private theorem exists_append_cons_of_mem {V : Type*} {x : V} {l : List V}
    (hx : x ∈ l) : ∃ p s, l = p ++ x :: s := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
      by_cases hz : z = x
      · exact ⟨[], l, by simp [hz]⟩
      · have hzx : x ≠ z := fun h => hz h.symm
        rcases ih ((List.mem_cons.mp hx).resolve_left hzx) with ⟨p, s, hs⟩
        exact ⟨z :: p, s, by simp [hs, List.cons_append]⟩

private theorem exists_nodup_chain
    {V : Type*} {r : V → V → Prop} {l : List V} (hl : l ≠ [])
    (hc : l.IsChain r) :
    ∃ q, q ≠ [] ∧ q.IsChain r ∧ q.Nodup ∧ q.head? = l.head? ∧
      q.getLast? = l.getLast? := by
  induction l using List.twoStepInduction with
  | nil =>
      exact (hl rfl).elim
  | singleton x =>
      refine ⟨[x], by simp, .singleton _, by simp, rfl, rfl⟩
  | cons_cons x y xs ih ih' =>
      obtain ⟨q, hq, hqc, hqn, hqh, hql⟩ :=
        ih' y (by simp) (by simpa using hc.tail)
      by_cases hmem : x ∈ q
      · obtain ⟨p, s, hqs⟩ := exists_append_cons_of_mem hmem
        have hq's : x :: s <:+ q := by
          refine ⟨p, ?_⟩
          simp [hqs]
        refine ⟨x :: s, by simp, hqc.suffix hq's, hq's.nodup hqn, by simp, ?_⟩
        rw [hqs, List.getLast?_append_cons] at hql
        exact hql
      · have hxy : ∀ z ∈ q.head?, r x z := by
          intro z hz
          rw [hqh] at hz
          exact hc.rel_head? hz
        refine ⟨x :: q, by simp, hqc.cons hxy, ?_, by simp, ?_⟩
        · exact List.Nodup.cons hmem hqn
        · rw [show x :: q = [x] ++ q by rfl,
            List.getLast?_append_of_ne_nil _ hq]
          simpa [List.getLast?_append_cons] using hql

private theorem first_mem_split {V : Type*} {p : V → Prop} {l : List V}
    (hex : ∃ x ∈ l, p x) :
    ∃ pre a suf, l = pre ++ a :: suf ∧ p a ∧ ∀ z ∈ pre, ¬p z := by
  induction l with
  | nil => simp at hex
  | cons x l ih =>
      by_cases hpx : p x
      · exact ⟨[], x, l, by simp, hpx, by simp⟩
      · obtain ⟨z, hz, hpz⟩ := hex
        have hex' : ∃ z ∈ l, p z := by
          refine ⟨z, ?_, hpz⟩
          exact (List.mem_cons.mp hz).resolve_left (fun h => hpx (h ▸ hpz))
        obtain ⟨pre, a, suf, hsplit, hpa, hpre⟩ := ih hex'
        refine ⟨x :: pre, a, suf, ?_, hpa, ?_⟩
        · simp [hsplit, List.cons_append]
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hpx
          · exact hpre z hz

private theorem last_mem_split {V : Type*} {p : V → Prop} {l : List V}
    (hex : ∃ x ∈ l, p x) :
    ∃ pre a suf, l = pre ++ a :: suf ∧ p a ∧ ∀ z ∈ suf, ¬p z := by
  induction l with
  | nil => simp at hex
  | cons x l ih =>
      by_cases hex' : ∃ z ∈ l, p z
      · obtain ⟨pre, a, suf, hsplit, hpa, hsuf⟩ := ih hex'
        refine ⟨x :: pre, a, suf, ?_, hpa, hsuf⟩
        simp [hsplit, List.cons_append]
      · have hpx : p x := by
          rcases hex with ⟨z, hz, hpz⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hpz
          · exact (hex' ⟨z, hz, hpz⟩).elim
        refine ⟨[], x, l, by simp, hpx, ?_⟩
        intro z hz hpz
        exact hex' ⟨z, hz, hpz⟩

/-- Joining a path inside `S₁` to a path inside `S₂` along a shortest route inside `Z`. -/
theorem exists_connector {Z S₁ S₂ : Finset V} (hS₁ : S₁ ⊆ Z) (hS₂ : S₂ ⊆ Z)
    (hS : Disjoint S₁ S₂) {L₁ L₂ : ℕ}
    (h₁ : ∀ x ∈ S₁, ∃ P : List V, G.IsDirectedPath P ∧ P.getLast? = some x ∧
      (∀ y ∈ P, y ∈ S₁) ∧ L₁ ≤ P.length)
    (h₂ : ∀ x ∈ S₂, ∃ P : List V, G.IsDirectedPath P ∧ P.head? = some x ∧
      (∀ y ∈ P, y ∈ S₂) ∧ L₂ ≤ P.length)
    {x₀ y₀ : V} (hx₀ : x₀ ∈ S₁) (hy₀ : y₀ ∈ S₂)
    (hw : Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∈ Z) x₀ y₀) :
    ∃ P₁ M P₂ : List V, G.IsDirectedPath (P₁ ++ M ++ P₂) ∧ (∀ y ∈ P₁, y ∈ S₁) ∧
      (∀ y ∈ M, y ∈ Z \ (S₁ ∪ S₂)) ∧ (∀ y ∈ P₂, y ∈ S₂) ∧ L₁ ≤ P₁.length ∧
      L₂ ≤ P₂.length := by
  classical
  let R : V → V → Prop := fun u v => G.Adj u v ∧ v ∈ Z
  obtain ⟨tail, hchain, hlast⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen (r := R) hw
  let L : List V := x₀ :: tail
  have hLchain : L.IsChain R := by simpa [L] using hchain
  have hLne : L ≠ [] := by simp [L]
  obtain ⟨q, hqne, hqchain, hqnodup, hqhead, hqlast⟩ :=
    exists_nodup_chain hLne hLchain
  have hqhead' : q.head? = some x₀ := by
    simpa [L] using hqhead
  have hLlast' : L.getLast? = some y₀ := by
    rw [List.getLast?_eq_getLast_of_ne_nil hLne]
    exact congrArg some hlast
  have hqlast' : q.getLast? = some y₀ := hqlast.trans hLlast'
  cases q with
  | nil => exact (hqne rfl).elim
  | cons qh qt =>
      have hqh0 : qh = x₀ := by simpa using hqhead'
      subst qh
      let q : List V := x₀ :: qt
      have hqne' : q ≠ [] := by simp [q]
      have hqchain' : q.IsChain R := by simpa [q] using hqchain
      have hqnodup' : q.Nodup := by simpa [q] using hqnodup
      have hqlast'' : q.getLast? = some y₀ := by simpa [q] using hqlast'
      have hqZ : ∀ z ∈ q, z ∈ Z := by
        have hy₀Z : y₀ ∈ Z := hS₂ hy₀
        have htailZ : ∀ z ∈ qt, z ∈ Z := by
          exact List.IsChain.cons_induction (p := fun z => z ∈ Z) qt hqchain'
            (fun {_ _} h _ => h.2) (hS₁ hx₀)
        intro z hz
        by_cases hzy : z = y₀
        · exact hzy ▸ hy₀Z
        rcases List.mem_cons.mp (by simpa [q] using hz) with rfl | hz
        · exact hS₁ hx₀
        · exact htailZ z hz
      have hlastval : q.getLast hqne' = y₀ := by
        apply Option.some.inj
        rw [← hqlast'', List.getLast?_eq_getLast_of_ne_nil hqne']
      have hyq : y₀ ∈ q := hlastval ▸ List.getLast_mem hqne'
      obtain ⟨pre, b, tail₂, hsplit₂, hb₂, hpre₂⟩ :=
        first_mem_split (p := fun z => z ∈ S₂) ⟨y₀, hyq, hy₀⟩
      have hb₁ : b ∉ S₁ := by
        intro hb
        exact Finset.disjoint_left.mp hS hb hb₂
      have hxpre : x₀ ∈ pre := by
        cases pre with
        | nil =>
            have hxb : x₀ = b := by
              have hh := congrArg List.head? hsplit₂
              simpa [q] using hh
            exact (hb₁ (hxb ▸ hx₀)).elim
        | cons z pre =>
            have hxz : x₀ = z := by
              have hh := congrArg List.head? hsplit₂
              simpa [q] using hh
            exact List.mem_cons.mpr (Or.inl hxz)
      obtain ⟨pre₁, a, mid, hsplit₁, ha₁, hmid₁⟩ :=
        last_mem_split (p := fun z => z ∈ S₁) ⟨x₀, hxpre, hx₀⟩
      have hsplit : q = pre₁ ++ a :: mid ++ b :: tail₂ := by
        rw [hsplit₂, hsplit₁]
      have hmid_infix : mid <:+: q := by
        refine ⟨pre₁ ++ [a], b :: tail₂, ?_⟩
        rw [hsplit]
        simp [List.cons_append]
      have haMid_infix : a :: mid <:+: q := by
        refine ⟨pre₁, b :: tail₂, ?_⟩
        rw [hsplit]
      have hMidb_infix : mid ++ [b] <:+: q := by
        refine ⟨pre₁ ++ [a], tail₂, ?_⟩
        rw [hsplit]
        simp [List.cons_append]
      obtain ⟨P₁, hP₁, hP₁last, hP₁S, hP₁len⟩ := h₁ a ha₁
      obtain ⟨P₂, hP₂, hP₂head, hP₂S, hP₂len⟩ := h₂ b hb₂
      have hP₁end : P₁.getLast hP₁.1 = a := by
        apply Option.some.inj
        rw [← hP₁last, List.getLast?_eq_getLast_of_ne_nil hP₁.1]
      have hP₂start : P₂.head hP₂.1 = b :=
        (List.head_eq_iff_head?_eq_some hP₂.1).2 hP₂head
      have hmidR : mid.IsChain R := hqchain'.infix hmid_infix
      have hmidAdj : mid.IsChain G.Adj := hmidR.imp (fun _ _ h => h.1)
      have hmidNodup : mid.Nodup := hmid_infix.nodup hqnodup'
      have hmidZ : ∀ z ∈ mid, z ∈ Z := by
        intro z hz
        apply hqZ z
        rw [hsplit]
        simp only [List.mem_append, List.mem_cons]
        aesop
      have hmidS₁ : ∀ z ∈ mid, z ∉ S₁ := hmid₁
      have hmidS₂ : ∀ z ∈ mid, z ∉ S₂ := by
        intro z hz
        apply hpre₂ z
        rw [hsplit₁]
        simp only [List.mem_append, List.mem_cons]
        exact Or.inr (Or.inr hz)
      have hmidRegion : ∀ z ∈ mid, z ∈ Z \ (S₁ ∪ S₂) := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨hmidZ z hz, ?_⟩
        intro hz'
        rcases Finset.mem_union.mp hz' with hz' | hz'
        · exact hmidS₁ z hz hz'
        · exact hmidS₂ z hz hz'
      by_cases hmempty : mid = []
      · subst mid
        have habR : R a b := by
          have habInfix : [a, b] <:+: q := by
            refine ⟨pre₁, tail₂, ?_⟩
            rw [hsplit]
            simp [List.cons_append]
          exact (hqchain'.infix habInfix).rel
        have hab : G.Adj a b := habR.1
        have hdis : P₁.Disjoint P₂ := by
          intro z hz₁ hz₂
          exact Finset.disjoint_left.mp hS (hP₁S z hz₁) (hP₂S z hz₂)
        have hpath : G.IsDirectedPath (P₁ ++ P₂) := by
          refine (isDirectedPath_append hP₁.1 hP₂.1).2
            ⟨hP₁, hP₂, hdis, ?_⟩
          rw [hP₁end, hP₂start]
          exact hab
        refine ⟨P₁, [], P₂, ?_, hP₁S, by simp, hP₂S, hP₁len, hP₂len⟩
        simpa using hpath
      · have hamR : R a (mid.head hmempty) := by
          have hAM : (a :: mid).IsChain R := hqchain'.infix haMid_infix
          exact hAM.rel_head? (by simp [List.head?_eq_some_head hmempty])
        have hmbR : R (mid.getLast hmempty) b := by
          have hMB : (mid ++ [b]).IsChain R := hqchain'.infix hMidb_infix
          exact hMB.rel_getLast_head_of_append hmempty (by simp)
        have hmidPath : G.IsDirectedPath mid :=
          ⟨hmempty, hmidNodup, hmidAdj⟩
        have hP₁midDisj : P₁.Disjoint mid := by
          intro z hz₁ hzm
          exact (Finset.mem_sdiff.mp (hmidRegion z hzm)).2
            (Finset.mem_union.mpr (Or.inl (hP₁S z hz₁)))
        have hmidP₂Disj : mid.Disjoint P₂ := by
          intro z hzm hz₂
          exact (Finset.mem_sdiff.mp (hmidRegion z hzm)).2
            (Finset.mem_union.mpr (Or.inr (hP₂S z hz₂)))
        have hP₁mid : G.IsDirectedPath (P₁ ++ mid) := by
          refine (isDirectedPath_append hP₁.1 hmidPath.1).2
            ⟨hP₁, hmidPath, hP₁midDisj, ?_⟩
          rw [hP₁end]
          exact hamR.1
        have hallDisj : (P₁ ++ mid).Disjoint P₂ := by
          intro z hz hzp
          rcases List.mem_append.mp hz with hz₁ | hzm
          · exact Finset.disjoint_left.mp hS (hP₁S z hz₁) (hP₂S z hzp)
          · exact hmidP₂Disj hzm hzp
        refine ⟨P₁, mid, P₂, ?_, hP₁S, hmidRegion, hP₂S, hP₁len, hP₂len⟩
        refine (isDirectedPath_append hP₁mid.1 hP₂.1).2
          ⟨hP₁mid, hP₂, hallDisj, ?_⟩
        rw [List.getLast_append_of_right_ne_nil P₁ mid hmempty, hP₂start]
        exact hmbR.1

end Papers.arxiv_2612_09406
