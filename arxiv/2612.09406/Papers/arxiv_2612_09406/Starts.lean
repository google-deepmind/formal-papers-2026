module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.Connector
public import Papers.arxiv_2612_09406.Endpoints
public import Papers.arxiv_2612_09406.Setting

/-!
# Two sets of starting vertices (Section 5)

Section 5 of `arXiv:2612.09406v1`: there is no route from `F` to `J` avoiding `U`; the set `T`
reachable from `F` in `G - W` and the sets `A = N(T) ∩ W ⊆ U`, `Y = N(h) ∩ U`; Claim 5.1
(`cl:common`); the size bounds `eq:sizes` (using the minimality of `d` inside `T`); and the bound
`d - b` on the outneighbors in `U` of each `v ∈ S = σ⁻¹(Y)`.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma append_arc_path {P Q : List V} {x y : V} (hP : G.IsDirectedPath P)
    (hQ : G.IsDirectedPath Q) (hdisj : P.Disjoint Q)
    (hP_last : P.getLast? = some x) (hQ_head : Q.head? = some y)
    (hxy : G.Adj x y) : G.IsDirectedPath (P ++ Q) := by
  classical
  apply (isDirectedPath_append hP.ne_nil hQ.ne_nil).2
  refine ⟨hP, hQ, hdisj, ?_⟩
  have hP_last' : P.getLast hP.ne_nil = x := by
    simpa [List.getLast?_eq_some_getLast hP.ne_nil] using hP_last
  have hQ_head' : Q.head hQ.ne_nil = y := by
    simpa [List.head?_eq_some_head hQ.ne_nil] using hQ_head
  simpa [hP_last', hQ_head'] using hxy

private lemma perm_eq_self_of_not_mem_support {τ : Perm V} {x : V}
    (hx : x ∉ τ.support) : τ x = x := by
  by_contra hne
  exact hx (Equiv.Perm.mem_support.mpr hne)

omit [Fintype V] [DecidableEq V] in
private lemma list_eq_singleton_of_nodup {a : V} {L : List V} (hL : L.Nodup)
    (hsub : ∀ x ∈ L, x = a) (hne : L ≠ []) : L = [a] := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    have hx : x = a := hsub x (by simp)
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy : y = a := hsub y (by simp)
      subst y
      exact ((List.nodup_cons.mp hL).1 (by simp)).elim

omit [DecidableRel G.Adj] in
private lemma exists_cycle_path_to {a : ℕ} {F : Finset V}
    (hcycF : ∃ τ : Perm V, IsArcPerm G τ ∧ τ.support = F ∧
      ∀ x ∈ F, #(τ.cycleOf x).support = a) {x : V} (hx : x ∈ F) :
    ∃ Q : List V, G.IsDirectedPath Q ∧ Q.getLast? = some x ∧
      (∀ y ∈ Q, y ∈ F) ∧ a ≤ Q.length := by
  obtain ⟨τ, hτ, hτF, hlen⟩ := hcycF
  have hxS : x ∈ τ.support := by simpa [hτF] using hx
  have hxmove : τ x ≠ x := Equiv.Perm.mem_support.mp hxS
  have htxmove : τ (τ x) ≠ τ x := by
    intro h
    exact hxmove (τ.injective h)
  let s : Sys V := Sys.ofCycle τ (τ x)
  have hs : s.Valid G := by
    simpa [s] using (Sys.ofCycle_valid (G := G) hτ htxmove)
  have hlast : s.path.getLast? = some x := by
    simpa [s] using
      (Sys.ofCycle_getLast (τ := τ) (y := τ x) htxmove)
  have hsub : ∀ y ∈ s.path, y ∈ F := by
    intro y hy
    have hy' : y ∈ s.path.toFinset := by simpa using hy
    have hyc : y ∈ (τ.cycleOf (τ x)).support := by
      rw [← Sys.ofCycle_path_toFinset (τ := τ) (y := τ x)]
      exact hy'
    have hys : y ∈ τ.support :=
      Equiv.Perm.support_cycleOf_le τ (τ x) hyc
    simpa [hτF] using hys
  have hlength : s.path.length = a := by
    rw [show s.path = (Sys.ofCycle τ (τ x)).path by rfl]
    rw [Sys.ofCycle_length]
    simpa using hlen x hx
  exact ⟨s.path, hs.isPath, hlast, hsub, hlength.ge⟩

omit [Fintype V] [DecidableRel G.Adj] in
private lemma connector_to_singleton {a : ℕ} {F Z : Finset V} {α x₀ : V}
    (hFZ : F ⊆ Z) (hαZ : ({α} : Finset V) ⊆ Z)
    (hdisj : Disjoint F ({α} : Finset V))
    (h₁ : ∀ x ∈ F, ∃ Q : List V, G.IsDirectedPath Q ∧
      Q.getLast? = some x ∧ (∀ y ∈ Q, y ∈ F) ∧ a ≤ Q.length)
    (hx₀ : x₀ ∈ F)
    (hreach : Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∈ Z) x₀ α) :
    ∃ R : List V, G.IsDirectedPath R ∧ R.getLast? = some α ∧
      a + 1 ≤ R.length ∧
      (∀ y ∈ R, y ∈ F ∨ y ∈ Z \ (F ∪ {α}) ∨ y = α) := by
  have h₂ : ∀ x ∈ ({α} : Finset V), ∃ Q : List V, G.IsDirectedPath Q ∧
      Q.head? = some x ∧ (∀ y ∈ Q, y ∈ ({α} : Finset V)) ∧ 1 ≤ Q.length := by
    intro z hz
    have hz' : z = α := by simpa using hz
    subst z
    exact ⟨[α], Digraph.isDirectedPath_singleton G α, by simp, by simp, by simp⟩
  obtain ⟨Q₁, M, Q₂, hpath, hQ₁, hM, hQ₂, hlen₁, hlen₂⟩ :=
    exists_connector (L₁ := a) (L₂ := 1) hFZ hαZ hdisj h₁ h₂ hx₀
      (by simp) hreach
  have hQ₂ne : Q₂ ≠ [] := by
    intro hnil
    simp [hnil] at hlen₂
  have hQ₂nd : Q₂.Nodup := by
    exact List.Nodup.sublist (by simp) hpath.nodup
  have hQ₂eq : Q₂ = [α] := by
    apply list_eq_singleton_of_nodup hQ₂nd
    · intro y hy
      have : y ∈ ({α} : Finset V) := hQ₂ y (by simp [hy])
      simpa using this
    · exact hQ₂ne
  refine ⟨Q₁ ++ M ++ Q₂, hpath, ?_, ?_, ?_⟩
  · simp [hQ₂eq]
  · simp [hQ₂eq]
    omega
  · intro y hy
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · rcases hy with hy | hy
      · exact Or.inl (hQ₁ y hy)
      · exact Or.inr (Or.inl (hM y hy))
    · have hy' : y ∈ ([α] : List V) := by simpa [← hQ₂eq] using hy
      exact Or.inr (Or.inr (by simpa using hy'))

omit [Fintype V] [DecidableRel G.Adj] in
private lemma connector_to_cycle {a f : ℕ} {F Z C : Finset V} {x₀ y₀ : V}
    (hFZ : F ⊆ Z) (hCZ : C ⊆ Z) (hdisj : Disjoint F C)
    (h₁ : ∀ x ∈ F, ∃ Q : List V, G.IsDirectedPath Q ∧
      Q.getLast? = some x ∧ (∀ y ∈ Q, y ∈ F) ∧ a ≤ Q.length)
    (h₂ : ∀ x ∈ C, ∃ Q : List V, G.IsDirectedPath Q ∧
      Q.head? = some x ∧ (∀ y ∈ Q, y ∈ C) ∧ f ≤ Q.length)
    (hx₀ : x₀ ∈ F) (hy₀ : y₀ ∈ C)
    (hreach : Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∈ Z) x₀ y₀) :
    ∃ R : List V, G.IsDirectedPath R ∧ a + f ≤ R.length ∧
      (∀ y ∈ R, y ∈ F ∨ y ∈ Z \ (F ∪ C) ∨ y ∈ C) := by
  obtain ⟨Q₁, M, Q₂, hpath, hQ₁, hM, hQ₂, hlen₁, hlen₂⟩ :=
    exists_connector (L₁ := a) (L₂ := f) hFZ hCZ hdisj h₁ h₂ hx₀ hy₀ hreach
  refine ⟨Q₁ ++ M ++ Q₂, hpath, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro y hy
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · rcases hy with hy | hy
      · exact Or.inl (hQ₁ y hy)
      · exact Or.inr (Or.inl (hM y hy))
    · exact Or.inr (Or.inr (hQ₂ y hy))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma isChain_avoid {L : List V} {U : Finset V}
    (hL : List.IsChain G.Adj L) (havoid : ∀ x ∈ L, x ∉ U) :
    List.IsChain (fun u v => G.Adj u v ∧ v ∉ U) L := by
  classical
  induction L with
  | nil => simp
  | cons x L ih =>
    cases L with
    | nil => simp
    | cons y L =>
        have hsplit : G.Adj x y ∧ List.IsChain G.Adj (y :: L) := by
          simpa [List.isChain_cons_cons] using hL
        refine List.IsChain.cons_cons ?_ ?_
        · exact ⟨hsplit.1, havoid y (by simp)⟩
        · apply ih hsplit.2
          intro z hz
          exact havoid z (by simp [hz])

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma path_reach_last_avoiding {P : List V} {U : Finset V} {y w : V}
    (hP : G.IsDirectedPath P) (hw : P.getLast? = some w) (hy : y ∈ P)
    (havoid : ∀ x ∈ P, x ∉ U) :
    Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∉ U) y w := by
  classical
  obtain ⟨L, R, hsplit⟩ := List.mem_iff_append.mp hy
  have hchain : List.IsChain G.Adj (y :: R) := by
    have hchainP : List.IsChain G.Adj (L ++ y :: R) := by
      rw [← hsplit]
      exact hP.isChain
    exact hchainP.right_of_append
  have hchain' : List.IsChain (fun u v => G.Adj u v ∧ v ∉ U) (y :: R) :=
    isChain_avoid hchain (by
      intro z hz
      exact havoid z (by rw [hsplit]; simp [hz]))
  have hlast : (y :: R).getLast? = some w := by
    have hlastP : (L ++ y :: R).getLast? = some w := by
      exact hsplit ▸ hw
    rw [List.getLast?_append_of_ne_nil L (by simp)] at hlastP
    exact hlastP
  have hne : (y :: R) ≠ [] := by simp
  have hlast' : (y :: R).getLast hne = w :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
  exact List.relationReflTransGen_of_exists_isChain_cons R hchain' hlast'

private lemma reflTransGen_mono {α : Type*} {r s : α → α → Prop} {x y : α}
    (h : ∀ u v, r u v → s u v) :
    Relation.ReflTransGen r x y → Relation.ReflTransGen s x y
  | .refl => .refl
  | .tail hxy huv => (reflTransGen_mono h hxy).tail (h _ _ huv)

/-- Section 5: the spare cycles of the chosen witness and the two sets of starts. -/
theorem exists_spares (hS : Setting G d) {a : ℕ} {F W : Finset V} (hT : Threshold G d a F W)
    {P : List V} {σ : Perm V} {h : V} {k b p : ℕ} (hP : Prefix G d a W P σ h k b p) :
    ∃ A Y, Spares G d a b σ.support A Y σ := by
  classical
  let U : Finset V := σ.support
  let f : ℕ := P.length - p
  have hPne : P ≠ [] := hP.valid.isPath.ne_nil
  have hPnodup : P.Nodup := hP.valid.isPath.nodup
  have hpk : k ≤ P.length := by
    rw [hP.len]
    omega
  have hpp : p < P.length := by
    have hp : p + 2 ≤ k := hP.p_add_two_le
    omega
  have hp_le : p ≤ P.length := by omega
  have hf_add : f + p = P.length := by
    dsimp [f]
    exact Nat.sub_add_cancel hp_le
  have hf_eq : f + p = k + b := by
    rw [hf_add, hP.len]
  have hfa : f ≤ a := by
    have hle : f + p ≤ a + p := by
      rw [hf_eq]
      exact hP.f_le
    omega
  have hbf : b + 2 ≤ f := by
    have hle : p + (b + 2) ≤ p + f := by
      calc
        p + (b + 2) = (p + 2) + b := by omega
        _ ≤ k + b := Nat.add_le_add_right hP.p_add_two_le b
        _ = f + p := by omega
        _ = p + f := Nat.add_comm _ _
    omega
  have hcardU : #U + a + b = 2 * d := by
    have hc := Sys.Valid.card_supp hP.valid
    rw [hP.supp] at hc
    have hc' : #W = P.length + #U := by
      simpa [U] using hc
    have hc'' : #W = k + b + #U := by
      simpa [hP.len] using hc'
    dsimp [U] at hc'' ⊢
    have hkeq := hP.k_eq
    rw [hc''] at hkeq
    omega
  have hPdisjU : Disjoint P.toFinset U := by
    rw [Finset.disjoint_left]
    intro x hxP hxU
    have hmove : σ x ≠ x := Equiv.Perm.mem_support.mp hxU
    exact hmove (hP.valid.fix x (List.mem_toFinset.mp hxP))
  have hPnotU : ∀ x ∈ P, x ∉ U := by
    intro x hx
    exact fun hxU => (Finset.disjoint_left.mp hPdisjU
      (List.mem_toFinset.mpr hx) hxU)
  let C : Finset V := (P.drop p).toFinset
  have hCsubP : C ⊆ P.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_of_mem_drop
      (List.mem_toFinset.mp hx))
  have hCsubW : C ⊆ W := by
    intro x hx
    rw [← hP.supp]
    exact Finset.mem_union_left _ (hCsubP hx)
  have hCnotU : ∀ x ∈ C, x ∉ U := by
    intro x hx
    exact hPnotU x (List.mem_of_mem_drop (List.mem_toFinset.mp hx))
  have hFnotW : ∀ x ∈ F, x ∉ W := by
    intro x hxF hxW
    exact (Finset.disjoint_left.mp hT.disj hxW) hxF
  have hFnotU : ∀ x ∈ F, x ∉ U := by
    intro x hxF hxU
    exact hFnotW x hxF (by
      rw [← hP.supp]
      exact Finset.mem_union_right _ hxU)
  have hFCdisj : Disjoint F C := by
    rw [Finset.disjoint_left]
    intro x hxF hxC
    exact hFnotW x hxF (hCsubW hxC)
  have hdropnodup : (P.drop p).Nodup :=
    hPnodup.sublist (List.drop_sublist p P)
  have hdrop_len : (P.drop p).length = f := by
    simp [f, List.length_drop]
  have hdrop2 : 2 ≤ (P.drop p).length := by
    rw [hdrop_len]
    omega
  have hdrop_singleton : ∀ x, P.drop p ≠ [x] := by
    intro x hsingle
    rw [hsingle] at hdrop2
    simp at hdrop2
  have hform_support :
      (P.drop p).formPerm.support = (P.drop p).toFinset :=
    List.support_formPerm_of_nodup _ hdropnodup hdrop_singleton
  have hdisjσ : σ.Disjoint (P.drop p).formPerm := by
    apply Equiv.Perm.disjoint_iff_eq_or_eq.mpr
    intro x
    by_cases hxP : x ∈ P
    · exact Or.inl (hP.valid.fix x hxP)
    · right
      apply List.formPerm_apply_of_notMem
      intro hxdrop
      exact hxP (List.mem_of_mem_drop hxdrop)
  have hform_move {x : V} (hx : x ∈ P.drop p) :
      (P.drop p).formPerm x ≠ x := by
    intro hfix
    have hle := (List.formPerm_apply_mem_eq_self_iff _ hdropnodup x hx).mp hfix
    omega
  let τJ : Perm V := σ * (P.drop p).formPerm
  have hret : ∃ y, P[p]? = some y ∧ G.Adj h y := hP.ret
  obtain ⟨y, hyp, hhy⟩ := hret
  have hpy : P[p] = y := by
    rw [List.getElem?_eq_getElem hpp] at hyp
    exact Option.some.inj hyp
  have hAdjP : G.Adj h P[p] := by
    simpa [hpy] using hhy
  have hτJarc : IsArcPerm G τJ := by
    by_cases hp0 : p = 0
    · have hhead : P.head? = some y := by
        simpa [List.head?_eq_getElem?, hp0, hP.valid.isPath.length_pos] using hyp
      have hheadArc : ∀ r, P.head? = some r → G.Adj h r := by
        intro r hr
        have hry : r = y := Option.some.inj (hr.symm.trans hhead)
        simpa [hry] using hhy
      have hc := Sys.closePerm_isArcPerm hS.oriented hP.valid hP.last hheadArc
      simpa [τJ, hp0, Sys.closePerm] using hc
    · have hd := Sys.detach_valid hS.oriented hP.valid hP.last
        (by omega) hpp hAdjP
      simpa [τJ, Sys.detach] using hd.arc
  have hτJ_cycle {x : V} (hx : x ∈ P.drop p) :
      τJ.cycleOf x = (P.drop p).formPerm := by
    have hfix : σ x = x := hP.valid.fix x (List.mem_of_mem_drop hx)
    have hmove := hform_move hx
    change (σ * (P.drop p).formPerm).cycleOf x = (P.drop p).formPerm
    rw [hdisjσ.cycleOf_mul_distrib]
    rw [(Equiv.Perm.cycleOf_eq_one_iff σ).mpr hfix, one_mul,
      (List.isCycle_formPerm hdropnodup hdrop2).cycleOf_eq hmove]
  have hτJ_move {x : V} (hx : x ∈ P.drop p) : τJ x ≠ x := by
    intro hfix
    have hc1 : τJ.cycleOf x = 1 :=
      (Equiv.Perm.cycleOf_eq_one_iff τJ).mpr hfix
    have hformone := hτJ_cycle hx
    rw [hc1] at hformone
    have hformfix : (P.drop p).formPerm x = x := by
      rw [← hformone]
      simp
    exact hform_move hx hformfix
  have hJpath {x : V} (hx : x ∈ C) :
      ∃ Q : List V, G.IsDirectedPath Q ∧ Q.head? = some x ∧
        (∀ z ∈ Q, z ∈ C) ∧ f ≤ Q.length := by
    have hxdrop : x ∈ P.drop p := List.mem_toFinset.mp hx
    let t : Sys V := Sys.ofCycle τJ x
    have ht : t.Valid G := Sys.ofCycle_valid hτJarc (hτJ_move hxdrop)
    have hsub : ∀ z ∈ t.path, z ∈ C := by
      intro z hz
      have hz' : z ∈ t.path.toFinset := by simpa using hz
      rw [Sys.ofCycle_path_toFinset, hτJ_cycle hxdrop, hform_support] at hz'
      exact hz'
    have hlen : t.path.length = f := by
      rw [Sys.ofCycle_length, hτJ_cycle hxdrop, hform_support]
      simp [f, List.card_toFinset, List.dedup_eq_self.mpr hdropnodup]
    exact ⟨t.path, ht.isPath, Sys.ofCycle_head (hτJ_move hxdrop), hsub,
      by omega⟩
  have hCne : C.Nonempty := by
    have hne : P.drop p ≠ [] := by
      intro hnil
      have hlen : (P.drop p).length = 0 := by simp [hnil]
      rw [List.length_drop] at hlen
      omega
    exact ⟨(P.drop p).head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
  have hChead : h ∈ C := by
    have hlastopt : P[P.length - 1]? = some h := by
      simpa [List.getLast?_eq_getElem?] using hP.last
    have hlast : P[P.length - 1] = h := by
      rw [List.getElem?_eq_getElem (by omega)] at hlastopt
      exact Option.some.inj hlastopt
    have hp_last : p ≤ P.length - 1 := by
      apply Nat.le_sub_of_add_le
      omega
    have hidx : p + (P.length - 1 - p) = P.length - 1 :=
      Nat.add_sub_of_le hp_last
    have hdropval : (P.drop p)[P.length - 1 - p] = h := by
      rw [List.getElem_drop]
      simpa only [hidx] using hlast
    have hdropidx : P.length - 1 - p < (P.drop p).length := by
      rw [List.length_drop]
      omega
    have hmem := List.getElem_mem hdropidx
    rw [hdropval] at hmem
    exact List.mem_toFinset.mpr hmem
  have hnoRoute : ∀ {x y : V}, x ∈ F → y ∈ C →
      ¬ Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∉ U) x y := by
    intro x y hxF hyC hroute
    have hFZ : F ⊆ (Finset.univ \ U) := by
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hFnotU z hz⟩
    have hCZ : C ⊆ (Finset.univ \ U) := by
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hCnotU z hz⟩
    have hroute' :
        Relation.ReflTransGen
          (fun u v => G.Adj u v ∧ v ∈ (Finset.univ \ U)) x y := by
      refine reflTransGen_mono (r := fun u v => G.Adj u v ∧ v ∉ U)
        (s := fun u v => G.Adj u v ∧ v ∈ (Finset.univ \ U)) ?_ hroute
      intro u v huv
      exact ⟨huv.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huv.2⟩⟩
    obtain ⟨R, hRpath, hRlen, hRmem⟩ :=
      connector_to_cycle (G := G) (a := a) (f := f) hFZ hCZ hFCdisj
        (fun z hz => exists_cycle_path_to (G := G) hT.cycF hz)
        (fun z hz => hJpath hz) hxF hyC hroute'
    have hRnotU : ∀ z ∈ R, z ∉ U := by
      intro z hz
      rcases hRmem z hz with hzF | hzmid | hzC
      · exact hFnotU z hzF
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzmid).1).2
      · exact hCnotU z hzC
    let sR : Sys V := ⟨R, σ⟩
    have hRvalid : sR.Valid G := by
      refine ⟨?_, hP.valid.arc, ?_⟩
      · simpa [sR] using hRpath
      · intro z hz
        apply perm_eq_self_of_not_mem_support
        intro hzS
        exact hRnotU z hz (by simpa [U] using hzS)
    have hRcard : #sR.supp = R.length + #U := by
      simpa [sR, U] using Sys.Valid.card_supp hRvalid
    have hRlegal := hT.legal sR hRvalid hP.legal
    rw [hRcard] at hRlegal
    omega
  have hreach_notW {x y : V} :
      Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∉ W) x y →
        x ∉ W → y ∉ W := by
    intro hxy
    cases hxy with
    | refl =>
        intro hx
        exact hx
    | tail hxy hstep =>
        intro _
        exact hstep.2
  let T : Finset V :=
    Finset.univ.filter (fun x =>
      ∃ z ∈ F, Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∉ W) z x)
  have hTmem {x : V} :
      x ∈ T ↔ ∃ z ∈ F,
        Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∉ W) z x := by
    simp [T]
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hT.F_nonempty
    exact ⟨x, hTmem.mpr ⟨x, hx, .refl⟩⟩
  have hTnotW : ∀ x ∈ T, x ∉ W := by
    intro x hx
    rcases hTmem.mp hx with ⟨z, hzF, hzx⟩
    exact hreach_notW hzx (hFnotW z hzF)
  have hTWdisj : Disjoint T W := by
    rw [Finset.disjoint_left]
    intro x hxT hxW
    exact hTnotW x hxT hxW
  have hTclosed {x y : V} (hx : x ∈ T) (hxy : G.Adj x y) (hyW : y ∉ W) :
      y ∈ T := by
    rcases hTmem.mp hx with ⟨z, hzF, hzx⟩
    apply hTmem.mpr
    exact ⟨z, hzF, hzx.tail ⟨hxy, hyW⟩⟩
  let A : Finset V := W.filter (fun x => ∃ z ∈ T, G.Adj z x)
  let Y : Finset V := U.filter (G.Adj h)
  have hAmem {x : V} :
      x ∈ A ↔ x ∈ W ∧ ∃ z ∈ T, G.Adj z x := by
    simp [A]
  have hYmem {x : V} : x ∈ Y ↔ x ∈ U ∧ G.Adj h x := by
    simp [Y]
  have hroute_split {x y : V} (hx : x ∈ T)
      (hxy : Relation.ReflTransGen G.Adj x y) :
      y ∈ T ∨ ∃ z ∈ T, ∃ w ∈ W, G.Adj z w := by
    induction hxy with
    | refl =>
        exact Or.inl hx
    | tail hxy hstep ih =>
        rename_i y z
        rcases ih with hyT | hex
        · by_cases hzW : z ∈ W
          · exact Or.inr ⟨y, hyT, z, hzW, hstep⟩
          · exact Or.inl (hTclosed hyT hstep hzW)
        · exact Or.inr hex
  have hWne : W.Nonempty := by
    refine ⟨P.head hPne, ?_⟩
    rw [← hP.supp]
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.head_mem hPne))
  have hAne : A.Nonempty := by
    obtain ⟨x, hxT⟩ := hTne
    obtain ⟨w, hwW⟩ := hWne
    rcases hroute_split hxT (hS.conn x w) with hwT | ⟨z, hzT, y, hyW, hzy⟩
    · exact (Finset.disjoint_left.mp hTWdisj hwT hwW).elim
    · refine ⟨y, hAmem.mpr ⟨hyW, z, hzT, hzy⟩⟩
  have hAsub : A ⊆ U := by
    intro x hxA
    have hxW := (hAmem.mp hxA).1
    by_contra hxU
    have hxW' : x ∈ P.toFinset ∪ U := by
      rw [← hP.supp] at hxW
      simpa [Sys.supp, U] using hxW
    rcases Finset.mem_union.mp hxW' with hxP | hxU'
    · rcases (hAmem.mp hxA).2 with ⟨z, hzT, hzx⟩
      rcases hTmem.mp hzT with ⟨z₀, hz₀F, hz₀z⟩
      have hr₁ :
          Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∉ U) z₀ z := by
        apply reflTransGen_mono (r := fun u v => G.Adj u v ∧ v ∉ W)
          (s := fun u v => G.Adj u v ∧ v ∉ U)
        · intro u v huv
          refine ⟨huv.1, ?_⟩
          intro hvU
          apply huv.2
          rw [← hP.supp]
          exact Finset.mem_union.mpr (Or.inr hvU)
        · exact hz₀z
      have hr₂ :
          Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∉ U) z₀ x :=
        hr₁.tail ⟨hzx, hxU⟩
      have hr₃ :
          Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∉ U) x h :=
        path_reach_last_avoiding hP.valid.isPath hP.last
          (List.mem_toFinset.mp hxP) hPnotU
      have hr : Relation.ReflTransGen
          (fun u v => G.Adj u v ∧ v ∉ U) z₀ h :=
        (hr₂.trans hr₃)
      exact hnoRoute hz₀F hChead hr
    · exact hxU hxU'
  have hYsub : Y ⊆ U := by
    intro x hx
    exact (hYmem.mp hx).1
  have hTpath_bound {Q : List V} (hQpath : G.IsDirectedPath Q)
      (hQsub : ∀ x ∈ Q, x ∈ T) : Q.length + #U ≤ 2 * d := by
    let sQ : Sys V := ⟨Q, σ⟩
    have hQvalid : sQ.Valid G := by
      refine ⟨?_, hP.valid.arc, ?_⟩
      · simpa [sQ] using hQpath
      · intro x hx
        apply perm_eq_self_of_not_mem_support
        intro hxS
        exact hTnotW x (hQsub x hx)
          (by
            rw [← hP.supp]
            exact Finset.mem_union.mpr (Or.inr hxS))
    have hQcard : #sQ.supp = Q.length + #U := by
      simpa [sQ, U] using Sys.Valid.card_supp hQvalid
    have hQlegal := hT.legal sQ hQvalid hP.legal
    rw [hQcard] at hQlegal
    exact hQlegal
  have hTdeg : ∀ x ∈ T, d - #A ≤ #(T.filter (G.Adj x)) := by
    intro x hxT
    have hsub : univ.filter (G.Adj x) ⊆
        (T.filter (G.Adj x)) ∪ A := by
      intro y hy
      have hyAdj := (Finset.mem_filter.mp hy).2
      by_cases hyT : y ∈ T
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hyT, hyAdj⟩))
      · have hyW : y ∈ W := by
          by_contra hyW
          exact hyT (hTclosed hxT hyAdj hyW)
        exact Finset.mem_union.mpr (Or.inr (hAmem.mpr ⟨hyW, x, hxT, hyAdj⟩))
    have hcard :
        #(univ.filter (G.Adj x)) ≤ #(T.filter (G.Adj x)) + #A := by
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hd := hS.deg x
    omega
  have hsizeA : #U + 1 ≤ 2 * #A := by
    have hApos : 0 < #A := Finset.card_pos.mpr hAne
    have hbound : 2 * (d - #A) + 1 ≤ 2 * d - #U := by
      by_cases hpos : 0 < d - #A
      · obtain ⟨Q, hQpath, hQsub, hQlen⟩ :=
          hS.ih (d - #A) (by omega) T hTne (by
            intro x hx
            exact hTdeg x hx)
        have hQupper := hTpath_bound hQpath hQsub
        omega
      · omega
    omega
  have hPlast : P[P.length - 1] = h := by
    have hlastopt : P[P.length - 1]? = some h := by
      simpa [List.getLast?_eq_getElem?] using hP.last
    rw [List.getElem?_eq_getElem (by omega)] at hlastopt
    exact Option.some.inj hlastopt
  have hPlen2 : 2 ≤ P.length := by omega
  have hppred : p ≤ P.length - 2 := by omega
  let r : V := P[P.length - 2]'(by omega)
  have hridx : P.length - 2 - p < (P.drop p).length := by
    rw [List.length_drop]
    have hidx : p + (P.length - 2 - p) = P.length - 2 :=
      Nat.add_sub_of_le hppred
    omega
  have hrval : (P.drop p)[P.length - 2 - p] = r := by
    rw [List.getElem_drop]
    have hidx : p + (P.length - 2 - p) = P.length - 2 :=
      Nat.add_sub_of_le hppred
    simp [r, hidx]
  have hrC : r ∈ C := by
    have hm := List.getElem_mem hridx
    rw [hrval] at hm
    exact List.mem_toFinset.mpr hm
  have hpredAdj : G.Adj r h := by
    have hi : P.length - 2 + 1 < P.length := by omega
    have hidx : P.length - 2 + 1 = P.length - 1 := by omega
    have hadj := List.isChain_iff_getElem.mp hP.valid.isPath.isChain
      (P.length - 2) hi
    have hadj' : G.Adj P[P.length - 2] P[P.length - 1] := by
      simpa only [hidx] using hadj
    simpa [r, hPlast] using hadj'
  have hrne : r ≠ h := by
    intro heq
    have heq' : P[P.length - 2] = P[P.length - 1] := by
      simpa [r, hPlast] using heq
    have hidx : P.length - 2 = P.length - 1 :=
      hPnodup.getElem_inj_iff.mp heq'
    omega
  let H : Finset V := C.filter (G.Adj h)
  have hHsub : H ⊆ (C.erase r).erase h := by
    intro x hx
    have hxC := (Finset.mem_filter.mp hx).1
    have hxAdj := (Finset.mem_filter.mp hx).2
    have hxh : x ≠ h := by
      intro heq
      exact hS.oriented (by simpa [heq] using hxAdj) (by simpa [heq] using hxAdj)
    have hxr : x ≠ r := by
      intro heq
      exact hS.oriented (by simpa [heq] using hxAdj) hpredAdj
    exact Finset.mem_erase.mpr
      ⟨hxh, Finset.mem_erase.mpr ⟨hxr, hxC⟩⟩
  have hCcard : #C = f := by
    simpa [C, List.card_toFinset, List.dedup_eq_self.mpr hdropnodup] using hdrop_len
  have hCerase_r : #(C.erase r) = #C - 1 :=
    Finset.card_erase_of_mem hrC
  have hhErase : h ∈ C.erase r := by
    exact Finset.mem_erase.mpr ⟨hrne.symm, hChead⟩
  have hHcard : #H ≤ f - 2 := by
    have hc := Finset.card_le_card hHsub
    rw [Finset.card_erase_of_mem hhErase, hCerase_r, hCcard] at hc
    omega
  have hWhead {x : V} (hx : G.Adj h x) : x ∈ W :=
    hT.heads (⟨P, σ⟩ : Sys V) hP.valid hP.legal hP.supp h hP.last x hx
  have hNsub : W.filter (G.Adj h) ⊆ Y ∪ H := by
    intro x hx
    have hxW := (Finset.mem_filter.mp hx).1
    have hxAdj := (Finset.mem_filter.mp hx).2
    by_cases hxU : x ∈ U
    · exact Finset.mem_union.mpr
        (Or.inl (hYmem.mpr ⟨hxU, hxAdj⟩))
    · have hxW' : x ∈ P.toFinset ∪ U := by
        rw [← hP.supp] at hxW
        simpa [Sys.supp, U] using hxW
      rcases Finset.mem_union.mp hxW' with hxP | hxU'
      · obtain ⟨j, hjlt, hjval⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxP)
        have hjp : p ≤ j := hP.headsJ j hjlt (by simpa [hjval] using hxAdj)
        have hdropidx : j - p < (P.drop p).length := by
          rw [List.length_drop]
          omega
        have hdropval : (P.drop p)[j - p] = x := by
          rw [List.getElem_drop]
          have hidx : p + (j - p) = j := Nat.add_sub_of_le hjp
          simp [hjval, hidx]
        have hdropmem := List.getElem_mem hdropidx
        rw [hdropval] at hdropmem
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr hdropmem, hxAdj⟩))
      · exact (hxU hxU').elim
  have hdegW : d ≤ #(W.filter (G.Adj h)) := by
    apply (hS.deg h).trans
    apply Finset.card_le_card
    intro x hx
    have hxAdj := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hWhead hxAdj, hxAdj⟩
  have hNcard :
      #(W.filter (G.Adj h)) ≤ #Y + #H := by
    exact (Finset.card_le_card hNsub).trans (Finset.card_union_le _ _)
  have hsizeY : d + 2 ≤ #Y + a := by
    have hdegY : d ≤ #Y + #H := hdegW.trans hNcard
    have hbound : d ≤ #Y + (f - 2) := by
      exact hdegY.trans (Nat.add_le_add_left hHcard #Y)
    have hf2 : 2 ≤ f := by omega
    calc
      d + 2 ≤ (#Y + (f - 2)) + 2 := Nat.add_le_add_right hbound 2
      _ = #Y + f := by simp [Nat.add_assoc, Nat.sub_add_cancel hf2]
      _ ≤ #Y + a := Nat.add_le_add_left hfa #Y
  have hTreach {x y : V} (hx : x ∈ T)
      (hxy : Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∉ W) x y) :
      y ∈ T := by
    induction hxy with
    | refl => exact hx
    | tail hxy hstep ih =>
        exact hTclosed ih hstep.1 hstep.2
  have hreachT {x y : V} (hx : x ∈ T)
      (hxy : Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∉ W) x y) :
      Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∈ T) x y := by
    induction hxy with
    | refl => exact .refl
    | tail hxy hstep ih =>
        exact ih.tail ⟨hstep.1, hTclosed (hTreach hx hxy) hstep.1 hstep.2⟩
  have hprefix {α : V} (hα : α ∈ A) :
      ∃ R : List V, G.IsDirectedPath R ∧ R.getLast? = some α ∧
        a + 1 ≤ R.length ∧ (∀ z ∈ R, z ∈ F ∨ z ∈ T ∨ z = α) := by
    rcases (hAmem.mp hα).2 with ⟨t, ht, htα⟩
    rcases hTmem.mp ht with ⟨z, hzF, hzt⟩
    have hzT : z ∈ T := hTmem.mpr ⟨z, hzF, .refl⟩
    have hztT := hreachT hzT hzt
    have hztZ :
        Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∈ (T ∪ {α})) z t :=
      reflTransGen_mono (by
        intro u v huv
        exact ⟨huv.1, Finset.mem_union.mpr (Or.inl huv.2)⟩) hztT
    have hrouteα :
        Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∈ (T ∪ {α})) z α :=
      hztZ.tail ⟨htα, Finset.mem_union.mpr (Or.inr (by simp))⟩
    have hFT : F ⊆ T := by
      intro x hx
      exact hTmem.mpr ⟨x, hx, .refl⟩
    have hFTZ : F ⊆ T ∪ {α} := by
      intro x hx
      exact Finset.mem_union.mpr (Or.inl (hFT hx))
    have hαZ : ({α} : Finset V) ⊆ T ∪ {α} := by simp
    have hdisj : Disjoint F ({α} : Finset V) := by
      rw [Finset.disjoint_left]
      intro x hxF hxα
      have hxeq : x = α := by simpa using hxα
      have hαW : α ∈ W := (hAmem.mp hα).1
      exact hFnotW x hxF (by simpa [hxeq] using hαW)
    obtain ⟨R, hRpath, hRlast, hRlen, hRmem⟩ :=
      connector_to_singleton (G := G) (a := a) (F := F)
        (Z := T ∪ {α}) (α := α) hFTZ hαZ hdisj
        (fun x hx => exists_cycle_path_to (G := G) hT.cycF hx)
        hzF hrouteα
    have hRset : ∀ z ∈ R, z ∈ F ∨ z ∈ T ∨ z = α := by
      intro z hz
      rcases hRmem z hz with hzF | hzmid | hza
      · exact Or.inl hzF
      · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hzmid).1 with hzT | hzα
        · exact Or.inr (Or.inl hzT)
        · exact Or.inr (Or.inr (by simpa using hzα))
      · exact Or.inr (Or.inr hza)
    exact ⟨R, hRpath, hRlast, hRlen, hRset⟩
  have hPstart {x : V} (hx : x ∈ P) :
      ∃ Q : List V, G.IsDirectedPath Q ∧ Q.head? = some x ∧
        (∀ z ∈ Q, z ∈ P.toFinset) ∧ f ≤ Q.length := by
    by_cases hxC : x ∈ C
    · obtain ⟨Q, hQpath, hQhead, hQsub, hQlen⟩ := hJpath hxC
      refine ⟨Q, hQpath, hQhead, ?_, hQlen⟩
      intro z hz
      exact hCsubP (hQsub z hz)
    · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem (l := P) hx
      have hip : i < p := by
        by_contra hip
        have hpi : p ≤ i := by omega
        have hdropidx : i - p < (P.drop p).length := by
          rw [List.length_drop]
          omega
        have hdropval : (P.drop p)[i - p] = x := by
          rw [List.getElem_drop]
          have hidx : p + (i - p) = i := Nat.add_sub_of_le hpi
          simp [hxi, hidx]
        have hdropmem := List.getElem_mem hdropidx
        rw [hdropval] at hdropmem
        exact hxC (List.mem_toFinset.mpr hdropmem)
      let Q := P.drop i
      have hQpath : G.IsDirectedPath Q := by
        dsimp [Q]
        exact hP.valid.isPath.drop hi
      have hQhead : Q.head? = some x := by
        dsimp [Q]
        rw [List.drop_eq_getElem_cons hi]
        simp [hxi]
      have hQsub : ∀ z ∈ Q, z ∈ P.toFinset := by
        intro z hz
        exact List.mem_toFinset.mpr (List.mem_of_mem_drop hz)
      have hQlen : f ≤ Q.length := by
        dsimp [Q]
        rw [List.length_drop]
        omega
      exact ⟨Q, hQpath, hQhead, hQsub, hQlen⟩
  have hUsubW : U ⊆ W := by
    intro x hx
    have hx' : x ∈ (⟨P, σ⟩ : Sys V).supp := by
      exact Finset.mem_union.mpr (Or.inr (by simpa [U] using hx))
    simpa [hP.supp] using hx'
  have hPsubW : ∀ x ∈ P, x ∈ W := by
    intro x hx
    have hx' : x ∈ (⟨P, σ⟩ : Sys V).supp := by
      exact Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr hx))
    simpa [hP.supp] using hx'
  have hCommon : CommonDeg G d a U A Y := by
    intro s₁ s₂ hs₁ hs₂ hl₁ hl₂ hs₁U hs₂U hα hβ w hw₁ hw₂
    rcases hα with ⟨α, hαA, hαhead⟩
    rcases hβ with ⟨β, hβY, hβhead⟩
    have hs₁pathU : ∀ z ∈ s₁.path, z ∈ U := by
      intro z hz
      rw [← hs₁U]
      exact Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr hz))
    have hs₂pathU : ∀ z ∈ s₂.path, z ∈ U := by
      intro z hz
      rw [← hs₂U]
      exact Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr hz))
    have hs₁cycU : s₁.cyc.support ⊆ U := by
      intro z hz
      rw [← hs₁U]
      exact Finset.mem_union.mpr (Or.inr hz)
    have hs₂cycU : s₂.cyc.support ⊆ U := by
      intro z hz
      rw [← hs₂U]
      exact Finset.mem_union.mpr (Or.inr hz)
    have hβpath : β ∈ s₂.path := by
      obtain ⟨L, hL⟩ := List.head?_eq_some_iff.mp hβhead
      simp [hL]
    have hβadj : G.Adj h β := (hYmem.mp hβY).2
    have hPdisj₂ : P.Disjoint s₂.path := by
      apply List.disjoint_iff_ne.mpr
      intro x hx y hy hxy
      exact hPnotU x hx (by simpa [hxy] using hs₂pathU y hy)
    let sY : Sys V := ⟨P ++ s₂.path, s₂.cyc⟩
    have hsYpath : G.IsDirectedPath (P ++ s₂.path) :=
      append_arc_path hP.valid.isPath hs₂.isPath hPdisj₂ hP.last hβhead hβadj
    have hsYvalid : sY.Valid G := by
      refine ⟨?_, hs₂.arc, ?_⟩
      · simpa [sY] using hsYpath
      · intro z hz
        dsimp [sY] at hz ⊢
        rcases List.mem_append.mp hz with hzP | hz₂
        · have hznotU : z ∉ U := hPnotU z hzP
          apply perm_eq_self_of_not_mem_support
          intro hzc
          exact hznotU (hs₂cycU hzc)
        · exact hs₂.fix z hz₂
    have hsYsupp : sY.supp = W := by
      calc
        sY.supp = P.toFinset ∪ s₂.supp := by
          dsimp [sY, Sys.supp]
          rw [List.toFinset_append]
          ac_rfl
        _ = W := by
          rw [hs₂U, ← hP.supp]
          rfl
    have hsYlong : LongCycles a sY.cyc := by
      simpa [sY] using hl₂
    have hsYlast : sY.path.getLast? = some w := by
      dsimp [sY]
      rw [List.getLast?_append_of_ne_nil P hs₂.isPath.ne_nil]
      exact hw₂
    have hWout : ∀ x, G.Adj w x → x ∈ W :=
      hT.heads sY hsYvalid hsYlong hsYsupp w hsYlast
    have hnoP : ∀ {x : V}, x ∈ P → G.Adj w x → False := by
      intro x hxP hxwx
      obtain ⟨R, hRpath, hRlast, hRlen, hRmem⟩ := hprefix hαA
      have hRne : R ≠ [] := hRpath.ne_nil
      have hRlen2 : 2 ≤ R.length := by omega
      have hRdrop : G.IsDirectedPath R.dropLast := by
        rw [List.dropLast_eq_take]
        exact hRpath.take (by omega)
      have hRlastval : R.getLast hRne = α :=
        Option.some.inj ((List.getLast?_eq_some_getLast hRne).symm.trans hRlast)
      have hRdrop_noα : ∀ z ∈ R.dropLast, z ≠ α := by
        intro z hz hza
        have hEq : R.dropLast ++ [α] = R := by
          simpa [hRlastval] using (List.dropLast_append_getLast hRne)
        have hnd : (R.dropLast ++ [α]).Nodup := by
          rw [hEq]
          exact hRpath.nodup
        exact (List.disjoint_iff_ne.mp (List.nodup_append'.mp hnd).2.2)
          z hz α (by simp) hza
      have hRdropClass : ∀ z ∈ R.dropLast, z ∈ F ∨ z ∈ T := by
        intro z hz
        rcases hRmem z (List.mem_of_mem_dropLast hz) with hzF | hzT | hzα
        · exact Or.inl hzF
        · exact Or.inr hzT
        · exact (hRdrop_noα z hz hzα).elim
      have hRdrop_notW : ∀ z ∈ R.dropLast, z ∉ W := by
        intro z hz
        rcases hRdropClass z hz with hzF | hzT
        · exact hFnotW z hzF
        · exact hTnotW z hzT
      have hRdrop_notU : ∀ z ∈ R.dropLast, z ∉ U := by
        intro z hz hzU
        exact hRdrop_notW z hz (hUsubW hzU)
      have hRdisj : R.dropLast.Disjoint s₁.path := by
        apply List.disjoint_iff_ne.mpr
        intro z hz y hy hzy
        exact hRdrop_notU z hz (by simpa [hzy] using hs₁pathU y hy)
      have hRdrop_last :
          R.dropLast.getLast? = some R[R.length - 2] := by
        rw [List.getLast?_dropLast]
        simp [show ¬ R.length ≤ 1 by omega]
      have hchain :=
        List.isChain_iff_getElem.mp hRpath.isChain (R.length - 2) (by omega)
      have hidx : R.length - 2 + 1 = R.length - 1 := by omega
      have hchain' : G.Adj R[R.length - 2] R[R.length - 1] := by
        simpa only [hidx] using hchain
      have hlastidx : R[R.length - 1] = α := by
        have hopt : R[R.length - 1]? = some α := by
          simpa [List.getLast?_eq_getElem?] using hRlast
        rw [List.getElem?_eq_getElem (by omega)] at hopt
        exact Option.some.inj hopt
      have hRdropAdj : G.Adj R[R.length - 2] α := by
        simpa [hlastidx] using hchain'
      let K : List V := R.dropLast ++ s₁.path
      have hKpath : G.IsDirectedPath K := by
        dsimp [K]
        exact append_arc_path hRdrop hs₁.isPath hRdisj hRdrop_last hαhead hRdropAdj
      have hKlast : K.getLast? = some w := by
        dsimp [K]
        rw [List.getLast?_append_of_ne_nil R.dropLast hs₁.isPath.ne_nil]
        exact hw₁
      have hKlen : K.length = (R.length - 1) + s₁.path.length := by
        simp [K, List.length_dropLast]
      have hKvalid : (⟨K, s₁.cyc⟩ : Sys V).Valid G := by
        refine ⟨?_, hs₁.arc, ?_⟩
        · simpa using hKpath
        · intro z hz
          dsimp [K] at hz
          rcases List.mem_append.mp hz with hzR | hz₁
          · apply perm_eq_self_of_not_mem_support
            intro hzc
            exact hRdrop_notU z hzR (hs₁cycU hzc)
          · exact hs₁.fix z hz₁
      obtain ⟨Q, hQpath, hQhead, hQsub, hQlen⟩ := hPstart hxP
      have hKQdisj : K.Disjoint Q := by
        apply List.disjoint_iff_ne.mpr
        intro z hz y hy hzy
        dsimp [K] at hz
        rcases List.mem_append.mp hz with hzR | hz₁
        · have hznotW := hRdrop_notW z hzR
          have hyP : y ∈ P := List.mem_toFinset.mp (hQsub y hy)
          exact hznotW (by simpa [hzy] using hPsubW y hyP)
        · have hzU := hs₁pathU z hz₁
          have hyP : y ∈ P := List.mem_toFinset.mp (hQsub y hy)
          exact hPnotU y hyP (by simpa [hzy] using hzU)
      have hKQpath : G.IsDirectedPath (K ++ Q) :=
        append_arc_path hKpath hQpath hKQdisj hKlast hQhead hxwx
      have hKQvalid : (⟨K ++ Q, s₁.cyc⟩ : Sys V).Valid G := by
        refine ⟨hKQpath, hs₁.arc, ?_⟩
        intro z hz
        rcases List.mem_append.mp hz with hzK | hzQ
        · exact hKvalid.fix z hzK
        · apply perm_eq_self_of_not_mem_support
          intro hzc
          have hzU := hs₁cycU hzc
          have hzP : z ∈ P := List.mem_toFinset.mp (hQsub z hzQ)
          exact hPnotU z hzP hzU
      have hlegal := hT.legal (⟨K ++ Q, s₁.cyc⟩ : Sys V) hKQvalid hl₁
      have hcard := Sys.Valid.card_supp hKQvalid
      have hs₁card := Sys.Valid.card_supp hs₁
      have hs₁cardU : #U = s₁.path.length + #s₁.cyc.support := by
        rw [← hs₁U]
        exact hs₁card
      rw [hcard] at hlegal
      change (K ++ Q).length + #s₁.cyc.support ≤ 2 * d at hlegal
      have hlegal' := hlegal
      rw [List.length_append, hKlen] at hlegal'
      omega
    have hdW : d ≤ #(W.filter (G.Adj w)) := by
      apply (hS.deg w).trans
      apply Finset.card_le_card
      intro x hx
      have hxAdj := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨hWout x hxAdj, hxAdj⟩
    have hWU : W.filter (G.Adj w) ⊆ U.filter (G.Adj w) := by
      intro x hx
      have hxW := (Finset.mem_filter.mp hx).1
      have hxAdj := (Finset.mem_filter.mp hx).2
      have hxPU : x ∈ P.toFinset ∪ U := by
        rw [← hP.supp] at hxW
        simpa [Sys.supp, U] using hxW
      rcases Finset.mem_union.mp hxPU with hxP | hxU
      · exact (hnoP (List.mem_toFinset.mp hxP) hxAdj).elim
      · exact Finset.mem_filter.mpr ⟨hxU, hxAdj⟩
    exact hdW.trans (Finset.card_le_card hWU)
  have hdegS : ∀ v, σ v ∈ Y → d ≤ b + #(U.filter (G.Adj v)) := by
    intro v hv
    have hvAdj : G.Adj h (σ v) := (hYmem.mp hv).2
    have hvMove : σ (σ v) ≠ σ v := by
      apply Equiv.Perm.mem_support.mp
      simpa [U] using (hYmem.mp hv).1
    let s₀ : Sys V := ⟨P, σ⟩
    have hs₀valid : s₀.Valid G := by simpa [s₀] using hP.valid
    let sA : Sys V := s₀.appendCycle (σ v)
    have hsAvalid : sA.Valid G := by
      dsimp [sA]
      exact Sys.appendCycle_valid hs₀valid (by simpa [s₀] using hP.last)
        hvMove hvAdj
    have hsAlong : LongCycles a sA.cyc := by
      simpa [sA] using (Sys.appendCycle_longCycles (s := s₀) hP.legal)
    have hsAsupp : sA.supp = W := by
      have hsAsupp' : sA.supp = (⟨P, σ⟩ : Sys V).supp := by
        simpa [sA, s₀] using
          (Sys.appendCycle_supp (s := s₀) hs₀valid hvMove)
      exact hsAsupp'.trans hP.supp
    have hsAlast : sA.path.getLast? = some v := by
      have hh := Sys.appendCycle_getLast (s := s₀) hvMove
      simpa [sA, s₀] using hh
    have hcycleLong : a < #(σ.cycleOf (σ v)).support :=
      hP.legal (σ v) hvMove
    have hsApathlen :
        sA.path.length = P.length + #(σ.cycleOf (σ v)).support := by
      simpa [sA, s₀] using
        (Sys.appendCycle_length (s := s₀) (y := σ v))
    have hAout : ∀ x, G.Adj v x → x ∈ W :=
      hT.heads sA hsAvalid hsAlong hsAsupp v hsAlast
    have hPneighbor : ∀ {x : V}, x ∈ P → G.Adj v x →
        ∃ j, ∃ hj : j < P.length, k ≤ j ∧ P[j] = x := by
      intro x hxP hVx
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hxP
      have hjge : k ≤ j := by
        by_contra hjsmall
        have hjltk : j < k := Nat.lt_of_not_ge hjsmall
        have hjopt : P[j]? = some x := by
          rw [List.getElem?_eq_getElem hj]
          simpa using congrArg (fun z => some z) hjx
        by_cases hj0 : j = 0
        · have hPhead : P.head? = some x := by
            simpa [List.head?_eq_getElem?, hj0] using hjopt
          have hAhead : sA.path.head? = some x := by
            have hh := Sys.appendCycle_head (s := s₀) (y := σ v) hs₀valid
            simpa [sA, s₀, hPhead] using hh
          have hcloseArc : IsArcPerm G sA.closePerm :=
            Sys.closePerm_isArcPerm hS.oriented hsAvalid hsAlast (by
              intro r hr
              have hrx : r = x := Option.some.inj (hr.symm.trans hAhead)
              simpa [hrx] using hVx)
          have hcloseSupp : sA.closePerm.support = sA.supp :=
            Sys.closePerm_support hS.oriented hsAvalid hsAlast (by
              intro r hr
              have hrx : r = x := Option.some.inj (hr.symm.trans hAhead)
              simpa [hrx] using hVx)
          have hcloseLong : LongCycles a sA.closePerm :=
            Sys.closePerm_longCycles hS.oriented hsAvalid hsAlast (by
              intro r hr
              have hrx : r = x := Option.some.inj (hr.symm.trans hAhead)
              simpa [hrx] using hVx) (by
                rw [hsApathlen]
                omega) hsAlong
          exact hT.noCover sA.closePerm hcloseArc hcloseLong
            (hcloseSupp.trans hsAsupp)
        · have hjpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          have hjltA : j < sA.path.length := by
            rw [hsApathlen]
            omega
          have hjA : sA.path[j] = x := by
            have hjAopt : sA.path[j]? = some x := by
              dsimp [sA, s₀, Sys.appendCycle]
              rw [List.getElem?_append_left hj]
              rw [List.getElem?_eq_getElem hj]
              simpa using congrArg (fun z => some z) hjx
            have hjAopt' : sA.path[j]? = some (sA.path[j]) :=
              List.getElem?_eq_getElem hjltA
            exact Option.some.inj (hjAopt'.symm.trans hjAopt)
          have hjarc : G.Adj v sA.path[j] := by
            simpa [hjA] using hVx
          have hlongsuffix : a < sA.path.length - j := by
            rw [hsApathlen]
            omega
          have hdetValid : (sA.detach j).Valid G :=
            Sys.detach_valid hS.oriented hsAvalid hsAlast hjpos hjltA hjarc
          have hdetLong : LongCycles a (sA.detach j).cyc :=
            Sys.detach_longCycles hS.oriented hsAvalid hsAlast hjltA hjarc
              hlongsuffix hsAlong
          have hdetSupp : (sA.detach j).supp = W :=
            (Sys.detach_supp hS.oriented hsAvalid hsAlast hjltA hjarc).trans
              hsAsupp
          have hdetLen := Sys.detach_length (s := sA) (j := j) (Nat.le_of_lt hjltA)
          have hlow := hP.pathLower (sA.detach j) hdetValid hdetLong hdetSupp
          omega
      exact ⟨j, hj, hjge, hjx⟩
    let B : Finset V := (P.drop k).toFinset
    have hBcard : #B = b := by
      have hdropnodupB : (P.drop k).Nodup :=
        hPnodup.sublist (List.drop_sublist k P)
      have hdrop_lenB : (P.drop k).length = b := by
        rw [List.length_drop, hP.len]
        omega
      simpa [B, List.card_toFinset, List.dedup_eq_self.mpr hdropnodupB] using hdrop_lenB
    have hNsub : W.filter (G.Adj v) ⊆ (U.filter (G.Adj v)) ∪ B := by
      intro x hx
      have hxW := (Finset.mem_filter.mp hx).1
      have hxAdj := (Finset.mem_filter.mp hx).2
      by_cases hxU : x ∈ U
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hxU, hxAdj⟩))
      · have hxPU : x ∈ P.toFinset ∪ U := by
          rw [← hP.supp] at hxW
          simpa [Sys.supp, U] using hxW
        rcases Finset.mem_union.mp hxPU with hxP | hxU'
        · obtain ⟨j, hjlt, hjk, hjx⟩ :=
            hPneighbor (List.mem_toFinset.mp hxP) hxAdj
          have hdropidx : j - k < (P.drop k).length := by
            rw [List.length_drop]
            omega
          have hdropval : (P.drop k)[j - k] = x := by
            rw [List.getElem_drop]
            have hidx : k + (j - k) = j := Nat.add_sub_of_le hjk
            simp [hjx, hidx]
          have hdropmem := List.getElem_mem hdropidx
          rw [hdropval] at hdropmem
          exact Finset.mem_union.mpr
            (Or.inr (List.mem_toFinset.mpr hdropmem))
        · exact (hxU hxU').elim
    have hdW : d ≤ #(W.filter (G.Adj v)) := by
      apply (hS.deg v).trans
      apply Finset.card_le_card
      intro x hx
      have hxAdj := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨hAout x hxAdj, hxAdj⟩
    have hNcard :
        #(W.filter (G.Adj v)) ≤ #(U.filter (G.Adj v)) + #B := by
      exact (Finset.card_le_card hNsub).trans (Finset.card_union_le _ _)
    have hbound := hdW.trans hNcard
    rw [hBcard] at hbound
    simpa [Nat.add_comm] using hbound
  refine ⟨A, Y, ?_⟩
  exact
    { arc := hP.valid.arc
      long := hP.legal
      supp := rfl
      three_le := hT.three_le
      one_le_b := hP.one_le_b
      b_add_two_le := hbf.trans hfa
      card_U := hcardU
      A_sub := by simpa [U] using hAsub
      Y_sub := by simpa [U] using hYsub
      common := by simpa [U] using hCommon
      sizeA := by simpa [U] using hsizeA
      sizeY := hsizeY
      degS := by simpa [U] using hdegS }

end Papers.arxiv_2612_09406
