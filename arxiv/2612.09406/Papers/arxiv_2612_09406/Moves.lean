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
# Detaching suffixes, extending and closing paths

Lemmas on the remaining moves (`Sys.detach`, `Sys.extend`, `Sys.closePerm`) used in
Sections 2-7 of Brukhman's proof (`arXiv:2612.09406v1`): an arc from the path end back to the
path cuts off a suffix as a cycle, an arc to a fresh vertex extends the path, and an arc to
the path start closes it.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [DecidableEq V]

namespace Sys

variable {G : Digraph V} {s : Sys V}

omit [DecidableEq V] in
private theorem drop_getLast_eq {w : V} {j : ℕ} (hw : s.path.getLast? = some w)
    (hj : j < s.path.length) : (s.path.drop j).getLast? = some w := by
  have hnil : s.path.drop j ≠ [] := by
    intro hnil
    have hlen : (s.path.drop j).length = 0 := by simp [hnil]
    rw [List.length_drop] at hlen
    omega
  rw [← List.getLast?_append_of_ne_nil (s.path.take j) hnil]
  rw [List.take_append_drop]
  exact hw

omit [DecidableEq V] in
private theorem drop_head_eq {j : ℕ} (hj : j < s.path.length) :
    (s.path.drop j).head? = some s.path[j] := by
  rw [List.drop_eq_getElem_cons hj]
  simp

omit [DecidableEq V] in
private theorem drop_not_singleton {w : V} {j : ℕ} (hG : G.IsOriented)
    (hw : s.path.getLast? = some w) (hj : j < s.path.length)
    (hwj : G.Adj w s.path[j]) (x : V) : s.path.drop j ≠ [x] := by
  intro hsingle
  have hhead := drop_head_eq (s := s) hj
  rw [hsingle] at hhead
  have hxj : x = s.path[j] := Option.some.inj hhead
  have hlast := drop_getLast_eq (s := s) hw hj
  rw [hsingle] at hlast
  have hxw : x = w := Option.some.inj hlast
  have hpw : s.path[j] = w := hxj.symm.trans hxw
  exact hG.isLoopless w (by simpa [hpw] using hwj)

private theorem isArcPerm_formPerm_of_cycle {P : List V} {w : V}
    (hP : G.IsDirectedPath P) (hw : P.getLast? = some w)
    (hr : ∀ r, P.head? = some r → G.Adj w r) :
    IsArcPerm G P.formPerm := by
  intro x hx
  by_cases hxm : x ∈ P
  · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxm
    subst x
    rw [List.formPerm_apply_getElem P hP.nodup i hi]
    by_cases hn : i + 1 < P.length
    · simpa [Nat.mod_eq_of_lt hn] using
        List.isChain_iff_getElem.mp hP.isChain i hn
    · have hilast : i + 1 = P.length := by omega
      have hlast : P[i] = w := by
        have hlast' : P[P.length - 1]? = some w := by
          simpa [List.getLast?_eq_getElem?] using hw
        have hi' : i = P.length - 1 := by omega
        have hval : P[i]? = some w := by simpa [hi'] using hlast'
        rw [List.getElem?_eq_getElem hi] at hval
        exact Option.some.inj hval
      have hhead : P.head? = some P[0] := by
        rw [List.head?_eq_getElem?]
        simp [hP.length_pos]
      have hrel := hr _ hhead
      simpa [hilast, Nat.mod_self, hlast] using hrel
  · exact (hx (List.formPerm_apply_of_notMem hxm)).elim

omit [DecidableEq V] in
private theorem closed_path_two_le_length (hG : G.IsOriented)
    {P : List V} {w : V} (hP : G.IsDirectedPath P)
    (hw : P.getLast? = some w)
    (hr : ∀ r, P.head? = some r → G.Adj w r) :
    2 ≤ P.length := by
  have hpos : 0 < P.length := hP.length_pos
  have hne : P.length ≠ 1 := by
    intro hlen
    obtain ⟨x, hxs⟩ := List.length_eq_one_iff.mp hlen
    have hhead : P.head? = some x := by simp [hxs]
    have hlast : P.getLast? = some x := by simp [hxs]
    have hxw : x = w := Option.some.inj (hlast.symm.trans hw)
    exact hG.isLoopless w (by simpa [hxw] using hr x hhead)
  omega

omit [DecidableEq V] in
private theorem closed_path_not_singleton (hG : G.IsOriented)
    {P : List V} {w : V} (hw : P.getLast? = some w)
    (hr : ∀ r, P.head? = some r → G.Adj w r) (x : V) : P ≠ [x] := by
  intro hP
  have hhead : P.head? = some x := by simp [hP]
  have hlast : P.getLast? = some x := by simp [hP]
  have hxw : x = w := Option.some.inj (hlast.symm.trans hw)
  exact hG.isLoopless w (by simpa [hxw] using hr x hhead)

private theorem longCycles_formPerm_of_cycle [Fintype V] (hG : G.IsOriented)
    {P : List V} {w : V} (hP : G.IsDirectedPath P)
    (hw : P.getLast? = some w)
    (hr : ∀ r, P.head? = some r → G.Adj w r)
    {a : ℕ} (ha : a < P.length) : LongCycles a P.formPerm := by
  have hlen : 2 ≤ P.length := closed_path_two_le_length hG hP hw hr
  have hcycle : P.formPerm.IsCycle := List.isCycle_formPerm hP.nodup hlen
  have hsupport : P.formPerm.support = P.toFinset :=
    List.support_formPerm_of_nodup P hP.nodup
      (closed_path_not_singleton hG hw hr)
  intro x hx
  rw [hcycle.cycleOf_eq hx, hsupport, List.card_toFinset,
    List.dedup_eq_self.mpr hP.nodup]
  exact ha

omit [DecidableEq V] in
private theorem getElem_ne_last {L : List V} {w : V} {i : ℕ}
    (hL : L.Nodup) (hw : L.getLast? = some w)
    (hi : i + 1 < L.length) : L[i] ≠ w := by
  have hlast : L[L.length - 1] = w := by
    have hlast' : L[L.length - 1]? = some w := by
      simpa [List.getLast?_eq_getElem?] using hw
    rw [List.getElem?_eq_getElem (by omega)] at hlast'
    exact Option.some.inj hlast'
  intro hEq
  have hidx : i = L.length - 1 :=
    hL.getElem_inj_iff.mp (hEq.trans hlast.symm)
  omega

private theorem nxt_eq_some_next {L : List V} {w x : V}
    (hL : L.Nodup) (hw : L.getLast? = some w)
    (hx : x ∈ L) (hxw : x ≠ w) :
    nxt L x = some (L.next x hx) := by
  have hne : L ≠ [] := List.ne_nil_of_mem hx
  have hlast : L.getLast hne = w :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hw)
  have hxlast : x ≠ L.getLast hne := by simpa [hlast] using hxw
  have hxdrop : x ∈ L.dropLast :=
    List.mem_dropLast_of_mem_of_ne_getLast hx hxlast
  apply (nxt_eq_some_iff hL).2
  simpa [List.next] using List.nextOr_infix_of_mem_dropLast hxdrop
    (L.get ⟨0, List.length_pos_of_mem hx⟩)

omit [DecidableEq V] in
private theorem list_drop_getLast_eq {L : List V} {w : V} {j : ℕ}
    (hw : L.getLast? = some w) (hj : j < L.length) :
    (L.drop j).getLast? = some w := by
  have hnil : L.drop j ≠ [] := by
    intro hnil
    have hlen : (L.drop j).length = 0 := by simp [hnil]
    rw [List.length_drop] at hlen
    omega
  rw [← List.getLast?_append_of_ne_nil (L.take j) hnil]
  rw [List.take_append_drop]
  exact hw

private theorem nxt_drop_eq_nxt {L : List V} {w x : V} {j : ℕ}
    (hL : L.Nodup) (hw : L.getLast? = some w) (hj : j < L.length)
    (hx : x ∈ L.drop j) (hxw : x ≠ w) :
    nxt (L.drop j) x = nxt L x := by
  have hdrop : (L.drop j).Nodup := hL.sublist (List.drop_sublist j L)
  have hlast := list_drop_getLast_eq hw hj
  have hnone : nxt (L.drop j) x ≠ none := by
    intro hnone
    rcases (nxt_eq_none_iff hdrop).mp hnone with hnot | hlastx
    · exact hnot hx
    · exact hxw (Option.some.inj (hlastx.symm.trans hlast))
  generalize hval : nxt (L.drop j) x = q
  cases q with
  | none => exact (hnone (by simp [hval])).elim
  | some y =>
      have hpair : [x, y] <:+: L.drop j :=
        (nxt_eq_some_iff hdrop).mp (by simp [hval])
      have hpair' : [x, y] <:+: L :=
        hpair.trans (List.drop_suffix j L).isInfix
      have hold : nxt L x = some y := (nxt_eq_some_iff hL).mpr hpair'
      simp [hold]

private theorem nxt_take_eq_nxt {L : List V} {x v : V} {j : ℕ}
    (hL : L.Nodup)
    (hx : x ∈ L.take j) (hxv : x ≠ v)
    (hv : (L.take j).getLast? = some v) :
    nxt (L.take j) x = nxt L x := by
  have htake : (L.take j).Nodup := hL.sublist (List.take_sublist j L)
  have hnone : nxt (L.take j) x ≠ none := by
    intro hnone
    rcases (nxt_eq_none_iff htake).mp hnone with hnot | hlastx
    · exact hnot hx
    · exact hxv (Option.some.inj (hlastx.symm.trans hv))
  generalize hval : nxt (L.take j) x = q
  cases q with
  | none => exact (hnone (by simp [hval])).elim
  | some y =>
      have hpair : [x, y] <:+: L.take j :=
        (nxt_eq_some_iff htake).mp (by simp [hval])
      have hpair' : [x, y] <:+: L :=
        hpair.trans (List.take_prefix j L).isInfix
      have hold : nxt L x = some y := (nxt_eq_some_iff hL).mpr hpair'
      simp [hold]

private theorem disjoint_formPerm_of_fix {P : List V} (hs : s.Valid G)
    (hP : ∀ x ∈ P, x ∈ s.path) : s.cyc.Disjoint P.formPerm :=
  Equiv.Perm.disjoint_iff_eq_or_eq.mpr fun x => by
    by_cases hxm : x ∈ P
    · exact Or.inl (hs.fix x (hP x hxm))
    · exact Or.inr (List.formPerm_apply_of_notMem hxm)

omit [DecidableEq V] in
private theorem isArcPerm_mul {σ τ : Perm V} (hd : σ.Disjoint τ)
    (hσ : IsArcPerm G σ) (hτ : IsArcPerm G τ) : IsArcPerm G (σ * τ) := by
  intro x hx
  rcases Equiv.Perm.disjoint_iff_eq_or_eq.mp hd x with hσx | hτx
  · have heq : (σ * τ) x = τ x := by
      rw [hd.commute.eq]
      simp [hσx]
    rw [heq] at hx ⊢
    exact hτ x hx
  · have heq : (σ * τ) x = σ x := by
      simp [hτx]
    rw [heq] at hx ⊢
    exact hσ x hx

private theorem support_mul_of_disjoint [Fintype V] {σ τ : Perm V}
    (hd : σ.Disjoint τ) : (σ * τ).support = σ.support ∪ τ.support := by
  ext x
  rw [Equiv.Perm.mem_support, Finset.mem_union, Equiv.Perm.mem_support,
    Equiv.Perm.mem_support]
  by_cases hσx : σ x = x
  · have heq : (σ * τ) x = τ x := by
      rw [hd.commute.eq]
      simp [hσx]
    simp [hσx, heq]
  · have hτx : τ x = x := by
      exact (Equiv.Perm.disjoint_iff_eq_or_eq.mp hd x).resolve_left hσx
    have heq : (σ * τ) x = σ x := by simp [hτx]
    simp [hσx, hτx, heq]

section detach

variable {w : V} {j : ℕ}

/-- Detaching the suffix starting at position `j` requires an arc from the end `w` back to the
vertex at position `j`. -/
theorem detach_valid (_hG : G.IsOriented) (hs : s.Valid G) (hw : s.path.getLast? = some w)
    (hj0 : 1 ≤ j) (hj : j < s.path.length) (hwj : G.Adj w s.path[j]) :
    (s.detach j).Valid G := by
  refine ⟨hs.isPath.take hj0, ?_, ?_⟩
  · have hdrop : G.IsDirectedPath (s.path.drop j) := hs.isPath.drop hj
    have hlast := drop_getLast_eq (s := s) hw hj
    have hhead := drop_head_eq (s := s) hj
    have hform : IsArcPerm G (s.path.drop j).formPerm :=
      isArcPerm_formPerm_of_cycle hdrop hlast (by
        intro r hr
        have heq : r = s.path[j] := Option.some.inj (hr.symm.trans hhead)
        simpa [heq] using hwj)
    exact isArcPerm_mul
      (disjoint_formPerm_of_fix hs (fun x hx => List.mem_of_mem_drop hx)) hs.arc hform
  · intro x hx
    have hdis : (s.path.take j).Disjoint (s.path.drop j) :=
      List.disjoint_take_drop hs.isPath.nodup (Nat.le_refl j)
    have hxd : x ∉ s.path.drop j := by
      intro hdrop
      exact (List.disjoint_iff_ne.mp hdis x hx x hdrop rfl)
    simp [detach, List.formPerm_apply_of_notMem hxd,
      hs.fix x (List.mem_of_mem_take hx)]

section detach_supp
variable [Fintype V]

theorem detach_supp (hG : G.IsOriented) (hs : s.Valid G) (hw : s.path.getLast? = some w)
    (hj : j < s.path.length) (hwj : G.Adj w s.path[j]) : (s.detach j).supp = s.supp := by
  have hdropnodup : (s.path.drop j).Nodup :=
    hs.isPath.nodup.sublist (List.drop_sublist j s.path)
  have hdrop_support :
      (s.path.drop j).formPerm.support = (s.path.drop j).toFinset := by
    exact List.support_formPerm_of_nodup _ hdropnodup
      (drop_not_singleton hG hw hj hwj)
  have hdisj : s.cyc.Disjoint (s.path.drop j).formPerm :=
    disjoint_formPerm_of_fix hs (fun x hx => List.mem_of_mem_drop hx)
  change (s.path.take j).toFinset ∪
      (s.cyc * (s.path.drop j).formPerm).support =
    s.path.toFinset ∪ s.cyc.support
  rw [support_mul_of_disjoint hdisj, hdrop_support]
  have hsplit : s.path.toFinset =
      (s.path.take j).toFinset ∪ (s.path.drop j).toFinset := by
    rw [← List.toFinset_append, List.take_append_drop]
  calc
    (s.path.take j).toFinset ∪
        (s.cyc.support ∪ (s.path.drop j).toFinset) =
        ((s.path.take j).toFinset ∪ (s.path.drop j).toFinset) ∪
          s.cyc.support := by ac_rfl
    _ = s.path.toFinset ∪ s.cyc.support := by rw [← hsplit]

end detach_supp

theorem detach_head (hj0 : 1 ≤ j) : (s.detach j).path.head? = s.path.head? := by
  simp [detach, List.head?_eq_getElem?, show 0 < j by omega]

theorem detach_getLast (hj0 : 1 ≤ j) (hj : j ≤ s.path.length) :
    (s.detach j).path.getLast? = s.path[j - 1]? := by
  change (s.path.take j).getLast? = s.path[j - 1]?
  rw [List.getLast?_eq_getElem?, List.getElem?_take, List.length_take,
    Nat.min_eq_left hj]
  simp [show j - 1 < j by omega]

theorem detach_length (hj : j ≤ s.path.length) : (s.detach j).path.length = j := by
  change (s.path.take j).length = j
  rw [List.length_take, Nat.min_eq_left hj]

section detach_cycleOf
variable [Fintype V]

theorem detach_cycleOf_of_mem (hG : G.IsOriented) (hs : s.Valid G)
    (hw : s.path.getLast? = some w) (hj : j < s.path.length) (hwj : G.Adj w s.path[j]) {x : V}
    (hx : x ∈ s.path.drop j) : #((s.detach j).cyc.cycleOf x).support = s.path.length - j := by
  have hdropnodup : (s.path.drop j).Nodup :=
    hs.isPath.nodup.sublist (List.drop_sublist j s.path)
  have hdrop_support :
      (s.path.drop j).formPerm.support = (s.path.drop j).toFinset :=
    List.support_formPerm_of_nodup _ hdropnodup
      (drop_not_singleton hG hw hj hwj)
  have hdisj : s.cyc.Disjoint (s.path.drop j).formPerm :=
    disjoint_formPerm_of_fix hs (fun y hy => List.mem_of_mem_drop hy)
  have hlen2 : 2 ≤ (s.path.drop j).length := by
    by_contra hn
    have hle : (s.path.drop j).length ≤ 1 := by omega
    have hpos : 0 < (s.path.drop j).length := by
      rw [List.length_drop]
      omega
    have hne1 : (s.path.drop j).length ≠ 1 := by
      intro hlen
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen
      exact drop_not_singleton hG hw hj hwj y hy
    omega
  have hmove : (s.path.drop j).formPerm x ≠ x := by
    intro hfix
    have hle := (List.formPerm_apply_mem_eq_self_iff _ hdropnodup x hx).mp hfix
    omega
  have hcyc :
      (s.detach j).cyc.cycleOf x = (s.path.drop j).formPerm := by
    change (s.cyc * (s.path.drop j).formPerm).cycleOf x =
      (s.path.drop j).formPerm
    rw [hdisj.cycleOf_mul_distrib]
    have hfix : s.cyc x = x := hs.fix x (List.mem_of_mem_drop hx)
    rw [(Equiv.Perm.cycleOf_eq_one_iff s.cyc).mpr hfix, one_mul,
      (List.isCycle_formPerm hdropnodup hlen2).cycleOf_eq hmove]
  calc
    #((s.detach j).cyc.cycleOf x).support =
        #(s.path.drop j).formPerm.support := by rw [hcyc]
    _ = #(s.path.drop j).toFinset := by rw [hdrop_support]
    _ = (s.path.drop j).length := by
      rw [List.card_toFinset, List.dedup_eq_self.mpr hdropnodup]
    _ = s.path.length - j := List.length_drop

end detach_cycleOf

section detach_cycleOf_of_cyc

open Classical in
theorem detach_cycleOf_of_cyc (hs : s.Valid G) {x : V} (hx : s.cyc x ≠ x) :
    (s.detach j).cyc.cycleOf x = s.cyc.cycleOf x := by
  have hxpath : x ∉ s.path := by
    intro hxpath
    exact hx (hs.fix x hxpath)
  have hxdrop : x ∉ s.path.drop j := by
    intro hx'
    exact hxpath (List.mem_of_mem_drop hx')
  have hdisj : s.cyc.Disjoint (s.path.drop j).formPerm :=
    disjoint_formPerm_of_fix hs (fun y hy => List.mem_of_mem_drop hy)
  have hfix : (s.path.drop j).formPerm x = x :=
    List.formPerm_apply_of_notMem hxdrop
  change (s.cyc * (s.path.drop j).formPerm).cycleOf x = s.cyc.cycleOf x
  exact Equiv.Perm.cycleOf_mul_of_apply_right_eq_self hdisj.commute x hfix

end detach_cycleOf_of_cyc

section detach_long
variable [Fintype V]

/-- Detaching a suffix of order greater than `a` keeps all cycles long. -/
theorem detach_longCycles (hG : G.IsOriented) (hs : s.Valid G) (hw : s.path.getLast? = some w)
    (hj : j < s.path.length) (hwj : G.Adj w s.path[j]) {a : ℕ} (ha : a < s.path.length - j)
    (h : LongCycles a s.cyc) : LongCycles a (s.detach j).cyc := by
  have hdrop : G.IsDirectedPath (s.path.drop j) := hs.isPath.drop hj
  have hlast := drop_getLast_eq (s := s) hw hj
  have hform : LongCycles a (s.path.drop j).formPerm :=
    longCycles_formPerm_of_cycle hG hdrop hlast (by
      intro r hr
      have heq : r = s.path[j] := Option.some.inj (hr.symm.trans (drop_head_eq hj))
      simpa [heq] using hwj) (by simpa using ha)
  have hdisj : s.cyc.Disjoint (s.path.drop j).formPerm :=
    disjoint_formPerm_of_fix hs (fun x hx => List.mem_of_mem_drop hx)
  change LongCycles a (s.cyc * (s.path.drop j).formPerm)
  exact LongCycles.mul hdisj h hform

end detach_long

/-- Detaching changes the assignment only at the old end `w` (which now points to the vertex at
position `j`) and at the vertex at position `j - 1` (which becomes the new end). -/
theorem detach_asg (hG : G.IsOriented) (hs : s.Valid G) (hw : s.path.getLast? = some w)
    (hj0 : 1 ≤ j) (hj : j < s.path.length) (hwj : G.Adj w s.path[j]) (x : V) :
    (s.detach j).asg x =
      if x = w then some s.path[j] else if x = s.path[j - 1] then none else s.asg x := by
  have hdrop : G.IsDirectedPath (s.path.drop j) := hs.isPath.drop hj
  have hdropnodup : (s.path.drop j).Nodup :=
    hs.isPath.nodup.sublist (List.drop_sublist j s.path)
  have htakenodup : (s.path.take j).Nodup :=
    hs.isPath.nodup.sublist (List.take_sublist j s.path)
  have hdisj : (s.path.take j).Disjoint (s.path.drop j) :=
    List.disjoint_take_drop hs.isPath.nodup (Nat.le_refl j)
  have hlastdrop := drop_getLast_eq (s := s) hw hj
  have hlasttake : (s.path.take j).getLast? = some s.path[j - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_take, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
    simp [show j - 1 < j by omega]
  have hwpath : w ∈ s.path := by
    have hpne : s.path ≠ [] := List.length_pos_iff.mp hs.isPath.length_pos
    have hlast : s.path.getLast hpne = w :=
      Option.some.inj ((List.getLast?_eq_some_getLast hpne).symm.trans hw)
    simpa [hlast] using List.getLast_mem hpne
  have hprevw : s.path[j - 1] ≠ w :=
    getElem_ne_last hs.isPath.nodup hw (by omega)
  have hpathjw : s.path[j] ≠ w := by
    intro hEq
    exact hG.isLoopless w (by simpa [hEq] using hwj)
  have hwdrop : w ∈ s.path.drop j := by
    rw [List.getLast?_eq_some_iff] at hlastdrop
    rcases hlastdrop with ⟨ys, hys⟩
    rw [hys]
    simp
  have hdropne : s.path.drop j ≠ [] := List.ne_nil_of_mem hwdrop
  have hlastdrop' : (s.path.drop j).getLast hdropne = w :=
    Option.some.inj ((List.getLast?_eq_some_getLast hdropne).symm.trans
      (drop_getLast_eq (s := s) hw hj))
  have hheadval : (s.path.drop j).head hdropne = s.path[j] := by
    have hh := drop_head_eq (s := s) hj
    rw [List.head?_eq_some_head hdropne] at hh
    exact Option.some.inj hh
  have hformw : (s.path.drop j).formPerm w = s.path[j] := by
    calc
      (s.path.drop j).formPerm w =
          (s.path.drop j).next w hwdrop :=
        List.formPerm_apply_mem_eq_next hdropnodup w hwdrop
      _ = (s.path.drop j).head hdropne := by
        simpa [hlastdrop'] using
          List.next_getLast_eq_head (s.path.drop j) hdropne hdropnodup
      _ = s.path[j] := hheadval
  have hprevmem : s.path[j - 1] ∈ s.path.take j := by
    have hi : j - 1 < (s.path.take j).length := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
      omega
    simpa only [List.getElem_take] using List.getElem_mem hi
  by_cases hxw : x = w
  · subst x
    have hcycj : s.cyc s.path[j] = s.path[j] :=
      hs.fix _ (List.getElem_mem hj)
    simp [Sys.asg, detach, hcycj, hformw, hpathjw]
  by_cases hxp : x = s.path[j - 1]
  · subst x
    have hcycp : s.cyc s.path[j - 1] = s.path[j - 1] :=
      hs.fix _ (List.mem_of_mem_take hprevmem)
    have hnotdrop : s.path[j - 1] ∉ s.path.drop j := by
      intro hmem
      exact (List.disjoint_iff_ne.mp hdisj _ hprevmem _ hmem rfl)
    have hformfix : (s.path.drop j).formPerm s.path[j - 1] =
        s.path[j - 1] := List.formPerm_apply_of_notMem hnotdrop
    have hnxt : nxt (s.path.take j) s.path[j - 1] = none :=
      (nxt_eq_none_iff htakenodup).mpr (Or.inr hlasttake)
    simp [Sys.asg, detach, hcycp, hformfix, hnxt, hprevw]
  by_cases hxt : x ∈ s.path.take j
  · have hxpath : x ∈ s.path := List.mem_of_mem_take hxt
    have hcycfix : s.cyc x = x := hs.fix x hxpath
    have hnotdrop : x ∉ s.path.drop j := by
      intro hmem
      exact (List.disjoint_iff_ne.mp hdisj _ hxt _ hmem rfl)
    have hformfix : (s.path.drop j).formPerm x = x :=
      List.formPerm_apply_of_notMem hnotdrop
    have hnxt : nxt (s.path.take j) x = nxt s.path x :=
      nxt_take_eq_nxt hs.isPath.nodup hxt hxp hlasttake
    simp [Sys.asg, detach, hcycfix, hformfix, hnxt, hxw, hxp]
  by_cases hxd : x ∈ s.path.drop j
  · have hxpath : x ∈ s.path := List.mem_of_mem_drop hxd
    have hcycfix : s.cyc x = x := hs.fix x hxpath
    have hformmem : (s.path.drop j).formPerm x ∈ s.path :=
      List.mem_of_mem_drop (List.formPerm_apply_mem_of_mem hxd)
    have hcycform : s.cyc ((s.path.drop j).formPerm x) =
        (s.path.drop j).formPerm x := hs.fix _ hformmem
    have hformopt : nxt (s.path.drop j) x =
        some ((s.path.drop j).formPerm x) := by
      rw [nxt_eq_some_next hdropnodup hlastdrop hxd hxw]
      congr 1
      exact (List.formPerm_apply_mem_eq_next hdropnodup x hxd).symm
    have hlen2 : 2 ≤ (s.path.drop j).length :=
      closed_path_two_le_length hG hdrop hlastdrop (by
        intro r hr
        have heq : r = s.path[j] :=
          Option.some.inj (hr.symm.trans (drop_head_eq (s := s) hj))
        simpa [heq] using hwj)
    have hformne : (s.path.drop j).formPerm x ≠ x :=
      (List.formPerm_apply_mem_ne_self_iff _ hdropnodup x hxd).mpr hlen2
    have hnxt : nxt (s.path.drop j) x = nxt s.path x :=
      nxt_drop_eq_nxt hs.isPath.nodup hw hj hxd hxw
    have holdnxt : nxt s.path x = some ((s.path.drop j).formPerm x) :=
      hnxt.symm.trans hformopt
    simp [Sys.asg, detach, hcycfix, hcycform, hformne, holdnxt, hxw, hxp]
  · have hxpath : x ∉ s.path := by
      intro hmem
      have hmem' : x ∈ s.path.take j ++ s.path.drop j := by
        rw [List.take_append_drop]
        exact hmem
      rcases List.mem_append.mp hmem' with hmem' | hmem'
      · exact hxt hmem'
      · exact hxd hmem'
    have hnottake : x ∉ s.path.take j := by
      intro hmem
      exact hxt hmem
    have hnotdrop : x ∉ s.path.drop j := by
      intro hmem
      exact hxd hmem
    have hformfix : (s.path.drop j).formPerm x = x :=
      List.formPerm_apply_of_notMem hnotdrop
    have hnxtpath : nxt s.path x = none :=
      (nxt_eq_none_iff hs.isPath.nodup).mpr (Or.inl hxpath)
    have hntxtake : nxt (s.path.take j) x = none :=
      (nxt_eq_none_iff htakenodup).mpr (Or.inl hnottake)
    by_cases hcyc : s.cyc x = x
    · simp [Sys.asg, detach, hcyc, hformfix, hnxtpath, hntxtake, hxw, hxp]
    · simp [Sys.asg, detach, hcyc, hformfix, hxw, hxp]

end detach

section extend

variable {w u : V}
variable [Fintype V]

theorem extend_valid (hs : s.Valid G) (hw : s.path.getLast? = some w) (hu : u ∉ s.supp)
    (hwu : G.Adj w u) : (s.extend u).Valid G := by
  have hpne : s.path ≠ [] := List.length_pos_iff.mp hs.isPath.length_pos
  have huPath : G.IsDirectedPath [u] := by
    simp [Digraph.isDirectedPath_iff]
  have hdisj : s.path.Disjoint [u] := by
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy hxy
    have hyu : y = u := by simpa using hy
    subst y
    subst x
    exact hu (mem_union_left _ (List.mem_toFinset.mpr hx))
  have hlast : s.path.getLast hpne = w :=
    Option.some.inj ((List.getLast?_eq_some_getLast hpne).symm.trans hw)
  have hpath : G.IsDirectedPath (s.path ++ [u]) := by
    rw [isDirectedPath_append hpne (by simp)]
    refine ⟨hs.isPath, huPath, hdisj, ?_⟩
    simpa [hlast] using hwu
  refine ⟨hpath, hs.arc, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hs.fix x hx
  · have hxu : x = u := by simpa using hx
    subst x
    by_contra hne
    apply hu
    exact mem_union_right _ (Equiv.Perm.mem_support.mpr hne)

theorem extend_supp : (s.extend u).supp = insert u s.supp := by
  simp [extend, Sys.supp, List.toFinset_append]

end extend

section closePerm

variable {w : V}

theorem closePerm_isArcPerm (_hG : G.IsOriented) (hs : s.Valid G)
    (hw : s.path.getLast? = some w) (hr : ∀ r, s.path.head? = some r → G.Adj w r) :
    IsArcPerm G s.closePerm := by
  have hform : IsArcPerm G s.path.formPerm :=
    isArcPerm_formPerm_of_cycle hs.isPath hw hr
  have hdisj : s.cyc.Disjoint s.path.formPerm :=
    disjoint_formPerm_of_fix hs (fun x hx => hx)
  change IsArcPerm G (s.cyc * s.path.formPerm)
  exact isArcPerm_mul hdisj hs.arc hform

section closePerm_support
variable [Fintype V]

theorem closePerm_support (hG : G.IsOriented) (hs : s.Valid G)
    (hw : s.path.getLast? = some w) (hr : ∀ r, s.path.head? = some r → G.Adj w r) :
    s.closePerm.support = s.supp := by
  have hform : s.path.formPerm.support = s.path.toFinset :=
    List.support_formPerm_of_nodup s.path hs.isPath.nodup
      (closed_path_not_singleton hG hw hr)
  have hdisj : s.cyc.Disjoint s.path.formPerm :=
    disjoint_formPerm_of_fix hs (fun x hx => hx)
  change (s.cyc * s.path.formPerm).support =
    s.path.toFinset ∪ s.cyc.support
  rw [support_mul_of_disjoint hdisj, hform]
  ac_rfl

/-- Closing a path of order greater than `a` in a legal system gives long cycles only. -/
theorem closePerm_longCycles (hG : G.IsOriented) (hs : s.Valid G)
    (hw : s.path.getLast? = some w) (hr : ∀ r, s.path.head? = some r → G.Adj w r) {a : ℕ}
    (ha : a < s.path.length) (h : LongCycles a s.cyc) : LongCycles a s.closePerm := by
  have hform : LongCycles a s.path.formPerm :=
    longCycles_formPerm_of_cycle hG hs.isPath hw hr ha
  have hdisj : s.cyc.Disjoint s.path.formPerm :=
    disjoint_formPerm_of_fix hs (fun x hx => hx)
  change LongCycles a (s.cyc * s.path.formPerm)
  exact LongCycles.mul hdisj h hform

end closePerm_support

end closePerm

end Sys

end Papers.arxiv_2612_09406
