module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), provided
without warranties. Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.Endpoints
public import Papers.arxiv_2612_09406.Connector
public import Papers.arxiv_2612_09406.Setting

/-!
# Auxiliary proof of the Section 3 large-system lemma
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Digraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma singleton_valid (x : V) : (⟨[x], 1⟩ : Sys V).Valid G := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Digraph.isDirectedPath_iff]
  · intro y hy
    simp at hy
  · simp

omit [DecidableRel G.Adj] in
private lemma valid_supp_nonempty {s : Sys V} (hs : s.Valid G) :
    s.supp.Nonempty := by
  have hp : s.path ≠ [] := (Digraph.isDirectedPath_iff.mp hs.isPath).1
  cases h : s.path with
  | nil => simp_all
  | cons x xs =>
      refine ⟨x, ?_⟩
      simp [Sys.supp, h]

private lemma max_support
    (hS : Setting G d) :
    ∃ W : Finset V, (∃ s : Sys V, s.Valid G ∧ s.supp = W) ∧
      ∀ Z : Finset V, (∃ s : Sys V, s.Valid G ∧ s.supp = Z) → #Z ≤ #W := by
  classical
  let C : Finset (Finset V) :=
    Finset.univ.filter
      (fun Z : Finset V => ∃ s : Sys V, s.Valid G ∧ s.supp = Z)
  rcases hS.nonempty with ⟨x⟩
  have hC : C.Nonempty := by
    refine ⟨{x}, ?_⟩
    simp only [C, mem_filter, mem_univ, true_and]
    exact ⟨⟨[x], 1⟩, singleton_valid x, by simp [Sys.supp]⟩
  let D : Finset ℕ := C.image card
  have hD : D.Nonempty := hC.image _
  let m := D.max' hD
  have hm : m ∈ D := D.max'_mem hD
  rcases mem_image.mp hm with ⟨W, hW, hWcard⟩
  refine ⟨W, ?_, ?_⟩
  · simpa only [C, mem_filter, mem_univ, true_and] using hW
  · intro Z hZ
    have hZC : Z ∈ C := by
      simpa only [C, mem_filter, mem_univ, true_and] using hZ
    have hZm : #Z ∈ D := Finset.mem_image.2 ⟨Z, hZC, rfl⟩
    have hle : #Z ≤ m := D.le_max' (#Z) hZm
    exact hle.trans_eq hWcard.symm

omit [DecidableRel G.Adj] in
private lemma all_heads_in_max
    {W : Finset V}
    (hmax : ∀ Z : Finset V, (∃ s : Sys V, s.Valid G ∧ s.supp = Z) →
      #Z ≤ #W)
    {s : Sys V} (hs : s.Valid G) (hsW : s.supp = W) {w : V}
    (hw : s.path.getLast? = some w) {y : V} (hwy : G.Adj w y) : y ∈ W := by
  by_contra hy
  have hy' : y ∉ s.supp := by simpa [hsW] using hy
  have he := Sys.extend_valid hs hw hy' hwy
  have heq : (s.extend y).supp = insert y W := by
    rw [Sys.extend_supp, hsW]
  have hcard : #(insert y W) ≤ #W := by
    apply hmax
    exact ⟨s.extend y, he, heq⟩
  have hymem : y ∉ W := hy
  rw [card_insert_of_notMem hymem] at hcard
  omega

private lemma no_cycle_cover_max
    (hS : Setting G d) {W : Finset V}
    (hmax : ∀ Z : Finset V, (∃ s : Sys V, s.Valid G ∧ s.supp = Z) →
      #Z ≤ #W)
    (hW : W.Nonempty) (hWcard : #W ≤ 2 * d) :
    ∀ τ : Perm V, IsArcPerm G τ → τ.support = W → False := by
  intro τ hτ hτW
  have hdeg : ∀ x ∈ W, d ≤ #(W.filter (G.Adj x)) := by
    intro x hx
    have hmov : τ x ≠ x := by
      rw [← Equiv.Perm.mem_support, hτW]
      exact hx
    have hnext : τ (τ x) ≠ τ x := by
      intro heq
      apply hmov
      exact τ.injective heq
    let t : Sys V := Sys.ofCycle τ (τ x)
    have ht : t.Valid G := Sys.ofCycle_valid hτ hnext
    have htW : t.supp = W := by
      rw [Sys.ofCycle_supp hnext, hτW]
    have htlast : t.path.getLast? = some x := by
      simpa using (Sys.ofCycle_getLast hnext)
    have hsub : univ.filter (G.Adj x) ⊆ W.filter (G.Adj x) := by
      intro y hy
      have hyAdj : G.Adj x y := (mem_filter.mp hy).2
      refine mem_filter.2 ⟨?_, hyAdj⟩
      exact all_heads_in_max hmax ht htW htlast hyAdj
    exact (hS.deg x).trans (card_le_card hsub)
  have hlarge := two_mul_add_one_le_card hS.oriented hW hdeg
  omega

omit [DecidableRel G.Adj] in
private lemma asg_source_mem_supp {s : Sys V} (hs : s.Valid G)
    {v y : V} (h : s.asg v = some y) : v ∈ s.supp := by
  rcases hs.asg_eq_some_iff.mp h with hcyc | hpath
  · simp only [Sys.supp, mem_union, Equiv.Perm.mem_support]
    exact Or.inr hcyc.1
  · have hv : v ∈ s.path := by
      exact hpath.sublist.mem (by simp)
    exact mem_union_left _ (List.mem_toFinset.mpr hv)

theorem support_exists_big_system (hS : Setting G d) :
    ∃ s : Sys V, s.Valid G ∧ 2 * d < #s.supp := by
  classical
  by_contra hno
  have hle : ∀ s : Sys V, s.Valid G → #s.supp ≤ 2 * d := by
    intro s hs
    by_contra h
    exact hno ⟨s, hs, by omega⟩
  obtain ⟨W, hWmem, hWmax⟩ := max_support hS
  obtain ⟨s₀, hs₀, hs₀W⟩ := hWmem
  have hWnonempty : W.Nonempty := by
    rw [← hs₀W]
    exact valid_supp_nonempty hs₀
  have hWcard : #W ≤ 2 * d := by
    rw [← hs₀W]
    exact hle s₀ hs₀
  have hnocover := no_cycle_cover_max hS hWmax hWnonempty hWcard
  have hp₀ : s₀.path ≠ [] := (Digraph.isDirectedPath_iff.mp hs₀.isPath).1
  let r₀ : V := s₀.path.getLast hp₀
  let Fam : Set (Sys V) :=
    {s | s.Valid G ∧ s.supp = W ∧ s.path.head? = s₀.path.head?}
  let fe : Sys V → V := fun s => s.path.getLast?.getD r₀
  let asg : Sys V → V → Option V := fun s => s.asg
  have hc₀ : s₀ ∈ Fam := by
    exact ⟨hs₀, hs₀W, rfl⟩
  have hfe_spec : ∀ {s : Sys V}, s ∈ Fam → ∀ w,
      fe s = w ↔ s.path.getLast? = some w := by
    intro s hs w
    have hps : s.path ≠ [] := (Digraph.isDirectedPath_iff.mp hs.1.isPath).1
    have hlast : s.path.getLast? = some (s.path.getLast hps) :=
      List.getLast?_eq_some_getLast hps
    simp [fe, hlast]
  have hfe₀ : fe s₀ ∈ W := by
    have hlast : s₀.path.getLast? = some (s₀.path.getLast hp₀) :=
      List.getLast?_eq_some_getLast hp₀
    have hmem : s₀.path.getLast hp₀ ∈ s₀.path := by
      exact List.getLast_mem hp₀
    have hfe0eq : fe s₀ = s₀.path.getLast hp₀ :=
      (hfe_spec hc₀ _).mpr hlast
    rw [hfe0eq]
    rw [← hs₀W]
    exact mem_union_left _ (List.mem_toFinset.mpr hmem)
  let R : Finset V := endR asg fe Fam W s₀
  let Q : Finset V := endQ asg fe Fam W s₀
  have hRsub : R ⊆ W := by
    intro x hx
    exact endR_subset (asg := asg) (fe := fe) (Fam := Fam) (El := W)
      (c₀ := s₀) hx
  have hRnonempty : R.Nonempty := by
    exact ⟨fe s₀, fe_mem_endR hc₀ hfe₀⟩
  have hinj : ∀ c ∈ Fam, ∀ x x' y, asg c x = some y →
      asg c x' = some y → x = x' := by
    intro c hc x x' y hx hx'
    have hc' : c.Valid G ∧ c.supp = W ∧ c.path.head? = s₀.path.head? := by
      simpa [Fam] using hc
    exact hc'.1.asg_inj hx hx'
  have himg : ∀ c ∈ Fam, ∀ y, (∃ x, asg c x = some y) ↔
      (∃ x, asg s₀ x = some y) := by
    intro c hc y
    have hc' : c.Valid G ∧ c.supp = W ∧ c.path.head? = s₀.path.head? := by
      simpa [Fam] using hc
    rw [hc'.1.exists_asg_eq_some_iff, hs₀.exists_asg_eq_some_iff]
    simp [hc'.2.1, hc'.2.2, hs₀W]
  have hQsub : Q ⊆ W := by
    intro y hy
    rcases (mem_filter.mp hy).2 with ⟨x, hx, hxy⟩
    have hy' := (hs₀.exists_asg_eq_some_iff).mp ⟨x, hxy⟩
    simpa [hs₀W] using hy'.1
  have hnoextra : ∀ w ∈ R, ∀ y, y ∈ W → y ∉ Q →
      ¬G.Adj w y := by
    intro w hw y hyW hyQ hwy
    obtain ⟨c, hc⟩ := exists_isWitness (asg := asg) (fe := fe) (Fam := Fam)
      (El := W) (c₀ := s₀) hc₀ hfe₀ hw
    have hcfam : c.Valid G ∧ c.supp = W ∧ c.path.head? = s₀.path.head? := by
      simpa [Fam] using hc.1
    have hcvalid : c.Valid G := hcfam.1
    have hcw : c.path.getLast? = some w := (hfe_spec hc.1 w).mp hc.2.1
    have hyhead : c.path.head? ≠ some y := by
      intro hyhead
      have hheadadj : ∀ r, c.path.head? = some r → G.Adj w r := by
        intro r hr
        have hry : r = y := Option.some.inj (hr.symm.trans hyhead)
        exact hry ▸ hwy
      have hclose : IsArcPerm G c.closePerm :=
        Sys.closePerm_isArcPerm (s := c) (w := w) hS.oriented hcvalid hcw hheadadj
      have hsupp : c.closePerm.support = W := by
        rw [Sys.closePerm_support hS.oriented hcvalid hcw hheadadj]
        exact hcfam.2.1
      exact hnocover c.closePerm hclose hsupp
    obtain ⟨v, hv⟩ := (hcvalid.exists_asg_eq_some_iff).mpr
      ⟨by simpa [hcfam.2.1] using hyW, hyhead⟩
    have hvW : v ∈ W := by
      rw [← hcfam.2.1]
      exact asg_source_mem_supp hcvalid hv
    have hvR : v ∉ R := by
      intro hvR
      have hyQ' : y ∈ Q := by
        exact mem_endQ_of_witness hinj himg hc₀ hc hvR hv
      exact hyQ hyQ'
    rcases hcvalid.asg_eq_some_iff.mp hv with hcyc | hpath
    · have hycyc : c.cyc y ≠ y := by
        intro hfix
        have hvy : v = y := c.cyc.injective (hcyc.2.trans hfix.symm)
        exact hcyc.1 (hcyc.2.trans hvy.symm)
      have hinv : c.cyc⁻¹ y = v := by
        have h := congrArg (fun z => c.cyc⁻¹ z) hcyc.2
        simpa using h.symm
      let c' := c.appendCycle y
      have hc'valid : c'.Valid G :=
        Sys.appendCycle_valid hcvalid hcw hycyc hwy
      have hc'supp : c'.supp = W := by
        rw [show c' = c.appendCycle y from rfl, Sys.appendCycle_supp hcvalid hycyc,
          hcfam.2.1]
      have hc'head : c'.path.head? = s₀.path.head? := by
        rw [show c' = c.appendCycle y from rfl, Sys.appendCycle_head hcvalid,
          hcfam.2.2]
      have hc'Fam : c' ∈ Fam := ⟨hc'valid, hc'supp, hc'head⟩
      have hc'v : fe c' = v := by
        apply (hfe_spec hc'Fam v).mpr
        rw [show c' = c.appendCycle y from rfl, Sys.appendCycle_getLast hycyc,
          hinv]
      have hagree : ∀ z, z ≠ w → z ≠ v → asg c' z = asg c z := by
        intro z hzw hzv
        change (c.appendCycle y).asg z = c.asg z
        rw [Sys.appendCycle_asg hcvalid hcw hycyc]
        simp [hzw, hzv, hinv]
      have hvR' := mem_endR_of_switch (asg := asg) (fe := fe) (Fam := Fam)
        (El := W) (c₀ := s₀) hc₀ hfe₀ hc hw hc'Fam hvW hc'v hagree
      exact hvR hvR'
    · obtain ⟨j, hjlen, hjget⟩ := List.infix_iff_getElem?.mp hpath
      let k := j + 1
      have hk0 : 1 ≤ k := by
        dsimp [k]
        omega
      have hk : k < c.path.length := by
        dsimp [k]
        have hjlen' : 2 + j ≤ c.path.length := by
          simpa using hjlen
        omega
      have hjy : c.path[k]? = some y := by
        have h := hjget 1 (by simp)
        simpa [k, Nat.add_comm] using h
      have hjv : c.path[k - 1]? = some v := by
        have h := hjget 0 (by simp)
        simpa [k, Nat.add_comm] using h
      have hvaly : c.path[k] = y := by
        rw [List.getElem?_eq_getElem hk] at hjy
        exact Option.some.inj hjy
      have hprevlt : k - 1 < c.path.length := by omega
      have hvalv : c.path[k - 1] = v := by
        rw [List.getElem?_eq_getElem hprevlt] at hjv
        exact Option.some.inj hjv
      let c' := c.detach k
      have hc'valid : c'.Valid G := by
        apply Sys.detach_valid hS.oriented hcvalid hcw hk0 hk
        simpa [hvaly] using hwy
      have hc'supp : c'.supp = W := by
        rw [show c' = c.detach k from rfl,
          Sys.detach_supp hS.oriented hcvalid hcw hk
            (by simpa [hvaly] using hwy), hcfam.2.1]
      have hc'head : c'.path.head? = s₀.path.head? := by
        rw [show c' = c.detach k from rfl, Sys.detach_head hk0, hcfam.2.2]
      have hc'Fam : c' ∈ Fam := ⟨hc'valid, hc'supp, hc'head⟩
      have hc'last : c'.path.getLast? = some v := by
        rw [show c' = c.detach k from rfl,
          Sys.detach_getLast hk0 (Nat.le_of_lt hk), hjv]
      have hc'v : fe c' = v := by
        apply (hfe_spec hc'Fam v).mpr
        exact hc'last
      have hagree : ∀ z, z ≠ w → z ≠ v → asg c' z = asg c z := by
        intro z hzw hzv
        change (c.detach k).asg z = c.asg z
        rw [Sys.detach_asg hS.oriented hcvalid hcw hk0 hk
          (by simpa [hvaly] using hwy)]
        simp [hzw, hzv, hvalv]
      have hvR' := mem_endR_of_switch (asg := asg) (fe := fe) (Fam := Fam)
        (El := W) (c₀ := s₀) hc₀ hfe₀ hc hw hc'Fam hvW hc'v hagree
      exact hvR hvR'
  have hdegW : ∀ w ∈ R, d ≤ #(W.filter (G.Adj w)) := by
    intro w hw
    obtain ⟨c, hc⟩ := exists_isWitness (asg := asg) (fe := fe) (Fam := Fam)
      (El := W) (c₀ := s₀) hc₀ hfe₀ hw
    have hcfam : c.Valid G ∧ c.supp = W ∧ c.path.head? = s₀.path.head? := by
      simpa [Fam] using hc.1
    have hcw : c.path.getLast? = some w := (hfe_spec hc.1 w).mp hc.2.1
    have hsub : univ.filter (G.Adj w) ⊆ W.filter (G.Adj w) := by
      intro y hy
      have hyadj : G.Adj w y := (mem_filter.mp hy).2
      have hyW := all_heads_in_max hWmax hcfam.1 hcfam.2.1 hcw hyadj
      exact mem_filter.mpr ⟨hyW, hyadj⟩
    exact (hS.deg w).trans (card_le_card hsub)
  have hblank : (R.filter (fun x => asg s₀ x = none)).Nonempty := by
    have hlast : s₀.path.getLast? = some (fe s₀) :=
      (hfe_spec hc₀ (fe s₀)).mp rfl
    have hfeR : fe s₀ ∈ R := fe_mem_endR hc₀ hfe₀
    refine ⟨fe s₀, mem_filter.mpr ⟨hfeR, ?_⟩⟩
    change s₀.asg (fe s₀) = none
    exact hs₀.asg_eq_none_iff.mpr (Or.inr hlast)
  have hcardR : #R = #(R.filter (fun x => asg s₀ x = none)) + #Q := by
    exact card_endR_eq hinj himg hc₀ (isWitness_ref hc₀)
  have hqR : #Q + 1 ≤ #R := by
    have hblankcard : 1 ≤ #(R.filter (fun x => asg s₀ x = none)) :=
      Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr hblank)
    omega
  let I : Finset V := R ∩ Q
  have hcardrel : #R + #Q = #(R ∪ Q) + #I := by
    dsimp [I]
    rw [Finset.card_union_add_card_inter]
  by_cases hI : #I = 0
  · have hdis : Disjoint R Q := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      have hxI : x ∈ I := by
        exact mem_inter.mpr ⟨hxR, hxQ⟩
      exact (Nat.ne_of_gt (card_pos.mpr ⟨x, hxI⟩)) hI
    have hunionW : R ∪ Q ⊆ W := union_subset hRsub hQsub
    have hcardunion : #(R ∪ Q) ≤ #W := card_le_card hunionW
    have hQdeg : d ≤ #Q := by
      obtain ⟨w, hw⟩ := hRnonempty
      have hdw := hdegW w hw
      have hsub : W.filter (G.Adj w) ⊆ Q := by
        intro y hy
        have hyW := (mem_filter.mp hy).1
        have hyadj := (mem_filter.mp hy).2
        by_contra hyQ
        exact hnoextra w hw y hyW hyQ hyadj
      exact hdw.trans (card_le_card hsub)
    exfalso
    omega
  · have hIpos : 0 < #I := Nat.pos_of_ne_zero hI
    have hdegI : ∀ w ∈ I, d ≤ #(W.filter (G.Adj w)) := by
      intro w hw
      exact hdegW w (inter_subset_left hw)
    have hzero : ∀ w ∈ I, (W \ Q).filter (G.Adj w) = ∅ := by
      intro w hw
      ext y
      constructor
      · intro hy
        rcases mem_filter.mp hy with ⟨hyWQ, hwy⟩
        exact (hnoextra w (inter_subset_left hw) y (mem_sdiff.mp hyWQ).1
          (mem_sdiff.mp hyWQ).2 hwy).elim
      · intro hy
        simp at hy
    have hsum := sum_extra_heads (G := G) hS.oriented
      (I := I) (Q := Q) (W := W) (d := d) (inter_subset_right) hQsub hdegI
    have hsumzero :
        ∑ w ∈ I, #((W \ Q).filter (G.Adj w)) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [hzero w hw, card_empty]
    have hsum' : #I * (2 * d + #I + 1) ≤ #I * (2 * #Q) := by
      calc
        #I * (2 * d + #I + 1) ≤
            2 * ∑ w ∈ I, #((W \ Q).filter (G.Adj w)) + 2 * #I * #Q := hsum
        _ = #I * (2 * #Q) := by
          rw [hsumzero]
          ring
    have hcancel : 2 * d + #I + 1 ≤ 2 * #Q := by
      apply Nat.le_of_mul_le_mul_left hsum'
      exact hIpos
    have hunionW : R ∪ Q ⊆ W := union_subset hRsub hQsub
    have hcardunion : #(R ∪ Q) ≤ #W := card_le_card hunionW
    exfalso
    omega

end Papers.arxiv_2612_09406
