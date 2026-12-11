module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2612_09406.LocalB2

/-!
# Two paths with a common attainable end (Lemma 6.1)

Lemma `local` of `arXiv:2612.09406v1` (Section 6), stated for a vertex set `U` of an oriented
graph `G` (the paper's `V`). A legal system on `U` is a valid system `s` with `s.supp = U` and
`LongCycles a s.cyc`.

* `local_a`: no legal system on `U` starts in `A ∩ Y` (part (a)).
* `local_b`: no two-path configuration on `U` satisfies (i) or (ii) (part (b)). The two paths
  are `K` (pinned, ending at `v`) and `H` (free); their roots are `α ∈ A` and `β ∈ Y`; the
  remaining vertices of `U` are covered by the long cycles of `τ`; and `v` sends arcs to both
  roots. Case (i): `|K| > a`. Case (ii): `K` starts at `α` and has consecutive vertices `x, γ`
  with `γ ∈ Y` and `x → β`.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

/-- Lemma 6.1(a): no legal system on `U` starts in `A ∩ Y`. -/
theorem local_a (hG : G.IsOriented) {d a : ℕ} (ha : 3 ≤ a) {U A Y : Finset V} (hA : A ⊆ U)
    (hY : Y ⊆ U) (hU : #U + a + 1 ≤ 2 * d) (hdeg : CommonDeg G d a U A Y) {s : Sys V}
    (hs : s.Valid G) (hl : LongCycles a s.cyc) (hsU : s.supp = U) {r : V}
    (hr : s.path.head? = some r) (hrA : r ∈ A) (hrY : r ∈ Y) : False := by
  classical
  let last : Sys V → V := fun c => c.path.getLast?.getD r
  let Fam : Set (Sys V) := {c | c.Valid G ∧ LongCycles a c.cyc ∧ c.supp = U ∧
    c.path.head? = some r}
  have hsFam : s ∈ Fam := by
    have _hrU_A : r ∈ U := hA hrA
    have _hrU_Y : r ∈ U := hY hrY
    exact ⟨hs, hl, hsU, hr⟩
  have hlast : ∀ {c : Sys V}, c ∈ Fam → c.path.getLast? = some (last c) := by
    intro c hc
    have hne : c.path ≠ [] := hc.1.isPath.ne_nil
    change c.path.getLast? = some (c.path.getLast?.getD r)
    rw [List.getLast?_eq_getLast_of_ne_nil hne]
    rfl
  have hsLastMem : last s ∈ U := by
    have hne : s.path ≠ [] := hs.isPath.ne_nil
    have hmem : s.path.getLast hne ∈ s.path := List.getLast_mem hne
    have hmem' : s.path.getLast hne ∈ s.supp := by
      simp [Sys.supp, hmem]
    rw [hsU] at hmem'
    simpa [last, List.getLast?_eq_getLast_of_ne_nil hne] using hmem'
  let R : Finset V := endR (fun c : Sys V => c.asg) last Fam U s
  let Q : Finset V := endQ (fun c : Sys V => c.asg) last Fam U s
  let B : Finset V := R.filter (fun x => s.asg x = none)
  let I : Finset V := R ∩ Q
  let Z : Finset V := U \ (R ∪ Q)
  have hRqual : Qualifies (fun c : Sys V => c.asg) last Fam U s R := by
    apply endR_qualifies hsFam
    exact hsLastMem
  have hRsub : R ⊆ U := by
    exact endR_subset
  have hRmem : last s ∈ R := hRqual.2.1
  have hQsub : Q ⊆ U := by
    intro y hy
    have hy' : ∃ x ∈ R, s.asg x = some y := by
      simpa [Q, endQ] using (Finset.mem_filter.mp hy).2
    rcases hy' with ⟨x, hx, hxy⟩
    have himg := (Sys.Valid.exists_asg_eq_some_iff hs).mp ⟨x, hxy⟩
    simpa [hsU] using himg.1
  have hinj : ∀ c ∈ Fam, ∀ x x' y, c.asg x = some y → c.asg x' = some y → x = x' := by
    intro c hc x x' y hx hx'
    exact (hc.1).asg_inj hx hx'
  have himg : ∀ c ∈ Fam, ∀ y, (∃ x, c.asg x = some y) ↔
      (∃ x, s.asg x = some y) := by
    intro c hc y
    have hcv : c.Valid G := hc.1
    have hcs : c.supp = U := hc.2.2.1
    have hcr : c.path.head? = some r := hc.2.2.2
    rw [hcv.exists_asg_eq_some_iff, hs.exists_asg_eq_some_iff]
    simp [hcs, hsU, hcr, hr]
  have hws : IsWitness (fun c : Sys V => c.asg) last Fam U s s (last s) :=
    isWitness_ref hsFam
  have hcardR : R.card = B.card + Q.card := by
    simpa [B, R, Q] using
      (card_endR_eq hinj himg hsFam hws)
  have hcardU : U.card + I.card = 2 * Q.card + B.card + Z.card := by
    have hRQ : R ∪ Q ⊆ U := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hRsub hx
      · exact hQsub hx
    have hpart := Finset.card_sdiff_add_card U (R ∪ Q)
    have hpart' : Z.card + (R ∪ Q).card = U.card := by
      simpa [Z, Finset.union_eq_left.mpr hRQ] using hpart
    have hunion := Finset.card_union_add_card_inter R Q
    have hunion' : (R ∪ Q).card + I.card = R.card + Q.card := by
      simpa [I] using hunion
    omega
  have hdegR : ∀ w ∈ R, d ≤ #(U.filter (G.Adj w)) := by
    intro w hw
    rcases exists_isWitness hsFam hsLastMem hw with ⟨c, hc⟩
    have hcf : c ∈ Fam := hc.1
    have hcv : c.Valid G := hcf.1
    have hcl : LongCycles a c.cyc := hcf.2.1
    have hcs : c.supp = U := hcf.2.2.1
    have hcr : c.path.head? = some r := hcf.2.2.2
    have hcend : c.path.getLast? = some w := by
      rw [hlast hcf, hc.2.1]
    apply hdeg c c hcv hcv hcl hcl hcs hcs
    · exact ⟨r, hrA, hcr⟩
    · exact ⟨r, hrY, hcr⟩
    · exact hcend
    · exact hcend
  have hno_cycle : ∀ {c : Sys V} {w y : V}, c ∈ Fam → c.path.getLast? = some w →
      IsWitness (fun c : Sys V => c.asg) last Fam U s c w → w ∈ R →
      y ∈ U → y ∉ Q → G.Adj w y → c.cyc y ≠ y → False := by
    intro c w y hcf hcend hcw hwR hyU hyQ hwy hcy
    have hc' : c.appendCycle y ∈ Fam := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Sys.appendCycle_valid hcf.1 hcend hcy hwy
      · exact Sys.appendCycle_longCycles hcf.2.1
      · rw [Sys.appendCycle_supp hcf.1 hcy, hcf.2.2.1]
      · rw [Sys.appendCycle_head hcf.1, hcf.2.2.2]
    let v := c.cyc⁻¹ y
    have hcyv : c.cyc v ≠ v := by
      intro hv
      have hcyv' : c.cyc v = y := by simp [v]
      apply hcy
      have hvy : y = v := by
        calc
          y = c.cyc v := hcyv'.symm
          _ = v := hv
      calc
        c.cyc y = c.cyc v := by rw [hvy]
        _ = v := hv
        _ = y := hvy.symm
    have hvU : v ∈ U := by
      have hvS : v ∈ c.cyc.support := (Equiv.Perm.mem_support).2 hcyv
      have hvC : v ∈ c.supp := Finset.mem_union.mpr (Or.inr hvS)
      simpa [hcf.2.2.1] using hvC
    have hfe : last (c.appendCycle y) = v := by
      have hnew : (c.appendCycle y).path.getLast? = some v := by
        exact Sys.appendCycle_getLast hcy
      exact (Option.some.inj (hnew.symm.trans (hlast hc'))).symm
    have hagree : ∀ x, x ≠ w → x ≠ v →
        (c.appendCycle y).asg x = c.asg x := by
      intro x hxw hxv
      rw [Sys.appendCycle_asg hcf.1 hcend hcy]
      have hxv' : x ≠ c.cyc⁻¹ y := by simpa [v] using hxv
      simp only [ite_eq_right hxw]
      split <;> simp_all
    have hvR : v ∈ R := mem_endR_of_switch hsFam hsLastMem hcw hwR hc' hvU hfe hagree
    have hvy : c.asg v = some y := by
      rw [show c.asg v = some (c.cyc v) by simp [Sys.asg, hcyv]]
      simp [v]
    have hyQ' : y ∈ Q := by
      exact mem_endQ_of_witness hinj himg hsFam hcw hvR hvy
    exact hyQ hyQ'
  have hblank : B = {last s} := by
    ext x
    constructor
    · intro hx
      have hxR : x ∈ R := (Finset.mem_filter.mp hx).1
      have hxnone : s.asg x = none := (Finset.mem_filter.mp hx).2
      have hxU : x ∈ s.supp := by
        rw [hsU]
        exact hRsub hxR
      rcases (hs.asg_eq_none_iff.mp hxnone) with hxoff | hxlast
      · exact (hxoff hxU).elim
      · have hxeq : x = last s :=
          Option.some.inj (hxlast.symm.trans (hlast hsFam))
        simp [hxeq]
    · intro hx
      have hxeq : x = last s := by simpa using hx
      subst x
      exact Finset.mem_filter.mpr
        ⟨hRmem, hs.asg_eq_none_iff.mpr (Or.inr (hlast hsFam))⟩
  have hcardB : B.card = 1 := by
    simp [hblank]
  have hcardR' : R.card = 1 + Q.card := by
    simpa [hcardB] using hcardR
  have hrootQ : r ∉ Q := by
    intro hrQ
    have hr' : ∃ x, s.asg x = some r := by
      rcases (show ∃ x ∈ R, s.asg x = some r by
        simpa [Q, endQ] using (Finset.mem_filter.mp hrQ).2) with ⟨x, _, hx⟩
      exact ⟨x, hx⟩
    exact (hs.exists_asg_eq_some_iff.mp hr').2 hr
  have hno_path : ∀ {c : Sys V} {w y : V}, c ∈ Fam → c.path.getLast? = some w →
      IsWitness (fun c : Sys V => c.asg) last Fam U s c w → w ∈ R →
      y ∈ U → y ∉ Q → G.Adj w y → y ∈ c.path → y ≠ r →
      ¬ a < c.path.length - c.path.idxOf y := by
    intro c w y hcf hcend hcw hwR hyU hyQ hwy hyp hyr hlarge
    have hcpath : c.path.Nodup := hcf.1.isPath.nodup
    have hyidx : c.path.idxOf y < c.path.length := by
      apply List.idxOf_lt_length_of_mem
      exact hyp
    have hy0 : 1 ≤ c.path.idxOf y := by
      have hdrop : y ∈ c.path.drop 1 := by
        have hhead : c.path.head? = some r := hcf.2.2.2
        obtain ⟨tail, hpath⟩ := List.head?_eq_some_iff.mp hhead
        have hymem : y ∈ r :: tail := by simpa [hpath] using hyp
        have hyTail : y ∈ tail := by
          rcases List.mem_cons.mp hymem with h | h
          · exact False.elim (hyr h)
          · exact h
        simpa [hpath] using hyTail
      exact local_idxOf_ge_drop hcpath hdrop
    let j := c.path.idxOf y
    have hj : j < c.path.length := by simpa [j] using hyidx
    have hj0 : 1 ≤ j := by simpa [j] using hy0
    have hget : c.path[j] = y := by
      dsimp [j]
      exact List.getElem_idxOf hyidx
    let v : V := c.path[j - 1]'(by omega)
    have hprev : [v, y] <:+: c.path := by
      simpa [v, hget] using (local_pair_at hj0 hj)
    have hvy : c.asg v = some y := by
      exact hcf.1.asg_eq_some_iff.mpr (Or.inr hprev)
    have hc' : c.detach j ∈ Fam := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply Sys.detach_valid hG hcf.1 hcend hj0 hj
        simpa [hget] using hwy
      · apply Sys.detach_longCycles hG hcf.1 hcend hj
          (by simpa [hget] using hwy)
          (by simpa [j] using hlarge)
        exact hcf.2.1
      · have hsup := Sys.detach_supp hG hcf.1 hcend hj
            (by simpa [hget] using hwy)
        rw [hsup, hcf.2.2.1]
      · rw [Sys.detach_head hj0, hcf.2.2.2]
    have hlast' : (c.detach j).path.getLast? = some v := by
      rw [Sys.detach_getLast hj0 (Nat.le_of_lt hj)]
      simp [v]
    have hfe : last (c.detach j) = v := by
      exact (Option.some.inj ((hlast').symm.trans (hlast hc'))).symm
    have hagree : ∀ x, x ≠ w → x ≠ v →
        (c.detach j).asg x = c.asg x := by
      intro x hxw hxv
      rw [Sys.detach_asg hG hcf.1 hcend hj0 hj]
      · have hxv' : x ≠ c.path[j - 1]'(by omega) := by simpa [v] using hxv
        split <;> simp_all
      · simpa [hget] using hwy
    have hvU : v ∈ U := by
      have hvpath : v ∈ c.path := by
        exact List.getElem_mem (by omega)
      have hvsupp : v ∈ c.supp := by
        exact Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr hvpath))
      simpa [hcf.2.2.1] using hvsupp
    have hvR : v ∈ R :=
      mem_endR_of_switch hsFam hsLastMem hcw hwR hc' hvU hfe hagree
    have hyQ' : y ∈ Q :=
      mem_endQ_of_witness hinj himg hsFam hcw hvR hvy
    exact hyQ hyQ'
  have hupper : ∀ {c : Sys V} {w : V}, c ∈ Fam → c.path.getLast? = some w →
      IsWitness (fun c : Sys V => c.asg) last Fam U s c w → w ∈ R →
      2 * #((U \ Q).filter (G.Adj w)) ≤ a + Z.card + 1 := by
    intro c w hcf hcend hcw hwR
    let E : Finset V := (U \ Q).filter (G.Adj w)
    let E₀ : Finset V := E \ {r}
    have hEdata : ∀ y ∈ E, y ∈ U ∧ y ∉ Q ∧ G.Adj w y := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyUQ, hwy⟩
      exact ⟨(Finset.mem_sdiff.mp hyUQ).1, (Finset.mem_sdiff.mp hyUQ).2, hwy⟩
    have hEpath : E₀ ⊆ c.path.toFinset := by
      intro y hy
      have hyE : y ∈ E := (Finset.mem_sdiff.mp hy).1
      have hyr : y ≠ r := by
        intro h
        exact (Finset.mem_sdiff.mp hy).2 (by simp [h])
      have hyD := hEdata y hyE
      have hyS : y ∈ c.supp := by
        rw [hcf.2.2.1]
        exact hyD.1
      rcases Finset.mem_union.mp hyS with hyp | hycyc
      · exact hyp
      · exact (hno_cycle hcf hcend hcw hwR hyD.1 hyD.2.1 hyD.2.2
          (Equiv.Perm.mem_support.mp hycyc)).elim
    have hidxone : ∀ y ∈ E₀, 1 ≤ c.path.idxOf y := by
      intro y hy
      have hyr : y ≠ r := by
        intro h
        exact (Finset.mem_sdiff.mp hy).2 (by simp [h])
      have hdrop : y ∈ c.path.drop 1 := by
        obtain ⟨tail, hpath⟩ := List.head?_eq_some_iff.mp hcf.2.2.2
        have hymem : y ∈ r :: tail := by
          simpa [hpath] using (List.mem_toFinset.mp (hEpath hy))
        have hyTail : y ∈ tail := by
          rcases List.mem_cons.mp hymem with h | h
          · exact False.elim (hyr h)
          · exact h
        simpa [hpath] using hyTail
      exact local_idxOf_ge_drop hcf.1.isPath.nodup hdrop
    have hlastval : c.path[c.path.length - 1]'(by
        have hlenpos : 0 < c.path.length := hcf.1.isPath.length_pos
        omega) = w := by
      have hlenpos : 0 < c.path.length := hcf.1.isPath.length_pos
      have hlast_idx : c.path.length - 1 < c.path.length := by omega
      have hlast' : c.path[c.path.length - 1]? = some w := by
        simpa [List.getLast?_eq_getElem?, hlast_idx] using hcend
      rw [List.getElem?_eq_getElem hlast_idx] at hlast'
      exact Option.some.inj hlast'
    have hEsub : E ⊆ insert r E₀ := by
      intro y hy
      by_cases hyr : y = r
      · simp [hyr]
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hy, by
          simp [hyr]⟩)
    have hEcard : E.card ≤ E₀.card + 1 := by
      exact (Finset.card_le_card hEsub).trans (Finset.card_insert_le r E₀)
    have hsmall : c.path.length ≤ 2 → E₀ = ∅ := by
      intro hlen
      ext y
      constructor
      · intro hy
        have hyE := (Finset.mem_sdiff.mp hy).1
        have hyD := hEdata y hyE
        have hyP : y ∈ c.path := List.mem_toFinset.mp (hEpath hy)
        have hjlt : c.path.idxOf y < c.path.length :=
          List.idxOf_lt_length_of_mem hyP
        have hjone := hidxone y hy
        have hjeq : c.path.idxOf y = c.path.length - 1 := by omega
        have hget : c.path[c.path.idxOf y] = y :=
          List.getElem_idxOf hjlt
        have hget' : c.path[c.path.length - 1]'(by omega) = y := by
          simpa [hjeq] using hget
        have hyw : y = w := hget'.symm.trans hlastval
        exact ((hG (by simpa [hyw] using hyD.2.2)) hyD.2.2).elim
      · intro hy
        simp at hy
    have hoverlap : ∀ x y, x ∈ E₀ → y ∈ E₀ →
        c.path.idxOf y = c.path.idxOf x + 1 → x ∈ Z := by
      intro x y hx hy hxy
      have hxE := (Finset.mem_sdiff.mp hx).1
      have hyE := (Finset.mem_sdiff.mp hy).1
      have hxD := hEdata x hxE
      have hyD := hEdata y hyE
      have hyP : y ∈ c.path := List.mem_toFinset.mp (hEpath hy)
      have hjlt : c.path.idxOf y < c.path.length :=
        List.idxOf_lt_length_of_mem hyP
      have hjone : 1 ≤ c.path.idxOf y := hidxone y hy
      have hgety : c.path[c.path.idxOf y] = y :=
        List.getElem_idxOf hjlt
      have hidxx : c.path.idxOf x < c.path.length := by
        apply List.idxOf_lt_length_of_mem
        exact List.mem_toFinset.mp (hEpath hx)
      have hprev : c.path[c.path.idxOf y - 1] = x := by
        have heq : c.path[c.path.idxOf y - 1] =
            c.path[c.path.idxOf x] := by
          apply (hcf.1.isPath.nodup.getElem_inj).mpr
          omega
        exact heq.trans (List.getElem_idxOf hidxx)
      have hpair : [x, y] <:+: c.path := by
        have hp := local_pair_at hjone hjlt
        simpa [hgety, hprev] using hp
      have hxyasg : c.asg x = some y :=
        hcf.1.asg_eq_some_iff.mpr (Or.inr hpair)
      have hxR : x ∉ R := by
        intro hxR
        have hyQ' := mem_endQ_of_witness hinj himg hsFam hcw hxR hxyasg
        exact hyD.2.1 hyQ'
      exact Finset.mem_sdiff.mpr ⟨hxD.1, by
        intro hxRQ
        rcases Finset.mem_union.mp hxRQ with hxR' | hxQ
        · exact hxR hxR'
        · exact hxD.2.1 hxQ⟩
    by_cases hlen2 : c.path.length ≤ 2
    · have hE0empty := hsmall hlen2
      have hE0card : E₀.card = 0 := by simp [hE0empty]
      dsimp [E] at hEcard ⊢
      omega
    · have hlen3 : 3 ≤ c.path.length := by omega
      have hidxhi : ∀ y ∈ E₀, c.path.idxOf y + 1 ≤ c.path.length - 2 := by
        intro y hy
        have hyE := (Finset.mem_sdiff.mp hy).1
        have hyD := hEdata y hyE
        have hyP : y ∈ c.path := List.mem_toFinset.mp (hEpath hy)
        have hjlt : c.path.idxOf y < c.path.length :=
          List.idxOf_lt_length_of_mem hyP
        have hget : c.path[c.path.idxOf y] = y :=
          List.getElem_idxOf hjlt
        have hjlast : c.path.idxOf y ≠ c.path.length - 1 := by
          intro heq
          have hget' : c.path[c.path.length - 1]'(by omega) = y := by
            simpa [heq] using hget
          have hyw : y = w := hget'.symm.trans hlastval
          exact ((hG (by simpa [hyw] using hyD.2.2)) hyD.2.2).elim
        have hpairlast : [c.path[c.path.length - 1 - 1],
            c.path[c.path.length - 1]] <:+: c.path := by
          simpa using (local_pair_at (L := c.path)
            (j := c.path.length - 1) (by omega) (by omega))
        have hasgprev : c.asg c.path[c.path.length - 1 - 1] =
            some c.path[c.path.length - 1] :=
          hcf.1.asg_eq_some_iff.mpr (Or.inr hpairlast)
        have hadjprev : G.Adj c.path[c.path.length - 1 - 1] w := by
          have hh := hcf.1.adj_of_asg hasgprev
          simpa [hlastval] using hh
        have hjprev : c.path.idxOf y ≠ c.path.length - 1 - 1 := by
          intro heq
          have hget' : c.path[c.path.length - 1 - 1]'(by omega) = y := by
            simpa [heq] using hget
          have hyEq : y = c.path[c.path.length - 1 - 1] := hget'.symm
          exact ((hG hadjprev) (by simpa [hyEq] using hyD.2.2)).elim
        have hprev' : c.path.idxOf y ≠ c.path.length - 2 := by
          simpa [Nat.sub_sub] using hjprev
        omega
      have hwindow (hshort : c.path.length ≤ a) :
          2 * E₀.card ≤ (c.path.length - 2) + Z.card := by
        have hw := local_path_window_bound c.path hcf.1.isPath.nodup E₀ Z r
          (lo := 2) (hi := c.path.length - 2) (by simp) hEpath
          (by
            intro y hy
            have hj := hidxone y hy
            omega)
          (by intro y hy; exact hidxhi y hy)
          hoverlap
        omega
      have hwindow_long (hlong : a < c.path.length) :
          2 * E₀.card ≤ (a - 1) + Z.card := by
        have hw := local_path_window_bound c.path hcf.1.isPath.nodup E₀ Z r
          (lo := c.path.length + 1 - a) (hi := c.path.length - 2) (by omega) hEpath
          (by
            intro y hy
            have hyE := (Finset.mem_sdiff.mp hy).1
            have hyD := hEdata y hyE
            have hyr : y ≠ r := by
              intro h
              exact (Finset.mem_sdiff.mp hy).2 (by simp [h])
            have hn := hno_path hcf hcend hcw hwR hyD.1 hyD.2.1 hyD.2.2
              (List.mem_toFinset.mp (hEpath hy)) hyr
            omega)
          (by intro y hy; exact hidxhi y hy)
          hoverlap
        omega
      by_cases hshort : c.path.length ≤ a
      · have hw := hwindow hshort
        have htot : 2 * E.card ≤ a + Z.card + 1 := by omega
        simpa [E] using htot
      · have hw := hwindow_long (by omega)
        have htot : 2 * E.card ≤ a + Z.card + 1 := by omega
        simpa [E] using htot
  have hrel : U.card + I.card = 2 * Q.card + 1 + Z.card := by
    rw [hcardB] at hcardU
    exact hcardU
  let p : V → ℕ := fun w => #((U \ Q).filter (G.Adj w))
  by_cases hI : I.card = 0
  · have hlow : a + Z.card + 2 ≤ 2 * p (last s) := by
      have hd := hdegR (last s) hRmem
      have he := card_le_extra (G := G) Q U (last s)
      have hp : d ≤ Q.card + p (last s) := by
        dsimp [p]
        omega
      have hU' : 2 * Q.card + a + Z.card + 2 ≤ 2 * d := by
        omega
      omega
    have hu := hupper (c := s) (w := last s) hsFam (hlast hsFam) hws hRmem
    have hu' : 2 * p (last s) ≤ a + Z.card + 1 := by
      simpa [p] using hu
    omega
  · have hIpos : 0 < I.card := Nat.pos_of_ne_zero hI
    have hsum := sum_extra_heads (G := G) hG
      (I := I) (Q := Q) (W := U) (inter_subset_right) hQsub
      (d := d) (by
        intro w hw
        exact hdegR w (inter_subset_left hw))
    have hscalar : 2 * Q.card + a + Z.card + 3 ≤
        2 * d + I.card + 1 := by
      omega
    have hmul := Nat.mul_le_mul_left I.card hscalar
    have hlow_sum : I.card * (a + Z.card + 3) ≤
        2 * ∑ w ∈ I, p w := by
      have htarget :
          I.card * (a + Z.card + 3) + 2 * I.card * Q.card ≤
            2 * ∑ w ∈ I, p w + 2 * I.card * Q.card := by
        calc
          I.card * (a + Z.card + 3) + 2 * I.card * Q.card =
              I.card * (2 * Q.card + a + Z.card + 3) := by ring
          _ ≤ I.card * (2 * d + I.card + 1) := hmul
          _ ≤ 2 * ∑ w ∈ I, #((U \ Q).filter (G.Adj w)) +
              2 * I.card * Q.card := hsum
      omega
    have hupper_term : ∀ w ∈ I, 2 * p w ≤ a + Z.card + 1 := by
      intro w hw
      obtain ⟨c, hc⟩ := exists_isWitness hsFam hsLastMem
        (inter_subset_left hw)
      have hcend : c.path.getLast? = some w := by
        rw [hlast hc.1, hc.2.1]
      have hu := hupper hc.1 hcend hc (inter_subset_left hw)
      simpa [p] using hu
    have hupper_sum : 2 * ∑ w ∈ I, p w ≤
        I.card * (a + Z.card + 1) := by
      calc
        2 * ∑ w ∈ I, p w = ∑ w ∈ I, 2 * p w := by
          rw [Finset.mul_sum]
        _ ≤ ∑ w ∈ I, (a + Z.card + 1) := by
          exact Finset.sum_le_sum (fun w hw => hupper_term w hw)
        _ = I.card * (a + Z.card + 1) := by
          simp
    have hlt : I.card * (a + Z.card + 1) <
        I.card * (a + Z.card + 3) := by
      exact (Nat.mul_lt_mul_left hIpos).2 (by omega)
    exact (Nat.not_lt_of_ge (hlow_sum.trans hupper_sum)) hlt

end Papers.arxiv_2612_09406
