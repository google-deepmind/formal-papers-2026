module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.LocalB1
/-! The endpoint-counting proof of Lemma 6.1(b). -/
public section
namespace Papers.arxiv_2612_09406
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

/-- Upper endpoint-count bound for the proof of Lemma 6.1(b). -/
theorem local_b_hupper
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj]
    {d a : ℕ} (hG : G.IsOriented) (ha : 3 ≤ a)
    {U Y : Finset V} {K H : List V}
    {τ : Perm V} {α β v : V} :
    let C := Sys V × Sys V
    let c₀ : C := (⟨K, τ⟩, ⟨H, τ⟩)
    let pin : C → V := fun c => c.1.path.getLast?.getD v
    let free : C → V := fun c => c.2.path.getLast?.getD v
    let cat : C → Sys V := fun c => ⟨c.1.path ++ c.2.path, c.1.cyc⟩
    let asg : C → V → Option V := fun c x =>
      if x = pin c then none else (cat c).asg x
    let Good : C → Prop := fun c =>
      c.1.Valid G ∧ c.2.Valid G ∧ c.1.cyc = c.2.cyc ∧
        LongCycles a c.1.cyc ∧
        (c.1.path ++ c.2.path).Nodup ∧
        ((c.1.path.head? = some α ∧ c.2.path.head? = some β) ∨
          (c.1.path.head? = some β ∧ c.2.path.head? = some α)) ∧
        (∃ z, c.1.path.getLast? = some z ∧ G.Adj z α ∧ G.Adj z β) ∧
        (a < c.1.path.length ∨
          (c.1.path.head? = some α ∧
            ∃ x γ, [x, γ] <:+: c.1.path ∧ γ ∈ Y ∧ G.Adj x β)) ∧
        (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support = U
    let Fam : Set C := {c | Good c}
    let R : Finset V := endR (fun c : C => asg c) free Fam U c₀
    let Q : Finset V := endQ (fun c : C => asg c) free Fam U c₀
    let B : Finset V := R.filter (fun x => asg c₀ x = none)
    let I : Finset V := R ∩ Q
    let Z : Finset V := U \ (R ∪ Q)
    (setup : LocalBSetup (G := G) d a U Y α β v c₀ pin free cat asg Fam R Q B I Z) →
    (_hblank_count : ∀ {c : C} {w : V},
      IsWitness asg free Fam U c₀ c w →
      (R.filter (fun x => asg c x = none)).card = B.card) →
    (_hpin_not_R_of_B1 : ∀ {c : C} {w : V},
      IsWitness asg free Fam U c₀ c w → w ∈ R → B.card = 1 → pin c ∉ R) →
    (_hpin_fixed_of_B1 : ∀ {c : C} {w : V},
      IsWitness asg free Fam U c₀ c w → w ∈ R → B.card = 1 → pin c = pin c₀) →
    ∀ {c : C} {w : V}, c ∈ Fam → c.2.path.getLast? = some w →
      IsWitness asg free Fam U c₀ c w → w ∈ R →
      (c.2.path.length > a →
        2 * #((U \ Q).filter (G.Adj w)) ≤
          a - 1 + Z.card + 2 * B.card) ∧
      (c.2.path.length ≤ a →
        2 * #((U \ Q).filter (G.Adj w)) ≤
          a + Z.card + B.card) ∧
      (B.card = 2 →
        c.2.path.length > a →
        2 * #((U \ Q).filter (G.Adj w)) =
          a - 1 + Z.card + 4 →
        Z ⊆
          ((U \ Q).filter (G.Adj w)).filter
            (fun y => y ∈ c.2.path) \ {c.2.path.head?.getD v}) := by
  dsimp only
  intro setup _hblank_count _hpin_not_R_of_B1 _hpin_fixed_of_B1
  let C := Sys V × Sys V
  let c₀ : C := (⟨K, τ⟩, ⟨H, τ⟩)
  let pin : C → V := fun c => c.1.path.getLast?.getD v
  let free : C → V := fun c => c.2.path.getLast?.getD v
  let cat : C → Sys V := fun c => ⟨c.1.path ++ c.2.path, c.1.cyc⟩
  let asg : C → V → Option V := fun c x =>
    if x = pin c then none else (cat c).asg x
  let Good : C → Prop := fun c =>
    c.1.Valid G ∧ c.2.Valid G ∧ c.1.cyc = c.2.cyc ∧
      LongCycles a c.1.cyc ∧
      (c.1.path ++ c.2.path).Nodup ∧
      ((c.1.path.head? = some α ∧ c.2.path.head? = some β) ∨
        (c.1.path.head? = some β ∧ c.2.path.head? = some α)) ∧
      (∃ z, c.1.path.getLast? = some z ∧ G.Adj z α ∧ G.Adj z β) ∧
      (a < c.1.path.length ∨
        (c.1.path.head? = some α ∧
          ∃ x γ, [x, γ] <:+: c.1.path ∧ γ ∈ Y ∧ G.Adj x β)) ∧
      (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support = U
  let Fam : Set C := {c | Good c}
  let R : Finset V := endR (fun c : C => asg c) free Fam U c₀
  let Q : Finset V := endQ (fun c : C => asg c) free Fam U c₀
  let B : Finset V := R.filter (fun x => asg c₀ x = none)
  let I : Finset V := R ∩ Q
  let Z : Finset V := U \ (R ∪ Q)
  let setupLocal :
      LocalBSetup (G := G) d a U Y α β v c₀ pin free cat asg Fam R Q B I Z := setup
  have hpin_not_R_of_B1 : ∀ {c : C} {w : V},
      IsWitness asg free Fam U c₀ c w → w ∈ R → B.card = 1 → pin c ∉ R :=
    _hpin_not_R_of_B1
  have hpin_fixed_of_B1 : ∀ {c : C} {w : V},
      IsWitness asg free Fam U c₀ c w → w ∈ R → B.card = 1 → pin c = pin c₀ :=
    _hpin_fixed_of_B1
  have hc₀ := setupLocal.hc₀
  have hgood_parts := @setupLocal.hgood_parts
  have hcat_valid := @setupLocal.hcat_valid
  have hcat_supp := @setupLocal.hcat_supp
  have hpin_spec := @setupLocal.hpin_spec
  have hfree_spec := @setupLocal.hfree_spec
  have hpin_mem := @setupLocal.hpin_mem
  have hfree_mem := @setupLocal.hfree_mem
  have hinj := setupLocal.hinj
  have himg := setupLocal.himg
  have hRmem := setupLocal.hRmem
  have hBcard_bounds := setupLocal.hBcard_bounds
  have hno_cycle := @setupLocal.hno_cycle
  have hno_H := @setupLocal.hno_H
  have hno_K := @setupLocal.hno_K
  change ∀ {c : C} {w : V}, c ∈ Fam → c.2.path.getLast? = some w →
    IsWitness asg free Fam U c₀ c w → w ∈ R →
    (c.2.path.length > a →
      2 * #((U \ Q).filter (G.Adj w)) ≤
        a - 1 + Z.card + 2 * B.card) ∧
    (c.2.path.length ≤ a →
      2 * #((U \ Q).filter (G.Adj w)) ≤
        a + Z.card + B.card) ∧
    (B.card = 2 →
      c.2.path.length > a →
      2 * #((U \ Q).filter (G.Adj w)) =
        a - 1 + Z.card + 4 →
      Z ⊆
        ((U \ Q).filter (G.Adj w)).filter
          (fun y => y ∈ c.2.path) \ {c.2.path.head?.getD v})
  intro c w hcf hcend hcw hwR
  rcases hgood_parts hcf with
    ⟨hKc, hHc, hcyc, hlongc, hKHc, hrootsc, hendc, hcasec, hcovc⟩
  have hKne : c.1.path ≠ [] := hKc.isPath.ne_nil
  have hHne : c.2.path ≠ [] := hHc.isPath.ne_nil
  have hdisKH : c.1.path.Disjoint c.2.path :=
    (List.nodup_append'.mp hKHc).2.2
  let rK : V := c.1.path.head hKne
  let rH : V := c.2.path.head hHne
  have hrK : c.1.path.head? = some rK := by
    exact List.head?_eq_some_head hKne
  have hrH : c.2.path.head? = some rH := by
    exact List.head?_eq_some_head hHne
  have hlastK :
      c.1.path[c.1.path.length - 1]'(by
        have := hKc.isPath.length_pos
        omega) = pin c := by
    have hlast' : c.1.path[c.1.path.length - 1]? = some (pin c) := by
      simpa [List.getLast?_eq_getElem?, hpin_spec hcf] using hpin_spec hcf
    rw [List.getElem?_eq_getElem (by
      have := hKc.isPath.length_pos
      omega)] at hlast'
    exact Option.some.inj hlast'
  have hlastH :
      c.2.path[c.2.path.length - 1]'(by
        have := hHc.isPath.length_pos
        omega) = w := by
    have hlast' : c.2.path[c.2.path.length - 1]? = some w := by
      simpa [List.getLast?_eq_getElem?, hcend] using hcend
    rw [List.getElem?_eq_getElem (by
      have := hHc.isPath.length_pos
      omega)] at hlast'
    exact Option.some.inj hlast'
  have hidxKlast : c.1.path.idxOf (pin c) =
      c.1.path.length - 1 := by
    have hpinmem : pin c ∈ c.1.path := by
      have heq : c.1.path.getLast hKne = pin c :=
        Option.some.inj ((List.getLast?_eq_some_getLast hKne).symm.trans
          (hpin_spec hcf))
      rw [← heq]
      exact List.getLast_mem _
    have hj := List.idxOf_lt_length_of_mem hpinmem
    have hget := List.getElem_idxOf hj
    exact (hKc.isPath.nodup.getElem_inj).mp (hget.trans hlastK.symm)
  have hidxHlast : c.2.path.idxOf w =
      c.2.path.length - 1 := by
    have hwm : w ∈ c.2.path := by
      have heq : c.2.path.getLast hHne = w :=
        Option.some.inj ((List.getLast?_eq_some_getLast hHne).symm.trans hcend)
      rw [← heq]
      exact List.getLast_mem _
    have hj := List.idxOf_lt_length_of_mem hwm
    have hget := List.getElem_idxOf hj
    exact (hHc.isPath.nodup.getElem_inj).mp (hget.trans hlastH.symm)
  let E : Finset V := (U \ Q).filter (G.Adj w)
  let EK : Finset V := E.filter (fun y => y ∈ c.1.path)
  let EH : Finset V := E.filter (fun y => y ∈ c.2.path)
  let EK₀ : Finset V := EK \ {rK}
  let EH₀ : Finset V := EH \ {rH}
  have hEdata : ∀ y ∈ E, y ∈ U ∧ y ∉ Q ∧ G.Adj w y := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyUQ, hwy⟩
    exact ⟨(Finset.mem_sdiff.mp hyUQ).1,
      (Finset.mem_sdiff.mp hyUQ).2, hwy⟩
  have hEpath : ∀ y ∈ E, y ∈ c.1.path ∨ y ∈ c.2.path := by
    intro y hy
    have hyD := hEdata y hy
    have hyS : y ∈ (cat c).supp := by
      rw [hcat_supp hcf]
      exact hyD.1
    change y ∈ (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support at hyS
    rcases Finset.mem_union.mp hyS with hyP | hyC
    · exact List.mem_append.mp (List.mem_toFinset.mp hyP)
    · exact (hno_cycle hcf hcend hcw hwR hyD.1 hyD.2.1 hyD.2.2
        (Equiv.Perm.mem_support.mp hyC)).elim
  have hEsub : E ⊆ EK ∪ EH := by
    intro y hy
    rcases hEpath y hy with hyK | hyH
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hy, hyK⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hy, hyH⟩))
  have hEcard : 2 * E.card ≤ 2 * EK.card + 2 * EH.card := by
    have hcard := (Finset.card_le_card hEsub).trans
      (Finset.card_union_le EK EH)
    omega
  have hEKcard : EK.card ≤ EK₀.card + 1 := by
    have hsub : EK ⊆ insert rK EK₀ := by
      intro y hy
      by_cases hyr : y = rK
      · simp [hyr]
      · exact Finset.mem_insert_of_mem
          (Finset.mem_sdiff.mpr ⟨hy, by simp [hyr]⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le rK EK₀)
  have hEHcard : EH.card ≤ EH₀.card + 1 := by
    have hsub : EH ⊆ insert rH EH₀ := by
      intro y hy
      by_cases hyr : y = rH
      · simp [hyr]
      · exact Finset.mem_insert_of_mem
          (Finset.mem_sdiff.mpr ⟨hy, by simp [hyr]⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le rH EH₀)
  have hKnotpin_of_pair : ∀ {x y : V}, x ∈ c.1.path → y ∈ c.1.path →
      c.1.path.idxOf y = c.1.path.idxOf x + 1 → x ≠ pin c := by
    intro x y hx hy hxy hxp
    have hix := List.idxOf_lt_length_of_mem hx
    have hiy := List.idxOf_lt_length_of_mem hy
    have hidx : c.1.path.idxOf x = c.1.path.length - 1 := by
      simpa [hxp] using hidxKlast
    omega
  have hHnotpin : ∀ {x : V}, x ∈ c.2.path → x ≠ pin c := by
    intro x hx hxp
    have hpinmem : pin c ∈ c.1.path := by
      have heq : c.1.path.getLast hKne = pin c :=
        Option.some.inj ((List.getLast?_eq_some_getLast hKne).symm.trans
          (hpin_spec hcf))
      rw [← heq]
      exact List.getLast_mem _
    exact hdisKH hpinmem (hxp ▸ hx)
  have hOverlapK : ∀ x y, x ∈ EK₀ → y ∈ EK₀ →
      c.1.path.idxOf y = c.1.path.idxOf x + 1 →
      x ∈ Z ∧ x ≠ pin c := by
    intro x y hx hy hxy
    have hxEK := (Finset.mem_sdiff.mp hx).1
    have hyEK := (Finset.mem_sdiff.mp hy).1
    have hxE := (Finset.mem_filter.mp hxEK).1
    have hyE := (Finset.mem_filter.mp hyEK).1
    have hxK := (Finset.mem_filter.mp hxEK).2
    have hyK := (Finset.mem_filter.mp hyEK).2
    have hxD := hEdata x hxE
    have hyD := hEdata y hyE
    have hjx := List.idxOf_lt_length_of_mem hxK
    have hjy := List.idxOf_lt_length_of_mem hyK
    have hgety := List.getElem_idxOf hjy
    have hprev : c.1.path[c.1.path.idxOf y - 1] = x := by
      have heq : c.1.path[c.1.path.idxOf y - 1] =
          c.1.path[c.1.path.idxOf x] := by
        apply (hKc.isPath.nodup.getElem_inj).mpr
        omega
      exact heq.trans (List.getElem_idxOf hjx)
    have hpair : [x, y] <:+: c.1.path := by
      have hp := local_pair_at (L := c.1.path)
        (j := c.1.path.idxOf y) (by omega) hjy
      simpa [hgety, hprev] using hp
    have hxpin := hKnotpin_of_pair hxK hyK hxy
    have hxyasg : asg c x = some y := by
      have hcatpair : [x, y] <:+: (cat c).path :=
        hpair.trans List.infix_append_left
      have hpathasg :=
        (hcat_valid hcf).asg_eq_some_iff.mpr (Or.inr hcatpair)
      simpa [asg, hxpin] using hpathasg
    have hxR : x ∉ R := by
      intro hxR
      have hyQ' := mem_endQ_of_witness hinj himg hc₀ hcw hxR hxyasg
      exact hyD.2.1 hyQ'
    have hxZ : x ∈ Z := by
      apply Finset.mem_sdiff.mpr
      refine ⟨hxD.1, ?_⟩
      intro hxRQ
      rcases Finset.mem_union.mp hxRQ with hxR' | hxQ
      · exact hxR hxR'
      · exact hxD.2.1 hxQ
    exact ⟨hxZ, hxpin⟩
  have hOverlapH : ∀ x y, x ∈ EH₀ → y ∈ EH₀ →
      c.2.path.idxOf y = c.2.path.idxOf x + 1 →
      x ∈ Z ∧ x ≠ pin c := by
    intro x y hx hy hxy
    have hxEH := (Finset.mem_sdiff.mp hx).1
    have hyEH := (Finset.mem_sdiff.mp hy).1
    have hxE := (Finset.mem_filter.mp hxEH).1
    have hyE := (Finset.mem_filter.mp hyEH).1
    have hxH := (Finset.mem_filter.mp hxEH).2
    have hyH := (Finset.mem_filter.mp hyEH).2
    have hxD := hEdata x hxE
    have hyD := hEdata y hyE
    have hjx := List.idxOf_lt_length_of_mem hxH
    have hjy := List.idxOf_lt_length_of_mem hyH
    have hgety := List.getElem_idxOf hjy
    have hprev : c.2.path[c.2.path.idxOf y - 1] = x := by
      have heq : c.2.path[c.2.path.idxOf y - 1] =
          c.2.path[c.2.path.idxOf x] := by
        apply (hHc.isPath.nodup.getElem_inj).mpr
        omega
      exact heq.trans (List.getElem_idxOf hjx)
    have hpair : [x, y] <:+: c.2.path := by
      have hp := local_pair_at (L := c.2.path)
        (j := c.2.path.idxOf y) (by omega) hjy
      simpa [hgety, hprev] using hp
    have hxpin := hHnotpin hxH
    have hxyasg : asg c x = some y := by
      have hcatpair : [x, y] <:+: (cat c).path :=
        hpair.trans List.infix_append_right
      have hpathasg :=
        (hcat_valid hcf).asg_eq_some_iff.mpr (Or.inr hcatpair)
      simpa [asg, hxpin] using hpathasg
    have hxR : x ∉ R := by
      intro hxR
      have hyQ' := mem_endQ_of_witness hinj himg hc₀ hcw hxR hxyasg
      exact hyD.2.1 hyQ'
    have hxZ : x ∈ Z := by
      apply Finset.mem_sdiff.mpr
      refine ⟨hxD.1, ?_⟩
      intro hxRQ
      rcases Finset.mem_union.mp hxRQ with hxR' | hxQ
      · exact hxR hxR'
      · exact hxD.2.1 hxQ
    exact ⟨hxZ, hxpin⟩
  have hidxKlo : ∀ y ∈ EK₀, 2 ≤ c.1.path.idxOf y + 1 := by
    intro y hy
    have hyK := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
    have hyroot : y ≠ rK := by
      intro h
      exact (Finset.mem_sdiff.mp hy).2 (by simp [h])
    have hdrop : y ∈ c.1.path.drop 1 := by
      obtain ⟨tail, hpath⟩ := List.head?_eq_some_iff.mp hrK
      have hymem : y ∈ rK :: tail := by
        simpa [hpath] using hyK
      have hyTail : y ∈ tail := by
        rcases List.mem_cons.mp hymem with h | h
        · exact (hyroot h).elim
        · exact h
      simpa [hpath] using hyTail
    have hj := local_idxOf_ge_drop hKc.isPath.nodup hdrop
    omega
  have hidxHlo : ∀ y ∈ EH₀, 2 ≤ c.2.path.idxOf y + 1 := by
    intro y hy
    have hyH := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
    have hyroot : y ≠ rH := by
      intro h
      exact (Finset.mem_sdiff.mp hy).2 (by simp [h])
    have hdrop : y ∈ c.2.path.drop 1 := by
      obtain ⟨tail, hpath⟩ := List.head?_eq_some_iff.mp hrH
      have hymem : y ∈ rH :: tail := by
        simpa [hpath] using hyH
      have hyTail : y ∈ tail := by
        rcases List.mem_cons.mp hymem with h | h
        · exact (hyroot h).elim
        · exact h
      simpa [hpath] using hyTail
    have hj := local_idxOf_ge_drop hHc.isPath.nodup hdrop
    omega
  have hidxHhi : ∀ y ∈ EH, c.2.path.idxOf y + 1 ≤
      c.2.path.length - 2 := by
    intro y hy
    have hyE := (Finset.mem_filter.mp hy).1
    have hyH := (Finset.mem_filter.mp hy).2
    have hyD := hEdata y hyE
    have hjlt := List.idxOf_lt_length_of_mem hyH
    have hjlast : c.2.path.idxOf y ≠ c.2.path.length - 1 := by
      intro heq
      have hidxeq : c.2.path.idxOf y = c.2.path.idxOf w := by
        omega
      have hyw : y = w := (List.idxOf_inj hyH).mp hidxeq
      exact ((hG (by simpa [hyw] using hyD.2.2)) hyD.2.2).elim
    let q : V := c.2.path[c.2.path.length - 1 - 1]'(by omega)
    have hpairlast : [q,
        c.2.path[c.2.path.length - 1]] <:+: c.2.path := by
      simpa [q] using (local_pair_at (L := c.2.path)
        (j := c.2.path.length - 1) (by omega) (by omega))
    have hasgprev : c.2.asg q =
        some c.2.path[c.2.path.length - 1] :=
      hHc.asg_eq_some_iff.mpr (Or.inr hpairlast)
    have hadjprev := hHc.adj_of_asg hasgprev
    rw [hlastH] at hadjprev
    have hjprev : c.2.path.idxOf y ≠ c.2.path.length - 1 - 1 := by
      intro heq
      have hidxpred :
          c.2.path.idxOf q =
            c.2.path.length - 1 - 1 :=
        by
          dsimp [q]
          simpa using hHc.isPath.nodup.idxOf_getElem
            (⟨c.2.path.length - 1 - 1, by omega⟩ : Fin c.2.path.length)
            (by omega)
      have hidxeq :
          c.2.path.idxOf y =
            c.2.path.idxOf q := by
        rw [hidxpred]
        exact heq
      have hyEq : y = q :=
        (List.idxOf_inj hyH).mp hidxeq
      exact ((hG hadjprev) (by simpa [q, hyEq] using hyD.2.2)).elim
    omega
  have hidxKhi : ∀ y ∈ EK, c.1.path.idxOf y + 1 ≤
      c.1.path.length := by
    intro y hy
    have hyK := (Finset.mem_filter.mp hy).2
    have hj := List.idxOf_lt_length_of_mem hyK
    omega
  have hidxKlo_hno : ∀ y ∈ EK₀,
      ¬ a - c.2.path.length <
        c.1.path.length - c.1.path.idxOf y := by
    intro y hy
    have hyEK := (Finset.mem_sdiff.mp hy).1
    have hyE := (Finset.mem_filter.mp hyEK).1
    have hyK := (Finset.mem_filter.mp hyEK).2
    have hyD := hEdata y hyE
    have hyr : y ≠ rK := by
      intro h
      exact (Finset.mem_sdiff.mp hy).2 (by simp [h])
    exact hno_K hcf hcend hcw hwR hyD.1 hyD.2.1 hyD.2.2 hyK
      rK hrK hyr
  have hidxHlo_hno : ∀ y ∈ EH₀,
      ¬ a < c.2.path.length - c.2.path.idxOf y := by
    intro y hy
    have hyEH := (Finset.mem_sdiff.mp hy).1
    have hyE := (Finset.mem_filter.mp hyEH).1
    have hyH := (Finset.mem_filter.mp hyEH).2
    have hyD := hEdata y hyE
    have hyr : y ≠ rH := by
      intro h
      exact (Finset.mem_sdiff.mp hy).2 (by simp [h])
    exact hno_H hcf hcend hcw hwR hyD.1 hyD.2.1 hyD.2.2 hyH
      rH hrH hyr
  have hidxKlo_short :
      c.2.path.length < a →
        ∀ y ∈ EK₀,
          c.1.path.length + 1 -
              (a - c.2.path.length) ≤ c.1.path.idxOf y + 1 := by
    intro hshort y hy
    have hn := hidxKlo_hno y hy
    omega
  have hEK0_empty_of_ge :
      c.2.path.length ≥ a → EK₀ = ∅ := by
    intro hlen
    ext y
    constructor
    · intro hy
      have hn := hidxKlo_hno y hy
      have hyEK := (Finset.mem_sdiff.mp hy).1
      have hyK := (Finset.mem_filter.mp hyEK).2
      have hj := List.idxOf_lt_length_of_mem hyK
      omega
    · intro hy
      simp at hy
  have hOverlapHAll : ∀ x y, x ∈ EH → y ∈ EH →
      c.2.path.idxOf y = c.2.path.idxOf x + 1 →
      x ∈ Z ∧ x ≠ pin c := by
    intro x y hx hy hxy
    have hxE := (Finset.mem_filter.mp hx).1
    have hyE := (Finset.mem_filter.mp hy).1
    have hxH := (Finset.mem_filter.mp hx).2
    have hyH := (Finset.mem_filter.mp hy).2
    have hxD := hEdata x hxE
    have hyD := hEdata y hyE
    have hyidx := List.idxOf_lt_length_of_mem hyH
    let j : ℕ := c.2.path.idxOf y
    have hj : j < c.2.path.length := by simpa [j] using hyidx
    have hj0 : 1 ≤ j := by
      have hxidx := List.idxOf_lt_length_of_mem hxH
      dsimp [j]
      omega
    have hget : c.2.path[j] = y := by
      dsimp [j]
      exact List.getElem_idxOf hyidx
    let x' : V := c.2.path[j - 1]'(by omega)
    have hpair' : [x', y] <:+: c.2.path := by
      simpa [x', hget] using (local_pair_at hj0 hj)
    have hxidx : c.2.path.idxOf x < c.2.path.length :=
      List.idxOf_lt_length_of_mem hxH
    have hidxx : c.2.path.idxOf x = j - 1 := by
      dsimp [j]
      omega
    have hsame : c.2.path[j - 1] = c.2.path[c.2.path.idxOf x] := by
      apply (hHc.isPath.nodup.getElem_inj).mpr
      omega
    have hxval : x' = x := by
      dsimp [x']
      exact hsame.trans (List.getElem_idxOf hxidx)
    have hpair : [x, y] <:+: c.2.path := by
      simpa [hxval] using hpair'
    have hxpin := hHnotpin hxH
    have hxyasg : asg c x = some y := by
      have hcatpair : [x, y] <:+: (cat c).path :=
        hpair.trans List.infix_append_right
      have hpathasg :=
        (hcat_valid hcf).asg_eq_some_iff.mpr (Or.inr hcatpair)
      simpa [asg, hxpin] using hpathasg
    have hxR : x ∉ R := by
      intro hxR
      have hyQ' := mem_endQ_of_witness hinj himg hc₀ hcw hxR hxyasg
      exact hyD.2.1 hyQ'
    have hxZ : x ∈ Z := by
      apply Finset.mem_sdiff.mpr
      refine ⟨hxD.1, ?_⟩
      intro hxRQ
      rcases Finset.mem_union.mp hxRQ with hxR' | hxQ
      · exact hxR hxR'
      · exact hxD.2.1 hxQ
    exact ⟨hxZ, hxpin⟩
  let ZK : Finset V := Z ∩ EK₀
  let ZH : Finset V := Z ∩ EH₀
  let ZHall : Finset V := Z ∩ EH
  have hZKsub : ZK ⊆ Z := Finset.inter_subset_left
  have hZHsub : ZH ⊆ Z := Finset.inter_subset_left
  have hZHAllsub : ZHall ⊆ Z := Finset.inter_subset_left
  have hZKZHdis : Disjoint ZK ZH := by
    rw [Finset.disjoint_left]
    intro x hxK hxH
    have hxK' := (Finset.mem_inter.mp hxK).2
    have hxH' := (Finset.mem_inter.mp hxH).2
    have hxKpath := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxK').1).2
    have hxHpath := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxH').1).2
    exact (List.disjoint_iff_ne.mp hdisKH) x hxKpath x hxHpath rfl
  have hZKZHcard : ZK.card + ZH.card ≤ Z.card := by
    have hcard := Finset.card_le_card (Finset.union_subset hZKsub hZHsub)
    rw [Finset.card_union_of_disjoint hZKZHdis] at hcard
    exact hcard
  have hZKZHAll_dis : Disjoint ZK ZHall := by
    rw [Finset.disjoint_left]
    intro x hxK hxH
    have hxK' := (Finset.mem_inter.mp hxK).2
    have hxH' := (Finset.mem_inter.mp hxH).2
    have hxKpath := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxK').1).2
    have hxHpath := (Finset.mem_filter.mp hxH').2
    exact (List.disjoint_iff_ne.mp hdisKH) x hxKpath x hxHpath rfl
  have hZKZHAllcard : ZK.card + ZHall.card ≤ Z.card := by
    have hcard :=
      Finset.card_le_card (Finset.union_subset hZKsub hZHAllsub)
    rw [Finset.card_union_of_disjoint hZKZHAll_dis] at hcard
    exact hcard
  have hwindowKshort :
      c.2.path.length < a →
        2 * EK₀.card ≤
          (a - c.2.path.length) + 1 + ZK.card := by
    intro hshort
    let lo : ℕ :=
      max 1 (c.1.path.length + 1 - (a - c.2.path.length))
    have hlo : 1 ≤ lo := by
      dsimp [lo]
      omega
    have hw := local_path_window_bound c.1.path hKc.isPath.nodup EK₀ ZK rK
      (lo := lo) (hi := c.1.path.length) hlo
      (by
        intro y hy
        exact List.mem_toFinset.mpr
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
      (by
        intro y hy
        have hbase := hidxKlo_short hshort y hy
        dsimp [lo]
        by_cases h :
            1 ≤ c.1.path.length + 1 -
              (a - c.2.path.length)
        · rw [Nat.max_eq_right h]
          exact hbase
        · rw [Nat.max_eq_left (Nat.le_of_not_ge h)]
          omega)
      (by
        intro y hy
        exact hidxKhi y ((Finset.mem_sdiff.mp hy).1))
      (by
        intro x y hx hy hxy
        exact Finset.mem_inter.mpr ⟨
          (hOverlapK x y hx hy hxy).1, hx⟩)
    dsimp [lo] at hw
    omega
  have hEHempty_small :
      c.2.path.length ≤ 2 → EH = ∅ := by
    intro hlen
    ext y
    constructor
    · intro hy
      have hh := hidxHhi y hy
      omega
    · intro hy
      simp at hy
  have hwindowHshort :
      c.2.path.length ≥ 3 →
        2 * EH.card ≤ c.2.path.length - 1 + ZHall.card := by
    intro hlen
    have hw := local_path_window_bound c.2.path hHc.isPath.nodup EH ZHall rH
      (lo := 1) (hi := c.2.path.length - 2) (by omega)
      (by
        intro y hy
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hy).2)
      (by
        intro y hy
        omega)
      (by
        intro y hy
        exact hidxHhi y hy)
      (by
        intro x y hx hy hxy
        exact Finset.mem_inter.mpr ⟨
          (hOverlapHAll x y hx hy hxy).1, hx⟩)
    exact by omega
  have hwindowHlong :
      c.2.path.length > a →
        2 * EH₀.card ≤ a - 1 + ZH.card := by
    intro hlong
    have hw := local_path_window_bound c.2.path hHc.isPath.nodup EH₀ ZH rH
      (lo := c.2.path.length + 1 - a) (hi := c.2.path.length - 2) (by omega)
      (by
        intro y hy
        exact List.mem_toFinset.mpr
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
      (by
        intro y hy
        have hn := hidxHlo_hno y hy
        omega)
      (by
        intro y hy
        exact hidxHhi y ((Finset.mem_sdiff.mp hy).1))
      (by
        intro x y hx hy hxy
        exact Finset.mem_inter.mpr ⟨
          (hOverlapH x y hx hy hxy).1, hx⟩)
    exact by omega
  have hBcases : B.card = 1 ∨ B.card = 2 := by
    omega
  rcases hBcases with hB1 | hB2
  · have hpin_not_R := hpin_not_R_of_B1 hcw hwR hB1
    have hpin_fixed := hpin_fixed_of_B1 hcw hwR hB1
    have hpinU := hpin_mem hcf
    have hpinQorZ : pin c ∈ Q ∨ pin c ∈ Z := by
      by_cases hpQ : pin c ∈ Q
      · exact Or.inl hpQ
      · right
        apply Finset.mem_sdiff.mpr
        refine ⟨hpinU, ?_⟩
        intro hpRQ
        rcases Finset.mem_union.mp hpRQ with hpR | hpQ'
        · exact hpin_not_R hpR
        · exact hpQ hpQ'
    refine ⟨?_, ?_, ?_⟩
    · intro hlong
      have hno_both : ¬ (rK ∈ EK ∧ rH ∈ EH) := by
        intro hboth
        have hrKE : rK ∈ E := (Finset.mem_filter.mp hboth.1).1
        have hrHE : rH ∈ E := (Finset.mem_filter.mp hboth.2).1
        have hadjK : G.Adj w rK := (hEdata rK hrKE).2.2
        have hadjH : G.Adj w rH := (hEdata rH hrHE).2.2
        let c' : C :=
          (⟨c.2.path, c.1.cyc⟩, ⟨c.1.path, c.1.cyc⟩)
        have hdisHK : c.2.path.Disjoint c.1.path := by
          apply List.disjoint_iff_ne.mpr
          intro x hx y hy hxy
          exact (List.disjoint_iff_ne.mp hdisKH) y hy x hx hxy.symm
        have hnd' : (c.2.path ++ c.1.path).Nodup :=
          List.nodup_append'.mpr
            ⟨hHc.isPath.nodup, hKc.isPath.nodup, hdisHK⟩
        have hroots' :
            ((c').1.path.head? = some α ∧ (c').2.path.head? = some β) ∨
              ((c').1.path.head? = some β ∧ (c').2.path.head? = some α) := by
          rcases hrootsc with h | h
          · exact Or.inr ⟨h.2, h.1⟩
          · exact Or.inl ⟨h.2, h.1⟩
        have hend' :
            ∃ z, (c').1.path.getLast? = some z ∧
              G.Adj z α ∧ G.Adj z β := by
          rcases hrootsc with h | h
          · have hrKα : rK = α :=
              Option.some.inj (hrK.symm.trans h.1)
            have hrHβ : rH = β :=
              Option.some.inj (hrH.symm.trans h.2)
            exact ⟨w, by simpa [c'] using hcend,
              by simpa [hrKα] using hadjK,
              by simpa [hrHβ] using hadjH⟩
          · have hrKβ : rK = β :=
              Option.some.inj (hrK.symm.trans h.1)
            have hrHα : rH = α :=
              Option.some.inj (hrH.symm.trans h.2)
            exact ⟨w, by simpa [c'] using hcend,
              by simpa [hrHα] using hadjH,
              by simpa [hrKβ] using hadjK⟩
        have hcov' :
            (c.2.path ++ c.1.path).toFinset ∪ c.1.cyc.support = U := by
          calc
            (c.2.path ++ c.1.path).toFinset ∪ c.1.cyc.support =
                (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support := by
              simp only [List.toFinset_append]
              ac_rfl
            _ = U := hcovc
        have hc' : c' ∈ Fam := by
          dsimp [c', Fam, Good]
          exact ⟨hcyc.symm ▸ hHc, hKc, rfl, hlongc, hnd', hroots',
            hend', Or.inl hlong, hcov'⟩
        have hpin' : pin c' = w := by
          simp [pin, c', hcend]
        have hfree' : free c' = pin c := by
          simp [free, c', hpin_spec hcf]
        have hswap_asg :
            ∀ x, x ∉ R → x ≠ pin c → asg c' x = asg c x := by
          intro x hxR hxpin
          have hxw : x ≠ w := by
            intro hx
            exact hxR (by simpa [hx, hfree_spec hcf] using hwR)
          by_cases hxK : x ∈ c.1.path
          · have hlastne : c.1.path.getLast? ≠ some x := by
              intro hlx
              apply hxpin
              exact Option.some.inj (hlx.symm.trans (hpin_spec hcf))
            have hnxtne : nxt c.1.path x ≠ none := by
              intro hn
              rcases (nxt_eq_none_iff hKc.isPath.nodup).mp hn with hnot | hlast
              · exact hnot hxK
              · exact hlastne hlast
            cases hnext : nxt c.1.path x with
            | none => exact (hnxtne hnext).elim
            | some y =>
                have hpair := (nxt_eq_some_iff hKc.isPath.nodup).mp hnext
                have hpairC : [x, y] <:+: (cat c).path := by
                  change [x, y] <:+: c.1.path ++ c.2.path
                  exact hpair.trans List.infix_append_left
                have hpairC' : [x, y] <:+: (cat c').path := by
                  change [x, y] <:+: c.2.path ++ c.1.path
                  exact hpair.trans List.infix_append_right
                have hs := (hcat_valid hcf).asg_eq_some_iff.mpr
                  (Or.inr hpairC)
                have hs' := (hcat_valid hc').asg_eq_some_iff.mpr
                  (Or.inr hpairC')
                have hs₀ : asg c x = some y := by
                  simpa [asg, hxpin] using hs
                have hs₁ : asg c' x = some y := by
                  simpa [asg, hpin', hxw] using hs'
                exact hs₁.trans hs₀.symm
          · by_cases hxH : x ∈ c.2.path
            · have hlastne : c.2.path.getLast? ≠ some x := by
                intro hlx
                apply hxw
                exact Option.some.inj (hlx.symm.trans hcend)
              have hnxtne : nxt c.2.path x ≠ none := by
                intro hn
                rcases (nxt_eq_none_iff hHc.isPath.nodup).mp hn with hnot | hlast
                · exact hnot hxH
                · exact hlastne hlast
              cases hnext : nxt c.2.path x with
              | none => exact (hnxtne hnext).elim
              | some y =>
                  have hpair := (nxt_eq_some_iff hHc.isPath.nodup).mp hnext
                  have hpairC : [x, y] <:+: (cat c).path := by
                    change [x, y] <:+: c.1.path ++ c.2.path
                    exact hpair.trans List.infix_append_right
                  have hpairC' : [x, y] <:+: (cat c').path := by
                    change [x, y] <:+: c.2.path ++ c.1.path
                    exact hpair.trans List.infix_append_left
                  have hs := (hcat_valid hcf).asg_eq_some_iff.mpr
                    (Or.inr hpairC)
                  have hs' := (hcat_valid hc').asg_eq_some_iff.mpr
                    (Or.inr hpairC')
                  have hs₀ : asg c x = some y := by
                    simpa [asg, hxpin] using hs
                  have hs₁ : asg c' x = some y := by
                    simpa [asg, hpin', hxw] using hs'
                  exact hs₁.trans hs₀.symm
            · have hxpath : x ∉ (c.1.path ++ c.2.path) := by
                intro hxpath
                rcases List.mem_append.mp hxpath with h | h
                · exact hxK h
                · exact hxH h
              have hxpath' : x ∉ (c.2.path ++ c.1.path) := by
                intro hxpath
                rcases List.mem_append.mp hxpath with h | h
                · exact hxH h
                · exact hxK h
              by_cases hcy : c.1.cyc x = x
              · have hsupp : x ∉ (cat c).supp := by
                  intro hs
                  change x ∈
                    (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support at hs
                  rcases Finset.mem_union.mp hs with hs | hs
                  · exact hxpath (List.mem_toFinset.mp hs)
                  · exact (Equiv.Perm.mem_support.mp hs) hcy
                have hsupp' : x ∉ (cat c').supp := by
                  intro hs
                  change x ∈
                    (c.2.path ++ c.1.path).toFinset ∪ c.1.cyc.support at hs
                  rcases Finset.mem_union.mp hs with hs | hs
                  · exact hxpath' (List.mem_toFinset.mp hs)
                  · exact (Equiv.Perm.mem_support.mp hs) hcy
                have hs := (hcat_valid hcf).asg_eq_none_iff.mpr
                  (Or.inl hsupp)
                have hs' := (hcat_valid hc').asg_eq_none_iff.mpr
                  (Or.inl hsupp')
                simpa [asg, hpin', hxw, hxpin] using hs'.trans hs.symm
              · have hs := (hcat_valid hcf).asg_eq_some_iff.mpr
                  (Or.inl ⟨hcy, rfl⟩)
                have hs' := (hcat_valid hc').asg_eq_some_iff.mpr
                  (Or.inl ⟨hcy, rfl⟩)
                have hs₀ : asg c x = some (c.1.cyc x) := by
                  simpa [asg, hxpin] using hs
                have hs₁ : asg c' x = some (c.1.cyc x) := by
                  simpa [asg, hpin', hxw] using hs'
                exact hs₁.trans hs₀.symm
        have hpinR' : pin c ∈ R := by
          apply mem_endR_of_expose hc₀ (hfree_mem hc₀) hc'
            (hpin_mem hcf) hfree'
          intro x hx
          have hxR : x ∉ R := by
            intro hxR
            exact hx (Finset.mem_insert_of_mem hxR)
          have hxpin : x ≠ pin c := by
            intro hxp
            exact hx (by simp [hxp])
          exact (hswap_asg x hxR hxpin).trans
            (hcw.2.2 x hxR)
        exact hpin_not_R hpinR'
      have hEK0empty := hEK0_empty_of_ge (by omega)
      have hEK0card : EK₀.card = 0 := by simp [hEK0empty]
      have hwH := hwindowHlong hlong
      have hEKroot :
          rK ∉ EK → EK.card = EK₀.card := by
        intro hr
        have heq : EK = EK₀ := by
          ext y
          constructor
          · intro hy
            have hyne : y ≠ rK := by
              intro h
              exact hr (by simpa [h] using hy)
            exact Finset.mem_sdiff.mpr ⟨hy, by simp [hyne]⟩
          · intro hy
            exact (Finset.mem_sdiff.mp hy).1
        exact congrArg Finset.card heq
      have hEHroot :
          rH ∉ EH → EH.card = EH₀.card := by
        intro hr
        have heq : EH = EH₀ := by
          ext y
          constructor
          · intro hy
            have hyne : y ≠ rH := by
              intro h
              exact hr (by simpa [h] using hy)
            exact Finset.mem_sdiff.mpr ⟨hy, by simp [hyne]⟩
          · intro hy
            exact (Finset.mem_sdiff.mp hy).1
        exact congrArg Finset.card heq
      by_cases hrK : rK ∈ EK
      · by_cases hrH : rH ∈ EH
        · exact (hno_both ⟨hrK, hrH⟩).elim
        · have hEHcard' := hEHroot hrH
          have hZHcard : ZH.card ≤ Z.card :=
            Finset.card_le_card hZHsub
          have htot : 2 * E.card ≤ a - 1 + Z.card + 2 := by
            omega
          simpa [E, hB1] using htot
      · have hEKcard' := hEKroot hrK
        by_cases hrH : rH ∈ EH
        · have hZHcard : ZH.card ≤ Z.card :=
            Finset.card_le_card hZHsub
          have htot : 2 * E.card ≤ a - 1 + Z.card + 2 := by
            omega
          simpa [E, hB1] using htot
        · have hEHcard' := hEHroot hrH
          have hZHcard : ZH.card ≤ Z.card :=
            Finset.card_le_card hZHsub
          have htot : 2 * E.card ≤ a - 1 + Z.card + 2 := by
            omega
          simpa [E, hB1] using htot
    · intro hshort
      rcases hpinQorZ with hpQ | hpZ
      · have hidxKhiQ :
            ∀ y ∈ EK₀,
              c.1.path.idxOf y + 1 ≤ c.1.path.length - 1 := by
          intro y hy
          have hyEK := (Finset.mem_sdiff.mp hy).1
          have hyE := (Finset.mem_filter.mp hyEK).1
          have hyK := (Finset.mem_filter.mp hyEK).2
          have hyD := hEdata y hyE
          have hyne : y ≠ pin c := by
            intro heq
            apply hyD.2.1
            simpa [heq] using hpQ
          have hj := List.idxOf_lt_length_of_mem hyK
          have hjne : c.1.path.idxOf y ≠ c.1.path.length - 1 := by
            intro heq
            have hidxeq : c.1.path.idxOf y =
                c.1.path.idxOf (pin c) := by
              rw [hidxKlast]
              exact heq
            exact hyne ((List.idxOf_inj hyK).mp hidxeq)
          have hjhi := hidxKhi y hyEK
          omega
        have hwindowKshortQ :
            c.2.path.length < a →
              2 * EK₀.card ≤
                (a - c.2.path.length) + ZK.card := by
          intro hlt
          let lo : ℕ :=
            max 1 (c.1.path.length + 1 -
              (a - c.2.path.length))
          have hlo : 1 ≤ lo := by
            dsimp [lo]
            omega
          have hw := local_path_window_bound c.1.path hKc.isPath.nodup
            EK₀ ZK rK (lo := lo) (hi := c.1.path.length - 1) hlo
            (by
              intro y hy
              exact List.mem_toFinset.mpr
                (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
            (by
              intro y hy
              have hbase := hidxKlo_short hlt y hy
              dsimp [lo]
              by_cases h :
                  1 ≤ c.1.path.length + 1 -
                    (a - c.2.path.length)
              · rw [Nat.max_eq_right h]
                exact hbase
              · rw [Nat.max_eq_left (Nat.le_of_not_ge h)]
                omega)
            (by
              intro y hy
              exact hidxKhiQ y hy)
            (by
              intro x y hx hy hxy
              exact Finset.mem_inter.mpr ⟨
                (hOverlapK x y hx hy hxy).1, hx⟩)
          dsimp [lo] at hw
          omega
        by_cases hsmall : c.2.path.length ≤ 2
        · have hEHempty := hEHempty_small hsmall
          have hEHcard : EH.card = 0 := by simp [hEHempty]
          have hlt : c.2.path.length < a := by omega
          have hwK := hwindowKshortQ hlt
          have hZKcard : ZK.card ≤ Z.card :=
            Finset.card_le_card hZKsub
          have hEK2 : 2 * EK.card ≤ 2 * EK₀.card + 2 := by
            omega
          have htot : 2 * E.card ≤ a + Z.card + 1 := by
            calc
              2 * E.card ≤ 2 * EK.card + 2 * EH.card := hEcard
              _ = 2 * EK.card := by simp [hEHcard]
              _ ≤ 2 * EK₀.card + 2 := hEK2
              _ ≤ (a - c.2.path.length) + ZK.card + 2 := by
                omega
              _ ≤ a + Z.card + 1 := by
                have hpathpos : 1 ≤ c.2.path.length :=
                  hHc.isPath.length_pos
                omega
          simpa [E, hB1] using htot
        · have hlen3 : 3 ≤ c.2.path.length := by omega
          by_cases heq : c.2.path.length = a
          · have hEK0empty := hEK0_empty_of_ge (by omega)
            have hEK0card : EK₀.card = 0 := by simp [hEK0empty]
            have hwH := hwindowHshort hlen3
            have hZHcard : ZHall.card ≤ Z.card :=
              Finset.card_le_card hZHAllsub
            have htot : 2 * E.card ≤ a + Z.card + 1 := by
              omega
            simpa [E, hB1] using htot
          · have hlt : c.2.path.length < a := by omega
            have hwK := hwindowKshortQ hlt
            have hwH := hwindowHshort hlen3
            have htot : 2 * E.card ≤ a + Z.card + 1 := by
              omega
            simpa [E, hB1] using htot
      · let Z' : Finset V := Z \ {pin c}
        let ZK' : Finset V := Z' ∩ EK₀
        let ZHall' : Finset V := Z' ∩ EH
        have hZcard : Z'.card + 1 = Z.card := by
          dsimp [Z']
          rw [Finset.sdiff_singleton_eq_erase,
            Finset.card_erase_of_mem hpZ]
          have hzpos : 1 ≤ Z.card :=
            Finset.card_pos.mpr ⟨pin c, hpZ⟩
          omega
        have hZKsub' : ZK' ⊆ Z' := Finset.inter_subset_left
        have hZHallsub' : ZHall' ⊆ Z' := Finset.inter_subset_left
        have hZdis' : Disjoint ZK' ZHall' := by
          rw [Finset.disjoint_left]
          intro x hxK hxH
          have hxK' := (Finset.mem_inter.mp hxK).2
          have hxH' := (Finset.mem_inter.mp hxH).2
          have hxKpath :=
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxK').1).2
          have hxHpath := (Finset.mem_filter.mp hxH').2
          exact (List.disjoint_iff_ne.mp hdisKH) x hxKpath x hxHpath rfl
        have hZcard' : ZK'.card + ZHall'.card ≤ Z'.card := by
          have hcard :=
            Finset.card_le_card (Finset.union_subset hZKsub' hZHallsub')
          rw [Finset.card_union_of_disjoint hZdis'] at hcard
          exact hcard
        have hwindowKshortZ :
            c.2.path.length < a →
              2 * EK₀.card ≤
                (a - c.2.path.length) + 1 + ZK'.card := by
          intro hlt
          let lo : ℕ :=
            max 1 (c.1.path.length + 1 -
              (a - c.2.path.length))
          have hlo : 1 ≤ lo := by
            dsimp [lo]
            omega
          have hw := local_path_window_bound c.1.path hKc.isPath.nodup
            EK₀ ZK' rK (lo := lo) (hi := c.1.path.length) hlo
            (by
              intro y hy
              exact List.mem_toFinset.mpr
                (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
            (by
              intro y hy
              have hbase := hidxKlo_short hlt y hy
              dsimp [lo]
              by_cases h :
                  1 ≤ c.1.path.length + 1 -
                    (a - c.2.path.length)
              · rw [Nat.max_eq_right h]
                exact hbase
              · rw [Nat.max_eq_left (Nat.le_of_not_ge h)]
                omega)
            (by
              intro y hy
              exact hidxKhi y ((Finset.mem_sdiff.mp hy).1))
            (by
              intro x y hx hy hxy
              have hxy' := hOverlapK x y hx hy hxy
              exact Finset.mem_inter.mpr ⟨
                Finset.mem_sdiff.mpr ⟨hxy'.1, by simpa using hxy'.2⟩, hx⟩)
          dsimp [lo] at hw
          omega
        have hwindowHshortZ :
            c.2.path.length ≥ 3 →
              2 * EH.card ≤ c.2.path.length - 1 + ZHall'.card := by
          intro hlen
          have hw := local_path_window_bound c.2.path hHc.isPath.nodup
            EH ZHall' rH (lo := 1) (hi := c.2.path.length - 2) (by omega)
            (by
              intro y hy
              exact List.mem_toFinset.mpr (Finset.mem_filter.mp hy).2)
            (by
              intro y hy
              omega)
            (by
              intro y hy
              exact hidxHhi y hy)
            (by
              intro x y hx hy hxy
              have hxy' := hOverlapHAll x y hx hy hxy
              exact Finset.mem_inter.mpr ⟨
                Finset.mem_sdiff.mpr ⟨hxy'.1, by simpa using hxy'.2⟩, hx⟩)
          exact by omega
        by_cases hsmall : c.2.path.length ≤ 2
        · have hEHempty := hEHempty_small hsmall
          have hEHcard : EH.card = 0 := by simp [hEHempty]
          have hlt : c.2.path.length < a := by omega
          have hwK := hwindowKshortZ hlt
          have hZKcard : ZK'.card ≤ Z'.card :=
            Finset.card_le_card hZKsub'
          have hEK2 : 2 * EK.card ≤ 2 * EK₀.card + 2 := by
            omega
          have htot : 2 * E.card ≤ a + Z.card + 1 := by
            calc
              2 * E.card ≤ 2 * EK.card + 2 * EH.card := hEcard
              _ = 2 * EK.card := by simp [hEHcard]
              _ ≤ 2 * EK₀.card + 2 := hEK2
              _ ≤ (a - c.2.path.length) + 1 + Z'.card + 2 := by
                omega
              _ ≤ a + Z.card + 1 := by
                have hpathpos : 1 ≤ c.2.path.length :=
                  hHc.isPath.length_pos
                omega
          simpa [E, hB1] using htot
        · have hlen3 : 3 ≤ c.2.path.length := by omega
          by_cases heq : c.2.path.length = a
          · have hEK0empty := hEK0_empty_of_ge (by omega)
            have hEK0card : EK₀.card = 0 := by simp [hEK0empty]
            have hwH := hwindowHshortZ hlen3
            have hZHallcard : ZHall'.card ≤ Z'.card :=
              Finset.card_le_card hZHallsub'
            have htot : 2 * E.card ≤ a + Z.card + 1 := by
              omega
            simpa [E, hB1] using htot
          · have hlt : c.2.path.length < a := by omega
            have hwK := hwindowKshortZ hlt
            have hwH := hwindowHshort hlen3
            have htot : 2 * E.card ≤ a + Z.card + 1 := by
              omega
            simpa [E, hB1] using htot
    · intro hb2
      omega
  · refine ⟨?_, ?_, ?_⟩
    · intro hlong
      have hEK0empty := hEK0_empty_of_ge (by omega)
      have hEK0card : EK₀.card = 0 := by simp [hEK0empty]
      have hwH := hwindowHlong hlong
      have hZHcard : ZH.card ≤ Z.card :=
        Finset.card_le_card hZHsub
      have htot : 2 * E.card ≤ a - 1 + Z.card + 4 := by
        omega
      simpa [E, hB2] using htot
    · intro hshort
      by_cases hsmall : c.2.path.length ≤ 2
      · have hEHempty := hEHempty_small hsmall
        have hEHcard : EH.card = 0 := by simp [hEHempty]
        have hlt : c.2.path.length < a := by omega
        have hwK := hwindowKshort hlt
        have hZKcard : ZK.card ≤ Z.card :=
          Finset.card_le_card hZKsub
        have hEK2 : 2 * EK.card ≤ 2 * EK₀.card + 2 := by
          omega
        have htot : 2 * E.card ≤ a + Z.card + 2 := by
          calc
            2 * E.card ≤ 2 * EK.card + 2 * EH.card := hEcard
            _ = 2 * EK.card := by simp [hEHcard]
            _ ≤ 2 * EK₀.card + 2 := hEK2
            _ ≤ (a - c.2.path.length) + 1 + ZK.card + 2 := by
              omega
            _ ≤ a + Z.card + 2 := by
              have hpathpos : 1 ≤ c.2.path.length :=
                hHc.isPath.length_pos
              omega
        simpa [E, hB2] using htot
      · have hlen3 : 3 ≤ c.2.path.length := by omega
        by_cases heq : c.2.path.length = a
        · have hEK0empty := hEK0_empty_of_ge (by omega)
          have hEK0card : EK₀.card = 0 := by simp [hEK0empty]
          have hwH := hwindowHshort hlen3
          have hZHcard : ZHall.card ≤ Z.card :=
            Finset.card_le_card hZHAllsub
          have htot : 2 * E.card ≤ a + Z.card + 2 := by
            omega
          simpa [E, hB2] using htot
        · have hlt : c.2.path.length < a := by omega
          have hwK := hwindowKshort hlt
          have hwH := hwindowHshort hlen3
          have htot : 2 * E.card ≤ a + Z.card + 2 := by
            omega
          simpa [E, hB2] using htot
    · intro hb2 hlong heq
      have hEK0empty := hEK0_empty_of_ge (by omega)
      have hEK0card : EK₀.card = 0 := by simp [hEK0empty]
      have hwH := hwindowHlong hlong
      have hZHcard : ZH.card ≤ Z.card :=
        Finset.card_le_card hZHsub
      have heqE : 2 * E.card = a - 1 + Z.card + 4 := by
        simpa [E] using heq
      have hZHcard_eq : ZH.card = Z.card := by
        omega
      have hZH_eq : ZH = Z :=
        Finset.eq_of_subset_of_card_le hZHsub (by omega)
      have hheadD : c.2.path.head?.getD v = rH := by
        simp [hrH]
      intro z hz
      have hzZH : z ∈ ZH := by
        rw [hZH_eq]
        exact hz
      have hzEH₀ : z ∈ EH₀ := (Finset.mem_inter.mp hzZH).2
      simpa [E, EH, EH₀, hheadD] using hzEH₀

end Papers.arxiv_2612_09406
