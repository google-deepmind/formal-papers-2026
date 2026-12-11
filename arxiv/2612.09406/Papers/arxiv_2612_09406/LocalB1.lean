module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2612_09406.LocalBShared

/-! Setup and switching lemmas for Lemma 6.1(b). -/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

/-- Lemma 6.1(b): no two-path configuration on `U` satisfies (i) or (ii). -/
theorem local_b_setup (hG : G.IsOriented) {d a : ℕ} (_ha : 3 ≤ a) {U A Y : Finset V}
    (_hA : A ⊆ U) (_hY : Y ⊆ U) (_hU : #U + a + 1 ≤ 2 * d)
    (hdeg : CommonDeg G d a U A Y) {K H : List V}
    {τ : Perm V} (hK : G.IsDirectedPath K) (hH : G.IsDirectedPath H) (hKH : (K ++ H).Nodup)
    (hτ : IsArcPerm G τ) (hτl : LongCycles a τ) (hfix : ∀ x ∈ K ++ H, τ x = x)
    (hcov : (K ++ H).toFinset ∪ τ.support = U) {α β v : V} (hα : α ∈ A) (hβ : β ∈ Y)
    (hroots : (K.head? = some α ∧ H.head? = some β) ∨ (K.head? = some β ∧ H.head? = some α))
    (hv : K.getLast? = some v) (hvα : G.Adj v α) (hvβ : G.Adj v β)
    (hcase : a < K.length ∨
      (K.head? = some α ∧ ∃ x γ, [x, γ] <:+: K ∧ γ ∈ Y ∧ G.Adj x β)) :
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
    LocalBSetup (G := G) d a U Y α β v c₀ pin free cat asg Fam R Q B I Z := by
  classical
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
  have hc₀ : c₀ ∈ Fam := by
    dsimp [Fam, Good, c₀]
    refine ⟨?_, ?_, rfl, hτl, hKH, hroots, ?_, hcase, ?_⟩
    · exact ⟨hK, hτ, fun x hx => hfix x (by simp [hx])⟩
    · exact ⟨hH, hτ, fun x hx => hfix x (by simp [hx])⟩
    · exact ⟨v, hv, hvα, hvβ⟩
    · simpa [c₀] using hcov
  have hgood_parts {c : C} (hc : c ∈ Fam) :
      c.1.Valid G ∧ c.2.Valid G ∧ c.1.cyc = c.2.cyc ∧
        LongCycles a c.1.cyc ∧
        (c.1.path ++ c.2.path).Nodup ∧
        ((c.1.path.head? = some α ∧ c.2.path.head? = some β) ∨
          (c.1.path.head? = some β ∧ c.2.path.head? = some α)) ∧
        (∃ z, c.1.path.getLast? = some z ∧ G.Adj z α ∧ G.Adj z β) ∧
        (a < c.1.path.length ∨
          (c.1.path.head? = some α ∧
            ∃ x γ, [x, γ] <:+: c.1.path ∧ γ ∈ Y ∧ G.Adj x β)) ∧
        (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support = U := by
    simpa [Fam, Good] using hc
  have hcat_valid {c : C} (hc : c ∈ Fam) : (cat c).Valid G := by
    rcases hgood_parts hc with
      ⟨hKc, hHc, hcyceq, hlongc, hKHc, hrootsc, hendc, hcasec, hcovc⟩
    have hKn : c.1.path ≠ [] := hKc.isPath.ne_nil
    have hHn : c.2.path ≠ [] := hHc.isPath.ne_nil
    have hdis : c.1.path.Disjoint c.2.path :=
      (List.nodup_append'.mp hKHc).2.2
    have hheadH : ∃ r, c.2.path.head? = some r := by
      rcases hrootsc with h | h
      · exact ⟨β, h.2⟩
      · exact ⟨α, h.2⟩
    obtain ⟨r, hr⟩ := hheadH
    have hlastK : c.1.path.getLast? = some (c.1.path.getLast hKn) :=
      List.getLast?_eq_some_getLast hKn
    have hlastH : c.2.path.getLast? = some (c.2.path.getLast hHn) :=
      List.getLast?_eq_some_getLast hHn
    have hz : G.Adj (c.1.path.getLast hKn) α ∧
        G.Adj (c.1.path.getLast hKn) β := by
      rcases hendc with ⟨z, hz, hza, hzb⟩
      have heq : z = c.1.path.getLast hKn := Option.some.inj (hz.symm.trans hlastK)
      simpa [heq] using And.intro hza hzb
    have hheadval : c.2.path.head hHn = r :=
      Option.some.inj ((List.head?_eq_some_head hHn).symm.trans hr)
    have hadj : G.Adj (c.1.path.getLast hKn) r := by
      rcases hrootsc with h | h
      · have hrβ : r = β := Option.some.inj (hr.symm.trans h.2)
        simpa [hrβ] using hz.2
      · have hrα : r = α := Option.some.inj (hr.symm.trans h.2)
        simpa [hrα] using hz.1
    refine ⟨?_, ?_, ?_⟩
    · apply (isDirectedPath_append hKn hHn).2
      exact ⟨hKc.isPath, hHc.isPath, hdis, by
        simpa [hlastK, hheadval] using hadj⟩
    · exact hcyceq ▸ hKc.arc
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hKc.fix x (by simpa using hx)
      · exact hcyceq ▸ hHc.fix x (by simpa using hx)
  have hcat_supp {c : C} (hc : c ∈ Fam) : (cat c).supp = U := by
    rcases hgood_parts hc with ⟨_, _, hcyceq, _, _, _, _, _, hcovc⟩
    change (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support = U
    exact hcovc
  have hpin_spec {c : C} (hc : c ∈ Fam) :
      c.1.path.getLast? = some (pin c) := by
    have hn := (hgood_parts hc).1.isPath.ne_nil
    change c.1.path.getLast? = some (c.1.path.getLast?.getD v)
    rw [List.getLast?_eq_some_getLast hn]
    rfl
  have hfree_spec {c : C} (hc : c ∈ Fam) :
      c.2.path.getLast? = some (free c) := by
    have hn := (hgood_parts hc).2.1.isPath.ne_nil
    change c.2.path.getLast? = some (c.2.path.getLast?.getD v)
    rw [List.getLast?_eq_some_getLast hn]
    rfl
  have hcat_head {c : C} (hc : c ∈ Fam) :
      (cat c).path.head? = c.1.path.head? := by
    have hn := (hgood_parts hc).1.isPath.ne_nil
    exact List.head?_append_of_ne_nil c.1.path hn
  have hcat_last {c : C} (hc : c ∈ Fam) :
      (cat c).path.getLast? = some (free c) := by
    have hn := (hgood_parts hc).2.1.isPath.ne_nil
    change (c.1.path ++ c.2.path).getLast? = some (free c)
    rw [List.getLast?_append_of_ne_nil c.1.path hn]
    exact hfree_spec hc
  have hpin_mem {c : C} (hc : c ∈ Fam) : pin c ∈ U := by
    have hmem : pin c ∈ c.1.path := by
      have heq : c.1.path.getLast (hgood_parts hc).1.isPath.ne_nil = pin c :=
        Option.some.inj ((List.getLast?_eq_some_getLast
          (hgood_parts hc).1.isPath.ne_nil).symm.trans (hpin_spec hc))
      rw [← heq]
      exact List.getLast_mem _
    have hmem' : pin c ∈ (cat c).supp := by
      change pin c ∈ (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (by
        simpa [List.mem_append] using Or.inl hmem))
    simpa [hcat_supp hc] using hmem'
  have hfree_mem {c : C} (hc : c ∈ Fam) : free c ∈ U := by
    have hmem : free c ∈ c.2.path := by
      have heq : c.2.path.getLast (hgood_parts hc).2.1.isPath.ne_nil = free c :=
        Option.some.inj ((List.getLast?_eq_some_getLast
          (hgood_parts hc).2.1.isPath.ne_nil).symm.trans (hfree_spec hc))
      rw [← heq]
      exact List.getLast_mem _
    have hmem' : free c ∈ (cat c).supp := by
      change free c ∈ (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (by
        simpa [List.mem_append] using Or.inr hmem))
    simpa [hcat_supp hc] using hmem'
  have hpin_ne_free {c : C} (hc : c ∈ Fam) : pin c ≠ free c := by
    intro heq
    have hpm : pin c ∈ c.1.path := by
      have heq' : c.1.path.getLast (hgood_parts hc).1.isPath.ne_nil = pin c :=
        Option.some.inj ((List.getLast?_eq_some_getLast
          (hgood_parts hc).1.isPath.ne_nil).symm.trans (hpin_spec hc))
      rw [← heq']
      exact List.getLast_mem _
    have hfm : free c ∈ c.2.path := by
      have heq' : c.2.path.getLast (hgood_parts hc).2.1.isPath.ne_nil = free c :=
        Option.some.inj ((List.getLast?_eq_some_getLast
          (hgood_parts hc).2.1.isPath.ne_nil).symm.trans (hfree_spec hc))
      rw [← heq']
      exact List.getLast_mem _
    have hdis := (List.nodup_append'.mp (hgood_parts hc).2.2.2.2.1).2.2
    exact hdis hpm (heq ▸ hfm)
  have hcat_pin_asg {c : C} (hc : c ∈ Fam) :
      (cat c).asg (pin c) = some (c.2.path.head (hgood_parts hc).2.1.isPath.ne_nil) := by
    have hKn := (hgood_parts hc).1.isPath.ne_nil
    have hHn := (hgood_parts hc).2.1.isPath.ne_nil
    have hHpos := (hgood_parts hc).2.1.isPath.length_pos
    have hj0 : 1 ≤ c.1.path.length := by
      have hpos := (hgood_parts hc).1.isPath.length_pos
      omega
    have hj : c.1.path.length < (c.1.path ++ c.2.path).length := by
      have hpos := (hgood_parts hc).2.1.isPath.length_pos
      simp only [List.length_append]
      omega
    have hp := local_pair_at (L := c.1.path ++ c.2.path) hj0 hj
    have hlastidx : c.1.path.length - 1 < c.1.path.length := by omega
    have hlastidx' : c.1.path.length - 1 <
        (c.1.path ++ c.2.path).length := by omega
    have hpinopt : c.1.path[c.1.path.length - 1]? = some (pin c) := by
      simpa [List.getLast?_eq_getElem?, hlastidx] using hpin_spec hc
    rw [List.getElem?_eq_getElem hlastidx] at hpinopt
    have hpinval : c.1.path[c.1.path.length - 1] = pin c := Option.some.inj hpinopt
    have hheadval : c.2.path[0] =
        c.2.path.head hHn := by
      rw [List.head_eq_getElem_zero hHn]
    have hleft : (c.1.path ++ c.2.path)[c.1.path.length - 1]'hlastidx' =
        c.1.path[c.1.path.length - 1] := List.getElem_append_left hlastidx
    have hright : (c.1.path ++ c.2.path)[c.1.path.length]'hj =
        c.2.path[0]'(by omega) := by
      convert List.getElem_append_right (as := c.1.path) (bs := c.2.path)
        (i := c.1.path.length) le_rfl using 1; simp
    have hp' : [pin c, c.2.path.head hHn] <:+: c.1.path ++ c.2.path := by
      simpa [hpinval, hheadval, hleft, hright] using hp
    exact (hcat_valid hc).asg_eq_some_iff.mpr (Or.inr hp')
  have hasg_some_cat {c : C} (hc : c ∈ Fam) {x y : V}
      (hxy : asg c x = some y) : (cat c).asg x = some y := by
    have hxp : x ≠ pin c := by
      intro hxp
      subst x
      simp [asg] at hxy
    simpa [asg, hxp] using hxy
  have hasg_source_ne_pin {c : C} (hc : c ∈ Fam) {x y : V}
      (hxy : asg c x = some y) : x ≠ pin c := by
    intro hxp
    subst x
    simp [asg] at hxy
  have hroot_image_iff {c : C} (hc : c ∈ Fam) {y : V} :
      (∃ x, asg c x = some y) ↔ y ∈ U ∧ y ≠ α ∧ y ≠ β := by
    constructor
    · rintro ⟨x, hxy⟩
      have hxy' := hasg_some_cat hc hxy
      have himg' := (hcat_valid hc).exists_asg_eq_some_iff.mp ⟨x, hxy'⟩
      have hyU : y ∈ U := by
        simpa [hcat_supp hc] using himg'.1
      have hyhead : (cat c).path.head? ≠ some y := himg'.2
      rcases hgood_parts hc with
        ⟨_, hHc, _, _, _, hroots, _, _, _⟩
      have hHn := hHc.isPath.ne_nil
      have hpin_root {r : V} (hr : c.2.path.head? = some r) :
          (cat c).asg (pin c) = some r := by
        have hhead : c.2.path.head hHn = r :=
          Option.some.inj ((List.head?_eq_some_head hHn).symm.trans hr)
        simpa [hhead] using hcat_pin_asg hc
      have hyα : y ≠ α := by
        intro hya
        rcases hroots with h | h
        · apply hyhead
          simp [hcat_head hc, h.1, hya]
        · have hpin : (cat c).asg (pin c) = some y := by
            simpa [hya] using hpin_root h.2
          have hxp : x = pin c := (hcat_valid hc).asg_inj hxy' hpin
          exact hasg_source_ne_pin hc hxy hxp
      have hyβ : y ≠ β := by
        intro hyb
        rcases hroots with h | h
        · have hpin : (cat c).asg (pin c) = some y := by
            simpa [hyb] using hpin_root h.2
          have hxp : x = pin c := (hcat_valid hc).asg_inj hxy' hpin
          exact hasg_source_ne_pin hc hxy hxp
        · apply hyhead
          simp [hcat_head hc, h.1, hyb]
      exact ⟨hyU, hyα, hyβ⟩
    · rintro ⟨hyU, hyα, hyβ⟩
      have hyhead : (cat c).path.head? ≠ some y := by
        rw [hcat_head hc]
        rcases hgood_parts hc with
          ⟨_, _, _, _, _, hroots, _, _, _⟩
        rcases hroots with h | h
        · intro hh
          exact hyα (Option.some.inj (hh.symm.trans h.1))
        · intro hh
          exact hyβ (Option.some.inj (hh.symm.trans h.1))
      obtain ⟨x, hxy⟩ := (hcat_valid hc).exists_asg_eq_some_iff.mpr
        ⟨by simpa [hcat_supp hc] using hyU, hyhead⟩
      have hxp : x ≠ pin c := by
        intro hxp
        subst x
        have hpin := hcat_pin_asg hc
        rcases hgood_parts hc with
          ⟨_, hHc, _, _, _, hroots, _, _, _⟩
        have hHn := hHc.isPath.ne_nil
        have hhead2 : ∀ {r : V}, c.2.path.head? = some r →
            c.2.path.head hHn = r := by
          intro r hr
          exact Option.some.inj ((List.head?_eq_some_head hHn).symm.trans hr)
        rcases hroots with h | h
        · have hh : c.2.path.head hHn = β := hhead2 h.2
          have hpin' : (cat c).asg (pin c) = some β := by
            simpa [hh] using hpin
          exact hyβ (Option.some.inj (hxy.symm.trans hpin'))
        · have hh : c.2.path.head hHn = α := hhead2 h.2
          have hpin' : (cat c).asg (pin c) = some α := by
            simpa [hh] using hpin
          exact hyα (Option.some.inj (hxy.symm.trans hpin'))
      refine ⟨x, ?_⟩
      simpa [asg, hxp] using hxy
  have hinj : ∀ c ∈ Fam, ∀ x x' y, asg c x = some y → asg c x' = some y → x = x' := by
    intro c hc x x' y hxy hxy'
    apply (hcat_valid hc).asg_inj
    · exact hasg_some_cat hc hxy
    · exact hasg_some_cat hc hxy'
  have himg : ∀ c ∈ Fam, ∀ y, (∃ x, asg c x = some y) ↔
      (∃ x, asg c₀ x = some y) := by
    intro c hc y
    rw [hroot_image_iff hc, hroot_image_iff hc₀]
  let R : Finset V := endR (fun c : C => asg c) free Fam U c₀
  let Q : Finset V := endQ (fun c : C => asg c) free Fam U c₀
  have hRqual : Qualifies (fun c : C => asg c) free Fam U c₀ R := by
    apply endR_qualifies hc₀
    exact hfree_mem hc₀
  have hRsub : R ⊆ U := by
    exact endR_subset
  have hRmem : free c₀ ∈ R := hRqual.2.1
  have hQsub : Q ⊆ U := by
    intro y hy
    have hy' : ∃ x ∈ R, asg c₀ x = some y := by
      simpa [Q, endQ] using (Finset.mem_filter.mp hy).2
    rcases hy' with ⟨x, _, hxy⟩
    have himg' := (hroot_image_iff (c := c₀) hc₀ (y := y)).mp ⟨x, hxy⟩
    exact himg'.1
  have hws : IsWitness (fun c : C => asg c) free Fam U c₀ c₀ (free c₀) :=
    isWitness_ref hc₀
  have hfree_asg_none {c : C} (hc : c ∈ Fam) :
      asg c (free c) = none := by
    rw [show asg c (free c) = if free c = pin c then none else
      (cat c).asg (free c) by rfl]
    rw [ite_eq_right (Ne.symm (hpin_ne_free hc))]
    exact (hcat_valid hc).asg_eq_none_iff.mpr (Or.inr (hcat_last hc))
  let B : Finset V := R.filter (fun x => asg c₀ x = none)
  have hBsub : B ⊆ {pin c₀, free c₀} := by
    intro x hx
    have hxR := (Finset.mem_filter.mp hx).1
    have hxnone := (Finset.mem_filter.mp hx).2
    by_cases hxp : x = pin c₀
    · simp [hxp]
    · have hcatnone : (cat c₀).asg x = none := by
        simpa [asg, hxp] using hxnone
      rcases (hcat_valid hc₀).asg_eq_none_iff.mp hcatnone with hxout | hxlast
      · have hxU : x ∈ (cat c₀).supp := by
          simpa [hcat_supp hc₀] using hRsub hxR
        exact (hxout hxU).elim
      · have hxfree : x = free c₀ := by
          exact Option.some.inj (hxlast.symm.trans (hcat_last hc₀))
        simp [hxfree]
  have hBcard_bounds : 1 ≤ B.card ∧ B.card ≤ 2 := by
    have hfreeB : free c₀ ∈ B := by
      exact Finset.mem_filter.mpr ⟨hRmem, by
        exact hfree_asg_none hc₀⟩
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨free c₀, hfreeB⟩)
    · exact (Finset.card_le_card hBsub).trans
        (by simpa using (Finset.card_insert_le (pin c₀) ({free c₀} : Finset V)))
  have hcardR : R.card = B.card + Q.card := by
    exact card_endR_eq hinj himg hc₀ hws
  let I : Finset V := R ∩ Q
  let Z : Finset V := U \ (R ∪ Q)
  have hcardU : U.card + I.card = 2 * Q.card + B.card + Z.card := by
    have hRQ : R ∪ Q ⊆ U := Finset.union_subset hRsub hQsub
    have hpart := Finset.card_sdiff_add_card U (R ∪ Q)
    have hpart' : Z.card + (R ∪ Q).card = U.card := by
      simpa [Z, Finset.union_eq_left.mpr hRQ] using hpart
    have hunion := Finset.card_union_add_card_inter R Q
    have hunion' : (R ∪ Q).card + I.card = R.card + Q.card := by
      simpa [I] using hunion
    omega
  have hpin_adj {c : C} (hc : c ∈ Fam) :
      G.Adj (pin c) α ∧ G.Adj (pin c) β := by
    rcases hgood_parts hc with ⟨_, _, _, _, _, _, hend, _, _⟩
    rcases hend with ⟨z, hz, hza, hzb⟩
    have hzeq : z = pin c := Option.some.inj (hz.symm.trans (hpin_spec hc))
    simpa [hzeq] using And.intro hza hzb
  have hpin_heads {c : C} (hc : c ∈ Fam) :
      ∀ r, c.1.path.head? = some r → G.Adj (pin c) r := by
    intro r hr
    rcases hgood_parts hc with
      ⟨_, _, _, _, _, hroots, _, _, _⟩
    rcases hroots with h | h
    · have hr' : r = α := Option.some.inj (hr.symm.trans h.1)
      simpa [hr'] using (hpin_adj hc).1
    · have hr' : r = β := Option.some.inj (hr.symm.trans h.1)
      simpa [hr'] using (hpin_adj hc).2
  have hαβ : α ≠ β := by
    intro hab
    rcases hroots with h | h
    · have hKm : α ∈ K := by
        exact List.mem_of_mem_head? (by simp [h.1])
      have hHm : α ∈ H := by
        exact List.mem_of_mem_head? (by simp [hab, h.2])
      exact (List.nodup_append'.mp hKH).2.2 hKm hHm
    · have hKm : β ∈ K := by
        exact List.mem_of_mem_head? (by simp [h.1])
      have hHm : β ∈ H := by
        exact List.mem_of_mem_head? (by simp [hab, h.2])
      exact (List.nodup_append'.mp hKH).2.2 hKm hHm
  have hdegR : ∀ w ∈ R, d ≤ #((U).filter (G.Adj w)) := by
    intro w hw
    obtain ⟨c, hc⟩ := exists_isWitness (asg := asg) (fe := free)
      (Fam := Fam) (El := U) (c₀ := c₀) hc₀ (hfree_mem hc₀) hw
    have hcf : c ∈ Fam := hc.1
    have hcend : c.2.path.getLast? = some w := by
      rw [hfree_spec hcf, hc.2.1]
    rcases hgood_parts hcf with
      ⟨hKc, hHc, hcyc, hlongc, hKHc, hrootsc, hendc, hcasec, hcovc⟩
    have hcatV := hcat_valid hcf
    have hcatS := hcat_supp hcf
    have hcatE := hcat_last hcf
    have hcatL : LongCycles a (cat c).cyc := by
      simpa [cat] using hlongc
    have hrootcat : (cat c).path.head? = c.1.path.head? := hcat_head hcf
    rcases hcasec with hlong | hcaseii
    · let sclose : Sys V := ⟨c.2.path, c.1.closePerm⟩
      have hheadadj : ∀ r, c.1.path.head? = some r → G.Adj (pin c) r :=
        hpin_heads hcf
      have hcloseA : IsArcPerm G c.1.closePerm :=
        Sys.closePerm_isArcPerm hG hKc (hpin_spec hcf) hheadadj
      have hcloseL : LongCycles a c.1.closePerm :=
        Sys.closePerm_longCycles hG hKc (hpin_spec hcf) hheadadj hlong hlongc
      have hcloseV : sclose.Valid G := by
        refine ⟨hHc.isPath, hcloseA, ?_⟩
        intro x hx
        have hxK : x ∉ c.1.path := by
          intro hxK
          exact (List.nodup_append'.mp hKHc).2.2 hxK hx
        have hform : c.1.path.formPerm x = x :=
          List.formPerm_apply_of_notMem hxK
        have hcy : c.1.cyc x = x := by
          rw [hcyc]
          exact hHc.fix x hx
        change (c.1.cyc * c.1.path.formPerm) x = x
        simp [hform, hcy]
      have hcloseS : sclose.supp = U := by
        change c.2.path.toFinset ∪ c.1.closePerm.support = U
        calc
          c.2.path.toFinset ∪ c.1.closePerm.support =
              (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support := by
            rw [Sys.closePerm_support hG hKc (hpin_spec hcf) hheadadj]
            simp only [Sys.supp, List.toFinset_append]
            ac_rfl
          _ = U := hcovc
      rcases hrootsc with h | h
      · have hcatA : ∃ r ∈ A, (cat c).path.head? = some r := by
          refine ⟨α, hα, ?_⟩
          simp [hrootcat, h.1]
        have hcloseY : ∃ r ∈ Y, sclose.path.head? = some r := by
          refine ⟨β, hβ, ?_⟩
          simp [sclose, h.2]
        have hcatE' : (cat c).path.getLast? = some w := by
          simpa [hc.2.1] using hcatE
        exact hdeg (cat c) sclose hcatV hcloseV hcatL hcloseL hcatS hcloseS
          hcatA hcloseY w hcatE' hcend
      · have hcloseA' : ∃ r ∈ A, sclose.path.head? = some r := by
          refine ⟨α, hα, ?_⟩
          simp [sclose, h.2]
        have hcatY : ∃ r ∈ Y, (cat c).path.head? = some r := by
          refine ⟨β, hβ, ?_⟩
          simp [hrootcat, h.1]
        have hcatE' : (cat c).path.getLast? = some w := by
          simpa [hc.2.1] using hcatE
        exact hdeg sclose (cat c) hcloseV hcatV hcloseL hcatL hcloseS hcatS
          hcloseA' hcatY w hcend hcatE'
    · have hcatA : ∃ r ∈ A, (cat c).path.head? = some r := by
        refine ⟨α, hα, ?_⟩
        simp [hrootcat, hcaseii.1]
      obtain ⟨x, γ, hpair, hγY, hxβ⟩ := hcaseii.2
      obtain ⟨j, hj, hjget⟩ := List.infix_iff_getElem?.mp hpair
      have hjx : c.1.path[j]? = some x := by
        simpa using hjget 0 (by simp)
      have hjg : c.1.path[1 + j]? = some γ := by
        simpa using hjget 1 (by simp)
      have hq : 1 + j < c.1.path.length := by
        have hj' : j + 2 ≤ c.1.path.length := by
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hj
        have := hj'
        omega
      have hq0 : 1 ≤ 1 + j := by omega
      let P := c.1.path.take (1 + j)
      let D := c.1.path.drop (1 + j)
      let srot : Sys V := ⟨(D ++ P) ++ c.2.path, c.1.cyc⟩
      have hPne : P ≠ [] := by
        have hPlen : P.length = 1 + j := by
          simp [P, List.length_take, Nat.min_eq_left (Nat.le_of_lt hq)]
        intro hnil
        have hzero := congrArg List.length hnil
        simp [hPlen] at hzero
      have hDne : D ≠ [] := by
        dsimp [D]
        intro hnil
        have hlen : c.1.path.length ≤ 1 + j :=
          (List.drop_eq_nil_iff.mp hnil)
        omega
      have hPpath : G.IsDirectedPath P := by
        exact hKc.isPath.take hq0
      have hDpath : G.IsDirectedPath D := by
        exact hKc.isPath.drop hq
      have hPhead : P.head? = some α := by
        have htmp : (P ++ D).head? = P.head? :=
          List.head?_append_of_ne_nil P hPne
        have htmp' : (P ++ D).head? = some α := by
          simpa [P, D, List.take_append_drop] using hcaseii.1
        exact htmp.symm.trans htmp'
      have hDhead : D.head? = some γ := by
        dsimp [D]
        rw [List.drop_eq_getElem_cons hq]
        simp only [List.head?_cons]
        rw [List.getElem?_eq_getElem (by omega)] at hjg
        exact hjg
      have hPlast : P.getLast? = some x := by
        dsimp [P]
        rw [List.getLast?_eq_getElem?, List.length_take,
          Nat.min_eq_left (Nat.le_of_lt hq)]
        have hidx : (1 + j) - 1 = j := by omega
        rw [hidx, List.getElem?_take]
        simpa using hjx
      have hDlast : D.getLast? = some (pin c) := by
        rw [← List.getLast?_append_of_ne_nil P hDne]
        simpa [P, D, List.take_append_drop] using (hpin_spec hcf)
      have hdisPD : D.Disjoint P := by
        exact (List.disjoint_take_drop hKc.isPath.nodup (Nat.le_refl _)).symm
      have hDP : G.IsDirectedPath (D ++ P) := by
        apply (isDirectedPath_append hDne hPne).2
        have hDlast' : D.getLast hDne = pin c :=
          Option.some.inj ((List.getLast?_eq_some_getLast hDne).symm.trans hDlast)
        have hPhead' : P.head hPne = α :=
          Option.some.inj ((List.head?_eq_some_head hPne).symm.trans hPhead)
        exact ⟨hDpath, hPpath, hdisPD,
          by simpa [hDlast', hPhead'] using (hpin_adj hcf).1⟩
      have hdisDPH : (D ++ P).Disjoint c.2.path := by
        apply List.disjoint_iff_ne.mpr
        intro z hz y hy hzy
        have hdisKH : c.1.path.Disjoint c.2.path :=
          (List.nodup_append'.mp hKHc).2.2
        have hne : z ≠ y := by
          apply (List.disjoint_iff_ne.mp hdisKH) z (by
            rcases List.mem_append.mp hz with hz | hz
            · exact List.mem_of_mem_drop hz
            · exact List.mem_of_mem_take hz) y hy
        exact hne hzy
      have hrotpath : G.IsDirectedPath (D ++ P ++ c.2.path) := by
        have hDPne : D ++ P ≠ [] := by
          simp [hDne, hPne]
        apply (isDirectedPath_append hDPne hHc.isPath.ne_nil).2
        have hDPlast : (D ++ P).getLast? = some x := by
          rw [List.getLast?_append_of_ne_nil D hPne]
          exact hPlast
        have hDPlast' : (D ++ P).getLast hDPne = x :=
          Option.some.inj ((List.getLast?_eq_some_getLast hDPne).symm.trans hDPlast)
        have hHhead : c.2.path.head? = some β := by
          rcases hrootsc with h | h
          · exact h.2
          · have heq : α = β := Option.some.inj (hcaseii.1.symm.trans h.1)
            exact (hαβ heq).elim
        have hHhead' : c.2.path.head hHc.isPath.ne_nil = β :=
          Option.some.inj ((List.head?_eq_some_head hHc.isPath.ne_nil).symm.trans hHhead)
        exact ⟨hDP, hHc.isPath, hdisDPH, by simpa [hDPlast', hHhead'] using hxβ⟩
      have hrotV : srot.Valid G := by
        refine ⟨hrotpath, hKc.arc, ?_⟩
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · rcases List.mem_append.mp hz with hz | hz
          · exact hKc.fix z (List.mem_of_mem_drop hz)
          · exact hKc.fix z (List.mem_of_mem_take hz)
        · simpa [srot, hcyc] using hHc.fix z hz
      have hrotS : srot.supp = U := by
        change (D ++ P ++ c.2.path).toFinset ∪ c.1.cyc.support = U
        calc
          (D ++ P ++ c.2.path).toFinset ∪ c.1.cyc.support =
              (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support := by
            simp only [List.toFinset_append]
            have hDPset : D.toFinset ∪ P.toFinset = c.1.path.toFinset := by
              calc
                D.toFinset ∪ P.toFinset = P.toFinset ∪ D.toFinset := by ac_rfl
                _ = (P ++ D).toFinset := by rw [List.toFinset_append]
                _ = c.1.path.toFinset := by simp [P, D, List.take_append_drop]
            rw [← hDPset]
          _ = U := hcovc
      have hrotL : LongCycles a srot.cyc := by simpa [srot] using hlongc
      have hrotA : ∃ r ∈ Y, srot.path.head? = some r := by
        refine ⟨γ, hγY, ?_⟩
        change ((D ++ P) ++ c.2.path).head? = some γ
        have hh := List.head?_append_of_ne_nil D (l₂ := P ++ c.2.path) hDne
        simpa [List.append_assoc] using hh.trans hDhead
      have hrotE : srot.path.getLast? = some w := by
        change (D ++ P ++ c.2.path).getLast? = some w
        rw [List.getLast?_append_of_ne_nil (D ++ P) hHc.isPath.ne_nil]
        exact hcend
      have hcatE' : (cat c).path.getLast? = some w := by
        simpa [hc.2.1] using hcatE
      exact hdeg (cat c) srot hcatV hrotV hcatL hrotL hcatS hrotS
        hcatA hrotA w hcatE' hrotE
  have hno_cycle :
      ∀ {c : C} {w y : V}, c ∈ Fam → c.2.path.getLast? = some w →
        IsWitness asg free Fam U c₀ c w → w ∈ R →
        y ∈ U → y ∉ Q → G.Adj w y → c.1.cyc y ≠ y → False := by
    intro c w y hcf hcend hcw hwR hyU hyQ hwy hcy
    rcases hgood_parts hcf with
      ⟨hKc, hHc, hcyc, hlongc, hKHc, hrootsc, hendc, hcasec, hcovc⟩
    have hcatV := hcat_valid hcf
    have hcy2 : c.2.cyc y ≠ y := by simpa [hcyc] using hcy
    let t : Sys V := c.2.appendCycle y
    let c' : C := (⟨c.1.path, t.cyc⟩, t)
    have htV : t.Valid G := by
      dsimp [t]
      exact Sys.appendCycle_valid hHc hcend hcy2 hwy
    have htL : LongCycles a t.cyc := by
      dsimp [t]
      apply Sys.appendCycle_longCycles
      simpa [hcyc] using hlongc
    have hKnew : (⟨c.1.path, t.cyc⟩ : Sys V).Valid G := by
      refine ⟨hKc.isPath, htV.arc, ?_⟩
      intro z hz
      dsimp [t]
      rw [Sys.appendCycle_cyc_apply]
      split_ifs with hsc
      ·       exact (hcy2 (hsc.apply_eq_self_iff.mpr
          (by simpa [hcyc] using hKc.fix z hz))).elim
      · simpa [hcyc] using hKc.fix z hz
    have hdisKt : c.1.path.Disjoint t.path := by
      intro z hzK hzT
      dsimp [t] at hzT
      rcases List.mem_append.mp hzT with hzH | hzL
      · exact (List.nodup_append'.mp hKHc).2.2 hzK hzH
      · have hsc : c.2.cyc.SameCycle y z :=
          (Equiv.Perm.mem_toList_iff.mp hzL).1
        have hne : c.2.cyc z ≠ z := by
          intro hfix
          exact hcy2 (hsc.apply_eq_self_iff.mpr hfix)
        exact hne (by simpa [hcyc] using hKc.fix z hzK)
    have hnd : (c.1.path ++ t.path).Nodup :=
      List.nodup_append'.mpr ⟨hKc.isPath.nodup, htV.isPath.nodup, hdisKt⟩
    have htHead : t.path.head? = c.2.path.head? := by
      dsimp [t]
      exact Sys.appendCycle_head hHc
    have hroots' :
        (c.1.path.head? = some α ∧ t.path.head? = some β) ∨
          (c.1.path.head? = some β ∧ t.path.head? = some α) := by
      simpa [htHead] using hrootsc
    have htsupp : t.supp = c.2.supp := by
      dsimp [t]
      exact Sys.appendCycle_supp hHc hcy2
    have hcov' : (c.1.path ++ t.path).toFinset ∪ t.cyc.support = U := by
      calc
        (c.1.path ++ t.path).toFinset ∪ t.cyc.support =
            c.1.path.toFinset ∪ (t.path.toFinset ∪ t.cyc.support) := by
              simp only [List.toFinset_append]
              ac_rfl
        _ = c.1.path.toFinset ∪
            (c.2.path.toFinset ∪ c.2.cyc.support) := by
              rw [show t.path.toFinset ∪ t.cyc.support =
                c.2.path.toFinset ∪ c.2.cyc.support by
                  simpa [Sys.supp] using htsupp]
        _ = (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support := by
              rw [List.toFinset_append, hcyc]
              ac_rfl
        _ = U := hcovc
    have hc' : c' ∈ Fam := by
      dsimp [c', Fam, Good]
      exact ⟨hKnew, htV, rfl, htL, hnd, hroots', hendc, hcasec, hcov'⟩
    let v' : V := c.1.cyc⁻¹ y
    have hcyv : c.1.cyc v' ≠ v' := by
      intro hv
      have hcyv' : c.1.cyc v' = y := by simp [v']
      apply hcy
      have hvy : y = v' := by
        calc
          y = c.1.cyc v' := hcyv'.symm
          _ = v' := hv
      calc
        c.1.cyc y = c.1.cyc v' := by rw [hvy]
        _ = v' := hv
        _ = y := hvy.symm
    have hvU : v' ∈ U := by
      have hvS : v' ∈ c.1.cyc.support :=
        Equiv.Perm.mem_support.mpr hcyv
      have hvC : v' ∈ (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support :=
        Finset.mem_union.mpr (Or.inr hvS)
      rw [hcovc] at hvC
      exact hvC
    have hfe : free c' = v' := by
      have hnew : t.path.getLast? = some v' := by
        dsimp [t]
        have hinv : c.2.cyc⁻¹ y = v' := by simp [v', hcyc]
        have hlast := Sys.appendCycle_getLast (s := c.2) hcy2
        rw [hinv] at hlast
        exact hlast
      exact Option.some.inj ((hfree_spec hc').symm.trans hnew)
    have hpin_eq : pin c' = pin c := by
      rfl
    have hcat_eq : cat c' = (cat c).appendCycle y := by
      dsimp [cat, c', t, Sys.appendCycle]
      simp [hcyc, List.append_assoc]
    have hfreew : free c = w := by
      exact Option.some.inj ((hfree_spec hcf).symm.trans hcend)
    have hcatEnd : (cat c).path.getLast? = some w := by
      simpa [hfreew] using hcat_last hcf
    have hagree : ∀ z, z ≠ w → z ≠ v' → asg c' z = asg c z := by
      intro z hzw hzv
      have hcycat : (cat c).cyc y ≠ y := by simpa [cat] using hcy
      change (if z = pin c' then none else (cat c').asg z) =
        if z = pin c then none else (cat c).asg z
      rw [hpin_eq, hcat_eq,
        Sys.appendCycle_asg hcatV hcatEnd hcycat]
      have hinv : (cat c).cyc⁻¹ y = v' := by
        simp [cat, v', hcyc]
      rw [hinv]
      simp [hzw, hzv]
    have hpinmem : pin c ∈ c.1.path := by
      have hlast : c.1.path.getLast? = some (pin c) := hpin_spec hcf
      have hn := hKc.isPath.ne_nil
      have heq : c.1.path.getLast hn = pin c :=
        Option.some.inj ((List.getLast?_eq_some_getLast hn).symm.trans hlast)
      rw [← heq]
      exact List.getLast_mem _
    have hvpin : v' ≠ pin c := by
      intro heq
      have hfix : c.1.cyc (pin c) = pin c := hKc.fix (pin c) hpinmem
      exact hcyv (by simpa [heq] using hfix)
    have hcatv : (cat c).asg v' = some y := by
      apply hcatV.asg_eq_some_iff.mpr
      exact Or.inl ⟨by simpa [cat] using hcyv,
        by
          change c.1.cyc (c.1.cyc⁻¹ y) = y
          exact Equiv.apply_symm_apply c.1.cyc y⟩
    have hvy : asg c v' = some y := by
      simpa [asg, hvpin] using hcatv
    have hvR : v' ∈ R :=
      mem_endR_of_switch hc₀ (hfree_mem hc₀) hcw hwR hc' hvU hfe hagree
    exact hyQ (mem_endQ_of_witness hinj himg hc₀ hcw hvR hvy)
  have hno_H :
      ∀ {c : C} {w y : V}, c ∈ Fam → c.2.path.getLast? = some w →
        IsWitness asg free Fam U c₀ c w → w ∈ R →
        y ∈ U → y ∉ Q → G.Adj w y → y ∈ c.2.path →
        ∀ r, c.2.path.head? = some r → y ≠ r →
        ¬ a < c.2.path.length - c.2.path.idxOf y := by
    intro c w y hcf hcend hcw hwR hyU hyQ hwy hyp r hr hyr hlarge
    rcases hgood_parts hcf with
      ⟨hKc, hHc, hcyc, hlongc, hKHc, hrootsc, hendc, hcasec, hcovc⟩
    have hKne : c.1.path ≠ [] := hKc.isPath.ne_nil
    have hHne : c.2.path ≠ [] := hHc.isPath.ne_nil
    have hdisKH : c.1.path.Disjoint c.2.path :=
      (List.nodup_append'.mp hKHc).2.2
    have hyidx : c.2.path.idxOf y < c.2.path.length := by
      exact List.idxOf_lt_length_of_mem hyp
    have hy0 : 1 ≤ c.2.path.idxOf y := by
      have hdrop : y ∈ c.2.path.drop 1 := by
        have hheadval : c.2.path.head hHc.isPath.ne_nil = r :=
          Option.some.inj ((List.head?_eq_some_head hHc.isPath.ne_nil).symm.trans hr)
        have hymem : y ∈ c.2.path := hyp
        have hyne : y ≠ c.2.path.head hHc.isPath.ne_nil := by
          intro h
          exact hyr (h.trans hheadval)
        obtain ⟨tail, hpath⟩ := List.head?_eq_some_iff.mp
          (show c.2.path.head? = some (c.2.path.head hHc.isPath.ne_nil) from
            List.head?_eq_some_head hHc.isPath.ne_nil)
        have hymem' := hymem
        rw [hpath] at hymem'
        have hyTail : y ∈ tail := by
          rcases List.mem_cons.mp hymem' with h | h
          · exact False.elim (hyne h)
          · exact h
        rw [hpath]
        simpa using hyTail
      exact local_idxOf_ge_drop hHc.isPath.nodup hdrop
    let j := c.2.path.idxOf y
    have hj : j < c.2.path.length := by simpa [j] using hyidx
    have hj0 : 1 ≤ j := by simpa [j] using hy0
    have hget : c.2.path[j] = y := by
      dsimp [j]
      exact List.getElem_idxOf hyidx
    let v' : V := c.2.path[j - 1]'(by omega)
    have hpair : [v', y] <:+: c.2.path := by
      simpa [v', hget] using (local_pair_at hj0 hj)
    have hwyj : G.Adj w c.2.path[j] := by simpa [hget] using hwy
    let t : Sys V := c.2.detach j
    let c' : C := (⟨c.1.path, t.cyc⟩, t)
    have htV : t.Valid G := by
      dsimp [t]
      exact Sys.detach_valid hG hHc hcend hj0 hj hwyj
    have hKnew : (⟨c.1.path, t.cyc⟩ : Sys V).Valid G := by
      refine ⟨hKc.isPath, htV.arc, ?_⟩
      intro z hz
      dsimp [t]
      have hnot : z ∉ c.2.path.drop j := by
        intro hz'
        exact (List.disjoint_iff_ne.mp hdisKH) z hz _ (List.mem_of_mem_drop hz') rfl
      change (c.2.cyc * (c.2.path.drop j).formPerm) z = z
      rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hnot]
      simpa [hcyc] using hKc.fix z hz
    have hdisKt : c.1.path.Disjoint t.path := by
      dsimp [t]
      apply List.disjoint_iff_ne.mpr
      intro z hzK y' hy' hzy
      exact (List.disjoint_iff_ne.mp hdisKH) z hzK y' (List.mem_of_mem_take hy') hzy
    have hnd : (c.1.path ++ t.path).Nodup :=
      List.nodup_append'.mpr ⟨hKc.isPath.nodup, htV.isPath.nodup, hdisKt⟩
    have htHead : t.path.head? = c.2.path.head? := by
      dsimp [t]
      exact Sys.detach_head hj0
    have hroots' :
        (c.1.path.head? = some α ∧ t.path.head? = some β) ∨
          (c.1.path.head? = some β ∧ t.path.head? = some α) := by
      simpa [htHead] using hrootsc
    let N := c.1.path.length + j
    have hN0 : 1 ≤ N := by
      have := hKc.isPath.length_pos
      omega
    have hN : N < (cat c).path.length := by
      dsimp [cat, N]
      simp only [List.length_append]
      omega
    have hNget : (cat c).path[N] = y := by
      have hget' := List.getElem_append_right (as := c.1.path)
        (bs := c.2.path) (i := N) (by omega) (h₂ := hN)
      change (c.1.path ++ c.2.path)[N] = y
      have hget'' : (c.1.path ++ c.2.path)[N] = c.2.path[j] := by
        convert hget' using 1; simp [N]
      exact hget''.trans hget
    have htake :
        (c.1.path ++ c.2.path).take N = c.1.path ++ c.2.path.take j := by
      rw [List.take_append]
      simp [N]
    have hdrop :
        (c.1.path ++ c.2.path).drop N = c.2.path.drop j := by
      rw [List.drop_append]
      simp [N]
    have hcat_eq : cat c' = (cat c).detach N := by
      dsimp [cat, c', t, Sys.detach]
      simp [htake, hdrop, hcyc]
    have hcatEnd : (cat c).path.getLast? = some w := by
      have hfreew : free c = w :=
        Option.some.inj ((hfree_spec hcf).symm.trans hcend)
      simpa [hfreew] using hcat_last hcf
    have hcat_supp' : (cat c').supp = U := by
      rw [hcat_eq]
      have hNadj : G.Adj w (cat c).path[N] := by
        simpa [hNget] using hwy
      exact (Sys.detach_supp hG (hcat_valid hcf) hcatEnd hN hNadj).trans
        (hcat_supp hcf)
    have hc' : c' ∈ Fam := by
      dsimp [c', Fam, Good]
      exact ⟨hKnew, htV, rfl, by simpa [t] using
        (Sys.detach_longCycles hG hHc hcend hj hwyj (by simpa [j] using hlarge)
          (by simpa [hcyc] using hlongc)), hnd, hroots', hendc, hcasec, hcat_supp'⟩
    have hlast' : t.path.getLast? = some v' := by
      dsimp [t]
      rw [Sys.detach_getLast hj0 (Nat.le_of_lt hj)]
      simp [v']
    have hfe : free c' = v' :=
      Option.some.inj ((hfree_spec hc').symm.trans hlast')
    have hvU : v' ∈ U := by
      have hvpath : v' ∈ c.2.path := by
        exact List.getElem_mem (by omega)
      have hvcat : v' ∈ (c.1.path ++ c.2.path).toFinset :=
        List.mem_toFinset.mpr (by simp [hvpath])
      have hvS : v' ∈ (cat c).supp := by
        change v' ∈ (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support
        exact Finset.mem_union.mpr (Or.inl hvcat)
      simpa [hcat_supp hcf] using hvS
    have hpin_eq : pin c' = pin c := by rfl
    have hprev : (cat c).path[N - 1] = v' := by
      have hNprev : N - 1 < (cat c).path.length := by
        have hN' := hN
        dsimp [cat, N] at hN' ⊢
        simp only [List.length_append] at hN' ⊢
        omega
      have hp := List.getElem_append_right (as := c.1.path)
        (bs := c.2.path) (i := N - 1) (by omega) (h₂ := hNprev)
      have hidx : N - 1 - c.1.path.length = j - 1 := by
        dsimp [N]
        omega
      have hp' : (c.1.path ++ c.2.path)[N - 1] =
          c.2.path[j - 1] := by
        simpa [hidx] using hp
      simpa [v'] using hp'
    have hagree : ∀ z, z ≠ w → z ≠ v' → asg c' z = asg c z := by
      intro z hzw hzv
      change (if z = pin c' then none else (cat c').asg z) =
        if z = pin c then none else (cat c).asg z
      have hNadj : G.Adj w (cat c).path[N] := by
        simpa [hNget] using hwy
      rw [hpin_eq, hcat_eq,
        Sys.detach_asg hG (hcat_valid hcf) hcatEnd hN0 hN hNadj]
      simp [hzw, hzv, hprev]
    have hvpin : v' ≠ pin c := by
      intro heq
      have hpm : pin c ∈ c.1.path := by
        have heq' : c.1.path.getLast (hKc.isPath.ne_nil) = pin c :=
          Option.some.inj ((List.getLast?_eq_some_getLast hKc.isPath.ne_nil).symm.trans
            (hpin_spec hcf))
        rw [← heq']
        exact List.getLast_mem _
      exact (List.disjoint_iff_ne.mp hdisKH) _ hpm _ (List.getElem_mem (by omega)) heq.symm
    have hvy : asg c v' = some y := by
      have hcatpair : [v', y] <:+: (cat c).path :=
        hpair.trans (List.infix_append_right)
      have hcatv := (hcat_valid hcf).asg_eq_some_iff.mpr (Or.inr hcatpair)
      simpa [asg, hvpin] using hcatv
    have hvR : v' ∈ R :=
      mem_endR_of_switch hc₀ (hfree_mem hc₀) hcw hwR hc' hvU hfe hagree
    exact hyQ (mem_endQ_of_witness hinj himg hc₀ hcw hvR hvy)
  have hno_K :
      ∀ {c : C} {w y : V}, c ∈ Fam → c.2.path.getLast? = some w →
        IsWitness asg free Fam U c₀ c w → w ∈ R →
        y ∈ U → y ∉ Q → G.Adj w y → y ∈ c.1.path →
        ∀ r, c.1.path.head? = some r → y ≠ r →
        ¬ a - c.2.path.length < c.1.path.length - c.1.path.idxOf y := by
    intro c w y hcf hcend hcw hwR hyU hyQ hwy hyp r hr hyr hlarge
    rcases hgood_parts hcf with
      ⟨hKc, hHc, hcyc, hlongc, hKHc, hrootsc, hendc, hcasec, hcovc⟩
    have hKne : c.1.path ≠ [] := hKc.isPath.ne_nil
    have hHne : c.2.path ≠ [] := hHc.isPath.ne_nil
    have hdisKH : c.1.path.Disjoint c.2.path :=
      (List.nodup_append'.mp hKHc).2.2
    have hyidx : c.1.path.idxOf y < c.1.path.length := by
      exact List.idxOf_lt_length_of_mem hyp
    have hy0 : 1 ≤ c.1.path.idxOf y := by
      have hdrop : y ∈ c.1.path.drop 1 := by
        have hheadval : c.1.path.head hKc.isPath.ne_nil = r :=
          Option.some.inj ((List.head?_eq_some_head hKc.isPath.ne_nil).symm.trans hr)
        obtain ⟨tail, hpath⟩ := List.head?_eq_some_iff.mp
          (show c.1.path.head? = some (c.1.path.head hKc.isPath.ne_nil) from
            List.head?_eq_some_head hKc.isPath.ne_nil)
        have hymem : y ∈ r :: tail := by
          have hyp' := hyp
          rw [hpath] at hyp'
          simpa [hheadval] using hyp'
        have hyTail : y ∈ tail := by
          rcases List.mem_cons.mp hymem with h | h
          · exact False.elim (hyr h)
          · exact h
        rw [hpath]
        simpa using hyTail
      exact local_idxOf_ge_drop hKc.isPath.nodup hdrop
    let j := c.1.path.idxOf y
    have hj : j < c.1.path.length := by simpa [j] using hyidx
    have hj0 : 1 ≤ j := by simpa [j] using hy0
    have hget : c.1.path[j] = y := by
      dsimp [j]
      exact List.getElem_idxOf hyidx
    let v' : V := c.1.path[j - 1]'(by omega)
    let K₁ := c.1.path.take j
    let K₂ := c.1.path.drop j
    have hK₁ne : K₁ ≠ [] := by
      dsimp [K₁]
      have hlen : (c.1.path.take j).length = j := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
      intro hnil
      have hzero : (c.1.path.take j).length = 0 := by simp [hnil]
      have hjzero : j = 0 := by omega
      omega
    have hK₂ne : K₂ ≠ [] := by
      dsimp [K₂]
      intro hnil
      have hle : c.1.path.length ≤ j := List.drop_eq_nil_iff.mp hnil
      omega
    have hK₁path : G.IsDirectedPath K₁ := hKc.isPath.take hj0
    have hK₂path : G.IsDirectedPath K₂ := hKc.isPath.drop hj
    have hK₂head : K₂.head? = some y := by
      dsimp [K₂]
      rw [List.drop_eq_getElem_cons hj]
      simp [hget]
    have hK₁last : K₁.getLast? = some v' := by
      dsimp [K₁]
      rw [List.getLast?_eq_getElem?, List.length_take,
        Nat.min_eq_left (Nat.le_of_lt hj)]
      have hidx : j - 1 < j := by omega
      have hget' : c.1.path[j - 1]? = some c.1.path[j - 1] :=
        List.getElem?_eq_getElem (by omega)
      convert hget' using 1; simp [hidx]
    have hdisH₂ : c.2.path.Disjoint K₂ := by
      apply List.disjoint_iff_ne.mpr
      intro z hzH y' hy' hzy
      exact (List.disjoint_iff_ne.mp hdisKH) y'
        (List.mem_of_mem_drop hy') z hzH hzy.symm
    have hK₂last : K₂.getLast? = some (pin c) := by
      rw [← List.getLast?_append_of_ne_nil K₁ hK₂ne]
      simpa [K₁, K₂, List.take_append_drop] using (hpin_spec hcf)
    let T₁ : Sys V := ⟨c.2.path ++ K₂, c.1.cyc⟩
    let T₂ : Sys V := ⟨K₁, c.1.cyc⟩
    let c' : C := (T₁, T₂)
    have hT₁path : G.IsDirectedPath T₁.path := by
      dsimp [T₁]
      apply (isDirectedPath_append hHne hK₂ne).2
      have hHlast : c.2.path.getLast hHne = w :=
        Option.some.inj ((List.getLast?_eq_some_getLast hHne).symm.trans hcend)
      have hK₂head' : K₂.head hK₂ne = y :=
        Option.some.inj ((List.head?_eq_some_head hK₂ne).symm.trans hK₂head)
      exact ⟨hHc.isPath, hK₂path, hdisH₂, by
        simpa [hHlast, hK₂head'] using hwy⟩
    have hT₂path : G.IsDirectedPath T₂.path := by
      dsimp [T₂]
      exact hK₁path
    have hT₁valid : T₁.Valid G := by
      refine ⟨hT₁path, hKc.arc, ?_⟩
      intro z hz
      dsimp [T₁] at hz ⊢
      rcases List.mem_append.mp hz with hz | hz
      · rw [hcyc]
        exact hHc.fix z hz
      · exact hKc.fix z (List.mem_of_mem_drop hz)
    have hT₂valid : T₂.Valid G := by
      refine ⟨hT₂path, hKc.arc, ?_⟩
      intro z hz
      dsimp [T₂] at hz ⊢
      exact hKc.fix z (List.mem_of_mem_take hz)
    have hdis₁₂ : (c.2.path ++ K₂).Disjoint K₁ := by
      apply List.disjoint_iff_ne.mpr
      intro z hz y' hy' hzy
      rcases List.mem_append.mp hz with hz | hz
      · exact (List.disjoint_iff_ne.mp hdisKH) y' (by
          exact List.mem_of_mem_take (by simpa [K₁] using hy')) z hz hzy.symm
      · have hdis := List.disjoint_take_drop (l := c.1.path) (m := j) (n := j)
          hKc.isPath.nodup (Nat.le_refl j)
        subst y'
        exact hdis (by simpa [K₁] using hy') (by simpa [K₂] using hz)
    have hnd' : (T₁.path ++ T₂.path).Nodup := by
      apply List.nodup_append'.mpr
      exact ⟨hT₁path.nodup, hT₂path.nodup, hdis₁₂⟩
    have hT₁head : T₁.path.head? = c.2.path.head? := by
      dsimp [T₁]
      exact List.head?_append_of_ne_nil c.2.path hHne
    have hT₂head : T₂.path.head? = c.1.path.head? := by
      dsimp [T₂]
      have hhead : K₁.head hK₁ne = c.1.path.head hKne := by
        simpa [K₁] using (List.head_take (l := c.1.path) (i := j) hK₁ne)
      rw [List.head?_eq_some_head hK₁ne, List.head?_eq_some_head hKne, hhead]
    have hroots' :
        (T₁.path.head? = some α ∧ T₂.path.head? = some β) ∨
          (T₁.path.head? = some β ∧ T₂.path.head? = some α) := by
      rcases hrootsc with h | h
      · exact Or.inr ⟨hT₁head.trans h.2, hT₂head.trans h.1⟩
      · exact Or.inl ⟨hT₁head.trans h.2, hT₂head.trans h.1⟩
    have hT₁last : T₁.path.getLast? = some (pin c) := by
      dsimp [T₁]
      rw [List.getLast?_append_of_ne_nil c.2.path hK₂ne]
      exact hK₂last
    have hend' : ∃ z, T₁.path.getLast? = some z ∧
        G.Adj z α ∧ G.Adj z β := by
      refine ⟨pin c, hT₁last, (hpin_adj hcf).1, (hpin_adj hcf).2⟩
    have hcase' : a < T₁.path.length := by
      dsimp [T₁]
      simp only [List.length_append]
      dsimp [K₂] at hlarge ⊢
      simp only [List.length_drop] at hlarge ⊢
      omega
    have hcat_supp' : (cat c').supp = U := by
      change (c.2.path ++ K₂ ++ K₁).toFinset ∪ c.1.cyc.support = U
      have hKP : K₂.toFinset ∪ K₁.toFinset = c.1.path.toFinset := by
        calc
          K₂.toFinset ∪ K₁.toFinset = K₁.toFinset ∪ K₂.toFinset := by ac_rfl
          _ = (K₁ ++ K₂).toFinset := by rw [List.toFinset_append]
          _ = c.1.path.toFinset := by simp [K₁, K₂, List.take_append_drop]
      calc
        (c.2.path ++ K₂ ++ K₁).toFinset ∪ c.1.cyc.support =
            c.2.path.toFinset ∪ c.1.path.toFinset ∪ c.1.cyc.support := by
          simp only [List.toFinset_append]
          calc
            (c.2.path.toFinset ∪ K₂.toFinset) ∪ K₁.toFinset ∪
                c.1.cyc.support =
                c.2.path.toFinset ∪ (K₂.toFinset ∪ K₁.toFinset) ∪
                  c.1.cyc.support := by ac_rfl
            _ = c.2.path.toFinset ∪ c.1.path.toFinset ∪
                c.1.cyc.support := by rw [hKP]
        _ = (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support := by
          simp only [List.toFinset_append]
          ac_rfl
        _ = U := hcovc
    have hc' : c' ∈ Fam := by
      dsimp [c', Fam, Good]
      exact ⟨hT₁valid, hT₂valid, rfl, hlongc, hnd', hroots', hend',
        Or.inl hcase', hcat_supp'⟩
    have hfree' : free c' = v' := by
      have hlast' : T₂.path.getLast? = some v' := by
        simpa [T₂] using hK₁last
      exact Option.some.inj ((hfree_spec hc').symm.trans hlast')
    have hpin' : pin c' = pin c := by
      exact Option.some.inj ((hpin_spec hc').symm.trans hT₁last)
    have hvU : v' ∈ U := by
      have hvpath : v' ∈ c.1.path := by
        exact List.getElem_mem (by omega)
      have hvcat : v' ∈ (c.1.path ++ c.2.path).toFinset :=
        List.mem_toFinset.mpr (by simp [hvpath])
      have hvS : v' ∈ (cat c).supp := by
        change v' ∈ (c.1.path ++ c.2.path).toFinset ∪ c.1.cyc.support
        exact Finset.mem_union.mpr (Or.inl hvcat)
      simpa [hcat_supp hcf] using hvS
    have hOldlast : (c.1.path ++ c.2.path).getLast? = some w := by
      have hfreew : free c = w :=
        Option.some.inj ((hfree_spec hcf).symm.trans hcend)
      change (c.1.path ++ c.2.path).getLast? = some w
      have hh := hcat_last hcf
      change (c.1.path ++ c.2.path).getLast? = some (free c) at hh
      rw [hfreew] at hh
      exact hh
    have hNewlast : (c.2.path ++ K₂ ++ K₁).getLast? = some v' := by
      have hh := hcat_last hc'
      rw [hfree'] at hh
      simpa [cat, c', T₁, T₂] using hh
    have hNewnodup : (c.2.path ++ K₂ ++ K₁).Nodup := by
      simpa [c', T₁, T₂] using hnd'
    have hK21last : (K₂ ++ K₁).getLast? = some v' := by
      rw [List.getLast?_append_of_ne_nil K₂ hK₁ne]
      exact hK₁last
    have hK21nodup : (K₂ ++ K₁).Nodup := by
      have hs := hNewnodup.sublist (List.drop_sublist c.2.path.length
        (c.2.path ++ K₂ ++ K₁))
      simpa [List.drop_append] using hs
    have hdropN :
        (c.2.path ++ K₂ ++ K₁).drop c.2.path.length = K₂ ++ K₁ := by
      rw [List.drop_append, List.drop_append]
      simp
    have hdropK21 : (K₂ ++ K₁).drop K₂.length = K₁ := by
      rw [List.drop_append]
      simp
    have htakeK21 : (K₂ ++ K₁).take K₂.length = K₂ := by
      rw [List.take_append]
      simp
    have htakeN :
        (c.2.path ++ K₂ ++ K₁).take c.2.path.length = c.2.path := by
      rw [List.take_append, List.take_append]
      simp
    have htakeOld :
        (c.1.path ++ c.2.path).take c.1.path.length = c.1.path := by
      rw [List.take_append]
      simp
    have hdropOld :
        (c.1.path ++ c.2.path).drop c.1.path.length = c.2.path := by
      rw [List.drop_append]
      simp
    have hOldPrefixLast :
        ((c.1.path ++ c.2.path).take c.1.path.length).getLast? =
          some (pin c) := by
      rw [htakeOld]
      exact hpin_spec hcf
    have hKP : K₂.toFinset ∪ K₁.toFinset = c.1.path.toFinset := by
      calc
        K₂.toFinset ∪ K₁.toFinset = K₁.toFinset ∪ K₂.toFinset := by
          ac_rfl
        _ = (K₁ ++ K₂).toFinset := by rw [List.toFinset_append]
        _ = c.1.path.toFinset := by
          simp [K₁, K₂, List.take_append_drop]
    have hpaths :
        (c.2.path ++ K₂ ++ K₁).toFinset =
          (c.1.path ++ c.2.path).toFinset := by
      calc
        (c.2.path ++ K₂ ++ K₁).toFinset =
            c.2.path.toFinset ∪ K₂.toFinset ∪ K₁.toFinset := by
          simp only [List.toFinset_append]
        _ = c.2.path.toFinset ∪ (K₂.toFinset ∪ K₁.toFinset) := by
          ac_rfl
        _ = c.2.path.toFinset ∪ c.1.path.toFinset := by rw [hKP]
        _ = (c.1.path ++ c.2.path).toFinset := by
          simp only [List.toFinset_append]
          ac_rfl
    have nxt_drop_local :
        ∀ {L : List V} {w₀ x : V} {i : ℕ},
          L.Nodup → L.getLast? = some w₀ → i < L.length →
            x ∈ L.drop i → x ≠ w₀ → nxt (L.drop i) x = nxt L x := by
      intro L w₀ x i hL hlast hi hx hxw
      have hdrop : (L.drop i).Nodup :=
        hL.sublist (List.drop_sublist i L)
      have hlast' : (L.drop i).getLast? = some w₀ := by
        have hnil : L.drop i ≠ [] := by
          intro hnil
          have hlen : (L.drop i).length = 0 := by simp [hnil]
          rw [List.length_drop] at hlen
          omega
        rw [← List.getLast?_append_of_ne_nil (L.take i) hnil]
        rw [List.take_append_drop]
        exact hlast
      have hnone : nxt (L.drop i) x ≠ none := by
        intro hnone
        rcases (nxt_eq_none_iff hdrop).mp hnone with hnot | hlastx
        · exact hnot hx
        · exact hxw (Option.some.inj (hlastx.symm.trans hlast'))
      generalize hval : nxt (L.drop i) x = q
      cases q with
      | none => exact (hnone (by simp [hval])).elim
      | some y₀ =>
          have hpair : [x, y₀] <:+: L.drop i :=
            (nxt_eq_some_iff hdrop).mp (by simp [hval])
          have hpair' : [x, y₀] <:+: L :=
            hpair.trans (List.drop_suffix i L).isInfix
          have hold : nxt L x = some y₀ :=
            (nxt_eq_some_iff hL).mpr hpair'
          simp [hold]
    have nxt_take_local :
        ∀ {L : List V} {x v₀ : V} {i : ℕ},
          L.Nodup → x ∈ L.take i → x ≠ v₀ →
            (L.take i).getLast? = some v₀ → nxt (L.take i) x = nxt L x := by
      intro L x v₀ i hL hx hxv hlast
      have htake : (L.take i).Nodup :=
        hL.sublist (List.take_sublist i L)
      have hnone : nxt (L.take i) x ≠ none := by
        intro hnone
        rcases (nxt_eq_none_iff htake).mp hnone with hnot | hlastx
        · exact hnot hx
        · exact hxv (Option.some.inj (hlastx.symm.trans hlast))
      generalize hval : nxt (L.take i) x = q
      cases q with
      | none => exact (hnone (by simp [hval])).elim
      | some y₀ =>
          have hpair : [x, y₀] <:+: L.take i :=
            (nxt_eq_some_iff htake).mp (by simp [hval])
          have hpair' : [x, y₀] <:+: L :=
            hpair.trans (List.take_prefix i L).isInfix
          have hold : nxt L x = some y₀ :=
            (nxt_eq_some_iff hL).mpr hpair'
          simp [hold]
    have hnext : ∀ z, z ≠ w → z ≠ v' → z ≠ pin c →
        nxt (c.2.path ++ K₂ ++ K₁) z =
          nxt (c.1.path ++ c.2.path) z := by
      intro z hzw hzv hzpin
      by_cases hzold : z ∈ c.1.path ++ c.2.path
      · rcases List.mem_append.mp hzold with hzK | hzH
        · have hzK' : z ∈ K₁ ∨ z ∈ K₂ := by
            have hzK'' : z ∈ K₁ ++ K₂ := by
              simpa [K₁, K₂, List.take_append_drop] using hzK
            exact List.mem_append.mp hzK''
          have hzNdrop : z ∈
              (c.2.path ++ K₂ ++ K₁).drop c.2.path.length := by
            have hzK21 : z ∈ K₂ ++ K₁ := by
              rcases hzK' with hzK1 | hzK2
              · exact List.mem_append.mpr (Or.inr hzK1)
              · exact List.mem_append.mpr (Or.inl hzK2)
            rw [hdropN]
            exact hzK21
          have hn0raw := nxt_drop_local (L := c.2.path ++ K₂ ++ K₁)
            (i := c.2.path.length) hNewnodup hNewlast
            (by
              simp only [List.length_append]
              have hK1pos := hK₁path.length_pos
              omega) hzNdrop hzv
          have hn0 : nxt (K₂ ++ K₁) z =
              nxt (c.2.path ++ K₂ ++ K₁) z := by
            simpa [hdropN] using hn0raw
          rcases hzK' with hzK1 | hzK2
          · have hzK21drop : z ∈ (K₂ ++ K₁).drop K₂.length := by
              rw [hdropK21]
              exact hzK1
            have hn1raw := nxt_drop_local (L := K₂ ++ K₁)
              (i := K₂.length) hK21nodup hK21last
              (by
                simp only [List.length_append]
                have hK1pos := hK₁path.length_pos
                omega) hzK21drop hzv
            have hn1 : nxt K₁ z = nxt (K₂ ++ K₁) z := by
              simpa [hdropK21] using hn1raw
            have hzK1take : z ∈ c.1.path.take j := by
              simpa [K₁] using hzK1
            have ho1 := nxt_take_local (L := c.1.path) (i := j)
              hKc.isPath.nodup hzK1take hzv hK₁last
            have hzOldTake : z ∈
                (c.1.path ++ c.2.path).take c.1.path.length := by
              rw [htakeOld]
              exact hzK
            have ho2raw := nxt_take_local
              (L := c.1.path ++ c.2.path) (i := c.1.path.length)
              hKHc hzOldTake hzpin hOldPrefixLast
            have ho2 : nxt c.1.path z =
                nxt (c.1.path ++ c.2.path) z := by
              simpa [htakeOld] using ho2raw
            calc
              nxt (c.2.path ++ K₂ ++ K₁) z =
                  nxt (K₂ ++ K₁) z := hn0.symm
              _ = nxt K₁ z := hn1.symm
              _ = nxt c.1.path z := ho1
              _ = nxt (c.1.path ++ c.2.path) z := ho2
          · have hzK2take : z ∈ (K₂ ++ K₁).take K₂.length := by
              rw [htakeK21]
              exact hzK2
            have hK21TakeLast :
                ((K₂ ++ K₁).take K₂.length).getLast? = some (pin c) := by
              rw [htakeK21]
              exact hK₂last
            have hn1raw := nxt_take_local (L := K₂ ++ K₁)
              (i := K₂.length) hK21nodup hzK2take hzpin hK21TakeLast
            have hn1 : nxt K₂ z = nxt (K₂ ++ K₁) z := by
              simpa [htakeK21] using hn1raw
            have hzK2drop : z ∈ c.1.path.drop j := by
              simpa [K₂] using hzK2
            have ho1raw := nxt_drop_local (L := c.1.path) (i := j)
              hKc.isPath.nodup (by simpa using hpin_spec hcf) hj hzK2drop hzpin
            have ho1 : nxt K₂ z = nxt c.1.path z := by
              simpa [K₂] using ho1raw
            have hzOldTake : z ∈
                (c.1.path ++ c.2.path).take c.1.path.length := by
              rw [htakeOld]
              exact hzK
            have ho2raw := nxt_take_local
              (L := c.1.path ++ c.2.path) (i := c.1.path.length)
              hKHc hzOldTake hzpin hOldPrefixLast
            have ho2 : nxt c.1.path z =
                nxt (c.1.path ++ c.2.path) z := by
              simpa [htakeOld] using ho2raw
            calc
              nxt (c.2.path ++ K₂ ++ K₁) z =
                  nxt (K₂ ++ K₁) z := hn0.symm
              _ = nxt K₂ z := hn1.symm
              _ = nxt c.1.path z := ho1
              _ = nxt (c.1.path ++ c.2.path) z := ho2
        · have hzNtake : z ∈
            (c.2.path ++ K₂ ++ K₁).take c.2.path.length := by
            rw [htakeN]
            exact hzH
          have hnraw := nxt_take_local
            (L := c.2.path ++ K₂ ++ K₁) (i := c.2.path.length)
            hNewnodup hzNtake hzw (by simpa using hcend)
          have hn : nxt c.2.path z =
            nxt (c.2.path ++ K₂ ++ K₁) z := by
            simpa [htakeN] using hnraw
          have hzOldDrop : z ∈
            (c.1.path ++ c.2.path).drop c.1.path.length := by
            rw [hdropOld]
            exact hzH
          have hoRaw := nxt_drop_local
            (L := c.1.path ++ c.2.path) (i := c.1.path.length)
            hKHc hOldlast (by
            simp only [List.length_append]
            have hHpos := hHc.isPath.length_pos
            omega) hzOldDrop hzw
          have ho : nxt c.2.path z =
            nxt (c.1.path ++ c.2.path) z := by
            simpa [hdropOld] using hoRaw
          exact hn.symm.trans ho
      · have hznew : z ∉ c.2.path ++ K₂ ++ K₁ := by
          intro hznew
          apply hzold
          have hzfin : z ∈ (c.2.path ++ K₂ ++ K₁).toFinset :=
            List.mem_toFinset.mpr hznew
          rw [hpaths] at hzfin
          exact List.mem_toFinset.mp hzfin
        have hnewnone :
            nxt (c.2.path ++ K₂ ++ K₁) z = none :=
          (nxt_eq_none_iff hNewnodup).2 (Or.inl hznew)
        have holdnone :
            nxt (c.1.path ++ c.2.path) z = none :=
          (nxt_eq_none_iff hKHc).2 (Or.inl hzold)
        exact hnewnone.trans holdnone.symm
    have hagree : ∀ z, z ≠ w → z ≠ v' → asg c' z = asg c z := by
      intro z hzw hzv
      change (if z = pin c' then none else (cat c').asg z) =
        if z = pin c then none else (cat c).asg z
      by_cases hp : z = pin c
      · subst z
        simp [hpin']
      · have hp' : z ≠ pin c' := by
          intro hp'
          apply hp
          rw [← hpin']
          exact hp'
        simp only [ite_eq_right hp, ite_eq_right hp']
        by_cases hcyc : c.1.cyc z = z
        · have hn := hnext z hzw hzv hp
          have hn' : nxt (c.2.path ++ (K₂ ++ K₁)) z =
              nxt (c.1.path ++ c.2.path) z := by
            simpa [List.append_assoc] using hn
          simp [cat, c', T₁, T₂, Sys.asg, hcyc, hn']
        ·         simp [cat, c', T₁, Sys.asg, hcyc]
    have hvpin : v' ≠ pin c := by
      intro heq
      have hK12nd : (K₁ ++ K₂).Nodup := by
        simpa [K₁, K₂, List.take_append_drop] using hKc.isPath.nodup
      have hdisK12 : K₁.Disjoint K₂ :=
        (List.nodup_append'.mp hK12nd).2.2
      have hv'K1 : v' ∈ K₁ := by
        have heq' : K₁.getLast hK₁ne = v' :=
          Option.some.inj ((List.getLast?_eq_some_getLast hK₁ne).symm.trans
            hK₁last)
        rw [← heq']
        exact List.getLast_mem _
      have hpinK2 : pin c ∈ K₂ := by
        have heq' : K₂.getLast hK₂ne = pin c :=
          Option.some.inj ((List.getLast?_eq_some_getLast hK₂ne).symm.trans
            hK₂last)
        rw [← heq']
        exact List.getLast_mem _
      exact (List.disjoint_iff_ne.mp hdisK12) _ hv'K1 _ hpinK2 heq
    have hvy : asg c v' = some y := by
      have hpair : [v', y] <:+: c.1.path := by
        simpa [v', hget] using (local_pair_at hj0 hj)
      have hcatpair : [v', y] <:+: (cat c).path :=
        hpair.trans List.infix_append_left
      have hcatv := (hcat_valid hcf).asg_eq_some_iff.mpr (Or.inr hcatpair)
      simpa [asg, hvpin] using hcatv
    have hvR : v' ∈ R :=
      mem_endR_of_switch hc₀ (hfree_mem hc₀) hcw hwR hc' hvU hfree' hagree
    exact hyQ (mem_endQ_of_witness hinj himg hc₀ hcw hvR hvy)
  exact {
    hc₀ := hc₀
    hgood_parts := hgood_parts
    hcat_valid := hcat_valid
    hcat_supp := hcat_supp
    hpin_spec := hpin_spec
    hfree_spec := hfree_spec
    hcat_head := hcat_head
    hcat_last := hcat_last
    hpin_mem := hpin_mem
    hfree_mem := hfree_mem
    hpin_ne_free := hpin_ne_free
    hcat_pin_asg := hcat_pin_asg
    hasg_some_cat := hasg_some_cat
    hasg_source_ne_pin := hasg_source_ne_pin
    hroot_image_iff := hroot_image_iff
    hinj := hinj
    himg := himg
    hRqual := hRqual
    hRsub := hRsub
    hRmem := hRmem
    hQsub := hQsub
    hws := hws
    hfree_asg_none := hfree_asg_none
    hBsub := hBsub
    hBcard_bounds := hBcard_bounds
    hcardR := hcardR
    hcardU := hcardU
    hpin_adj := hpin_adj
    hpin_heads := hpin_heads
    hαβ := hαβ
    hdegR := hdegR
    hno_cycle := hno_cycle
    hno_H := hno_H
    hno_K := hno_K
  }

end Papers.arxiv_2612_09406
