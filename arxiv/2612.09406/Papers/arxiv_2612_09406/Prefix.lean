module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.Endpoints
public import Papers.arxiv_2612_09406.Setting
public import Papers.arxiv_2612_09406.PrefixAux

/-!
# A return to a fixed prefix (Section 4)

Section 4 of `arXiv:2612.09406v1`: every legal system on `W` has path order at least
`k = m + a - 2d`; Lemma 2.1 applied to the legal systems on `W` with a fixed start (the first
`k - 1` vertices protected) locates the extra heads of a witness end in suffixes of order at most
`a`; the counts `eq:prefix` and `eq:shift` give `k ≥ 2` and a return from the end `h` to a
position before `k`, closing a cycle `J` of order `f` with `b + 2 ≤ f ≤ a` (`eq:return`).
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {d : ℕ}

private theorem sys_mem_endQ
    {V : Type*} [Fintype V] [DecidableEq V]
    {asg : Sys V → V → Option V} {fe : Sys V → V}
    {Fam : Set (Sys V)} {El : Finset V}
    {s₀ c : Sys V} {w x y : V}
    (hinj : ∀ c ∈ Fam, ∀ u v y,
      asg c u = some y → asg c v = some y → u = v)
    (himg : ∀ c ∈ Fam, ∀ y,
      (∃ u, asg c u = some y) ↔ (∃ u, asg s₀ u = some y))
    (hc₀ : s₀ ∈ Fam)
    (hc : IsWitness asg fe Fam El s₀ c w)
    (hx : x ∈ endR asg fe Fam El s₀)
    (hxy : asg c x = some y) :
    y ∈ endQ asg fe Fam El s₀ := by
  exact mem_endQ_of_witness (asg := asg) (fe := fe)
    (Fam := Fam) (El := El) (c₀ := s₀) hinj himg hc₀ hc hx hxy

private theorem sys_mem_endR
    {V : Type*} [Fintype V] [DecidableEq V]
    {asg : Sys V → V → Option V} {fe : Sys V → V}
    {Fam : Set (Sys V)} {El : Finset V}
    {s₀ c c' : Sys V} {w v : V}
    (hc₀ : s₀ ∈ Fam) (hel : fe s₀ ∈ El)
    (hc : IsWitness asg fe Fam El s₀ c w)
    (hw : w ∈ endR asg fe Fam El s₀)
    (hc' : c' ∈ Fam) (hv : v ∈ El) (hfe : fe c' = v)
    (hagree : ∀ x, x ≠ w → x ≠ v → asg c' x = asg c x) :
    v ∈ endR asg fe Fam El s₀ := by
  exact mem_endR_of_switch (asg := asg) (fe := fe)
    (Fam := Fam) (El := El) (c₀ := s₀) hc₀ hel hc hw hc' hv hfe hagree

private theorem extra_path_of_witness
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {d a k : ℕ} {F W : Finset V}
    (hS : Setting G d) (hT : Threshold G d a F W)
    {fe : Sys V → V} {Fam : Set (Sys V)} {Prot : Finset V}
    {s₀ c : Sys V} {w y : V}
    (hlegal : ∀ {s : Sys V}, s ∈ Fam →
      s.Valid G ∧ LongCycles a s.cyc ∧ s.supp = W)
    (hFam : ∀ {s : Sys V},
      (s.Valid G ∧ LongCycles a s.cyc ∧ s.supp = W) →
        s.path.head? = s₀.path.head? → s ∈ Fam)
    (hhead : ∀ {s : Sys V}, s ∈ Fam →
      s.path.head? = s₀.path.head?)
    (hpathLower : ∀ (s : Sys V),
      (s.Valid G ∧ LongCycles a s.cyc ∧ s.supp = W) →
        k ≤ s.path.length)
    (hfe_mem : ∀ (s : Sys V),
      (s.Valid G ∧ LongCycles a s.cyc ∧ s.supp = W) →
        fe s ∈ s.supp)
    (hfe_spec : ∀ (s : Sys V),
      (s.Valid G ∧ LongCycles a s.cyc ∧ s.supp = W) →
        s.path.getLast? = some (fe s))
    (hmemQ : ∀ {c : Sys V} {w x y : V},
      IsWitness sysAsg fe Fam (W \ Prot) s₀ c w →
        x ∈ endR sysAsg fe Fam (W \ Prot) s₀ →
        sysAsg c x = some y →
        y ∈ endQ sysAsg fe Fam (W \ Prot) s₀)
    (hmemR : ∀ {c c' : Sys V} {w v : V},
      IsWitness sysAsg fe Fam (W \ Prot) s₀ c w →
        w ∈ endR sysAsg fe Fam (W \ Prot) s₀ →
        c' ∈ Fam → v ∈ W \ Prot → fe c' = v →
        (∀ x, x ≠ w → x ≠ v → sysAsg c' x = sysAsg c x) →
        v ∈ endR sysAsg fe Fam (W \ Prot) s₀)
    (hprefix : ∀ (c : Sys V) {w : V},
      IsWitness sysAsg fe Fam (W \ Prot) s₀ c w →
        ∀ j, j < k → c.path[j]? = s₀.path[j]?)
    (hprot_c : ∀ (c : Sys V) {w : V},
      IsWitness sysAsg fe Fam (W \ Prot) s₀ c w →
        ∀ {x : V}, x ∈ Prot → x ∈ c.path)
    (hs₀len : k ≤ s₀.path.length)
    (hProt : ∀ {x : V}, x ∈ Prot → x ∈ s₀.path.take (k - 1))
    (h_infix_getElem : ∀ (L : List V) (i : ℕ) (hi : i + 1 < L.length),
      [L[i], L[i + 1]] <:+: L)
    (hc : IsWitness sysAsg fe Fam (W \ Prot) s₀ c w)
    (hw : w ∈ endR sysAsg fe Fam (W \ Prot) s₀)
    (hyWQ : y ∈ W \ endQ sysAsg fe Fam (W \ Prot) s₀)
    (hy : G.Adj w y) :
    ∃ j, j < c.path.length ∧ c.path[j]? = some y ∧
      c.path.length - j ≤ a := by
  let R : Finset V := endR sysAsg fe Fam (W \ Prot) s₀
  let Q : Finset V := endQ sysAsg fe Fam (W \ Prot) s₀
  change w ∈ R at hw
  change y ∈ W \ Q at hyWQ
  have hcLegal : c.Valid G ∧ LongCycles a c.cyc ∧ c.supp = W :=
    hlegal hc.1
  have hcValid : c.Valid G := hcLegal.1
  have hlast : c.path.getLast? = some w := by
    rw [hfe_spec c hcLegal, hc.2.1]
  have hySupp : y ∈ c.supp := by
    rw [hcLegal.2.2]
    exact (Finset.mem_sdiff.mp hyWQ).1
  rcases Finset.mem_union.mp hySupp with hyP | hyC
  · have hymem : y ∈ c.path := by simpa using hyP
    obtain ⟨j, hj⟩ := (List.mem_iff_get.mp hymem)
    have hjlt : j.val < c.path.length := j.isLt
    have hjget : c.path[j.val] = y := by
      exact hj
    have hjopt : c.path[j.val]? = some y := by
      rw [List.getElem?_eq_getElem hjlt, hjget]
    by_cases hj0 : j.val = 0
    · have hhead' : c.path.head? = some y := by
        simpa [hj0, List.head?_eq_getElem?] using hjopt
      by_cases hlong : a < c.path.length
      · have hcp : IsArcPerm G c.closePerm :=
          Sys.closePerm_isArcPerm hS.oriented hcValid hlast
            (by
              intro r hr
              have hry : r = y := Option.some.inj (hr.symm.trans hhead')
              simpa [hry] using hy)
        have hcs : c.closePerm.support = c.supp :=
          Sys.closePerm_support hS.oriented hcValid hlast
            (by
              intro r hr
              have hry : r = y := Option.some.inj (hr.symm.trans hhead')
              simpa [hry] using hy)
        have hcl : LongCycles a c.closePerm :=
          Sys.closePerm_longCycles hS.oriented hcValid hlast
            (by
              intro r hr
              have hry : r = y := Option.some.inj (hr.symm.trans hhead')
              simpa [hry] using hy) hlong hcLegal.2.1
        exact False.elim (hT.noCover c.closePerm hcp hcl
          (by simpa [hcs] using hcLegal.2.2))
      · have hle : c.path.length ≤ a := Nat.le_of_not_gt hlong
        exact ⟨j.val, hjlt, hjopt, by omega⟩
    · have hjpos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj0
      by_cases hlong : a < c.path.length - j.val
      · have hjarc : G.Adj w c.path[j.val] := by
          rw [hjget]
          exact hy
        have hdetValid : (c.detach j.val).Valid G :=
          Sys.detach_valid hS.oriented hcValid hlast hjpos hjlt hjarc
        have hdetLong : LongCycles a (c.detach j.val).cyc :=
          Sys.detach_longCycles hS.oriented hcValid hlast hjlt hjarc
            hlong hcLegal.2.1
        have hdetSupp : (c.detach j.val).supp = W :=
          (Sys.detach_supp hS.oriented hcValid hlast hjlt hjarc).trans
            hcLegal.2.2
        have hdetLegal :
            (c.detach j.val).Valid G ∧
              LongCycles a (c.detach j.val).cyc ∧
                (c.detach j.val).supp = W :=
          ⟨hdetValid, hdetLong, hdetSupp⟩
        by_cases hsmall : j.val < k
        · have hdetLen := Sys.detach_length (s := c) (j := j.val)
            (Nat.le_of_lt hjlt)
          have hlow := hpathLower (c.detach j.val) hdetLegal
          have := hdetLen
          omega
        · let v := c.path[j.val - 1]
          have hjprev : j.val - 1 < c.path.length := by omega
          have hvLast : (c.detach j.val).path.getLast? = some v := by
            rw [Sys.detach_getLast hjpos (Nat.le_of_lt hjlt)]
            rw [List.getElem?_eq_getElem hjprev]
          have hvFe : fe (c.detach j.val) = v := by
            have hfe' := hfe_spec (c.detach j.val) hdetLegal
            exact Option.some.inj (hfe'.symm.trans hvLast)
          have hvW : v ∈ W := by
            have hvSupp := hfe_mem (c.detach j.val) hdetLegal
            rw [hvFe, hdetSupp] at hvSupp
            exact hvSupp
          have hvNotProt : v ∉ Prot := by
            intro hvP
            have hvTake : v ∈ s₀.path.take (k - 1) := by
              exact hProt hvP
            obtain ⟨i, hi, hival⟩ := List.getElem_of_mem hvTake
            have hi' : i < k - 1 := by
              rw [List.length_take, Nat.min_eq_left (by omega)] at hi
              exact hi
            have hi0 : i < s₀.path.length := by omega
            have hopt := hprefix c hc i (by omega)
            have hsome : c.path[i]? = some s₀.path[i] := by
              calc
                c.path[i]? = s₀.path[i]? := hopt
                _ = some s₀.path[i] := by
                  rw [List.getElem?_eq_getElem hi0]
            obtain ⟨hic, hivalc⟩ := List.getElem?_eq_some_iff.mp hsome
            have hvals : s₀.path[i] = v := (List.getElem_take).symm.trans hival
            have hEq : c.path[i] = c.path[j.val - 1] := by
              simpa [v] using hivalc.trans hvals
            have hidx := hcValid.isPath.nodup.getElem_inj_iff.mp hEq
            omega
          have hvEl : v ∈ W \ Prot := Finset.mem_sdiff.mpr ⟨hvW, hvNotProt⟩
          have hvasg : sysAsg c v = some y := by
            change c.asg v = some y
            rw [hcValid.asg_eq_some_iff]
            right
            have hpair := h_infix_getElem c.path (j.val - 1) (by omega)
            simpa [v, hjget, Nat.sub_add_cancel hjpos] using hpair
          have hvR : v ∉ R := by
            intro hv
            have hyQ := hmemQ hc hv hvasg
            exact (Finset.mem_sdiff.mp hyWQ).2 hyQ
          have hagree : ∀ x, x ≠ w → x ≠ v →
              sysAsg (c.detach j.val) x = sysAsg c x := by
            intro x hxw hxv
            have hxv' : x ≠ c.path[j.val - 1] := by
              simpa [v] using hxv
            change (c.detach j.val).asg x = c.asg x
            rw [Sys.detach_asg hS.oriented hcValid hlast hjpos hjlt hjarc x]
            simp only [ite_eq_right hxw, ite_eq_right hxv']
          have hvR' := hmemR hc hw
            (hFam hdetLegal ((Sys.detach_head (s := c) hjpos).trans
              (hhead hc.1))) hvEl hvFe hagree
          exact False.elim (hvR hvR')
      · have hle : c.path.length - j.val ≤ a := Nat.le_of_not_gt hlong
        exact ⟨j.val, hjlt, hjopt, hle⟩
  · have hyne : c.cyc y ≠ y := Equiv.Perm.mem_support.mp hyC
    have hyWQ' := Finset.mem_sdiff.mp hyWQ
    let v := c.cyc⁻¹ y
    have hvcyc : c.cyc v ≠ v := by
      intro hv
      have hcyv : c.cyc v = y := by
        simp [v]
      have hvy : v = y := hv.symm.trans hcyv
      apply hyne
      simpa [hvy] using hv
    have hvasg : sysAsg c v = some y := by
      change c.asg v = some y
      rw [hcValid.asg_eq_some_iff]
      left
      exact ⟨hvcyc, by simp [v]⟩
    have hvR : v ∉ R := by
      intro hv
      have hyQ := hmemQ hc hv hvasg
      exact hyWQ'.2 hyQ
    have hvalid' := Sys.appendCycle_valid hcValid hlast hyne hy
    have hlegal' :
        (c.appendCycle y).Valid G ∧
          LongCycles a (c.appendCycle y).cyc ∧
            (c.appendCycle y).supp = W := by
      refine ⟨hvalid', Sys.appendCycle_longCycles hcLegal.2.1, ?_⟩
      exact (Sys.appendCycle_supp hcValid hyne).trans hcLegal.2.2
    have hfe' : fe (c.appendCycle y) = v := by
      have hlast' := Sys.appendCycle_getLast (s := c) hyne
      exact Option.some.inj ((hfe_spec _ hlegal').symm.trans hlast')
    have hvW : v ∈ W := by
      rw [← hlegal'.2.2]
      have hvSupp := hfe_mem (c.appendCycle y) hlegal'
      simpa [hfe'] using hvSupp
    have hvNotProt : v ∉ Prot := by
      intro hvP
      have hvPath := hprot_c c hc hvP
      exact hvcyc (hcValid.fix v hvPath)
    have hvEl : v ∈ W \ Prot := Finset.mem_sdiff.mpr ⟨hvW, hvNotProt⟩
    have hagree : ∀ x, x ≠ w → x ≠ v →
        sysAsg (c.appendCycle y) x = sysAsg c x := by
      intro x hxw hxv
      change (c.appendCycle y).asg x = c.asg x
      rw [Sys.appendCycle_asg (s := c) (w := w) (y := y)
        hcValid hlast hyne x]
      have hxv' : x ≠ c.cyc⁻¹ y := by simpa [v] using hxv
      by_cases h' : x = (Equiv.symm c.cyc) y
      · have h'' : x = c.cyc⁻¹ y := by simpa using h'
        exact False.elim (hxv' h'')
      · simp [hxw, h']
    have hvR' := hmemR hc hw
      (hFam hlegal' ((Sys.appendCycle_head hcValid).trans (hhead hc.1)))
      hvEl hfe' hagree
    exact False.elim (hvR hvR')

private theorem window_data_of_witness
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {d a k : ℕ} {F W Z : Finset V}
    (hS : Setting G d) (_hT : Threshold G d a F W)
    {fe : Sys V → V} {asg : Sys V → V → Option V}
    {Fam : Set (Sys V)} {El Prot : Finset V}
    {s₀ c : Sys V} {w : V}
    (h_asg : ∀ (s : Sys V) (x : V), asg s x = s.asg x)
    (hlegal : ∀ {s : Sys V}, s ∈ Fam →
      s.Valid G ∧ LongCycles a s.cyc ∧ s.supp = W)
    (hfe_spec : ∀ (s : Sys V),
      (s.Valid G ∧ LongCycles a s.cyc ∧ s.supp = W) →
        s.path.getLast? = some (fe s))
    (hprefix : ∀ (c : Sys V) {w : V},
      IsWitness asg fe Fam El s₀ c w →
        ∀ j, j < k → c.path[j]? = s₀.path[j]?)
    (hProt : ∀ {x : V}, x ∈ Prot → x ∈ s₀.path.take (k - 1))
    (hk_s₀ : k ≤ s₀.path.length)
    (hZ : Z = W \ (endR asg fe Fam El s₀ ∪
      endQ asg fe Fam El s₀))
    (h_infix_getElem : ∀ (L : List V) (i : ℕ) (hi : i + 1 < L.length),
      [L[i], L[i + 1]] <:+: L)
    (hmemQ : ∀ {c : Sys V} {w x y : V},
      IsWitness asg fe Fam El s₀ c w →
        x ∈ endR asg fe Fam El s₀ →
        asg c x = some y →
        y ∈ endQ asg fe Fam El s₀)
    (h_extra_path : ∀ {c : Sys V} {w y : V},
      IsWitness asg fe Fam El s₀ c w →
        w ∈ endR asg fe Fam El s₀ →
        y ∈ W \ endQ asg fe Fam El s₀ → G.Adj w y →
        ∃ j, j < c.path.length ∧ c.path[j]? = some y ∧
          c.path.length - j ≤ a)
    (p₁ : V → ℕ)
    (hp₁ : ∀ w, p₁ w =
      #((W \ endQ asg fe Fam El s₀).filter (G.Adj w)))
    (hc : IsWitness asg fe Fam El s₀ c w)
    (hw : w ∈ endR asg fe Fam El s₀) :
    ∃ E : Finset V, ∃ X O : Finset ℕ, ∃ Ypos : Finset V,
      #E = p₁ w ∧ #X = #E ∧
      X ⊆ Icc (max 1 (c.path.length - a + 1)) (c.path.length - 2) ∧
      #Ypos = #O ∧ Ypos ⊆ Z ∧ #O ≤ #Z ∧
      2 * #X ≤ (c.path.length - 2 + 2 -
        max 1 (c.path.length - a + 1)) + #O ∧
      (∀ (_hprotect : ∀ (j : ℕ) (_hj : j < k - 1)
          (hjc : j < c.path.length),
          ¬ G.Adj w (c.path[j]'hjc)),
        Ypos ⊆ Z \ Prot):= by
  let R : Finset V := endR asg fe Fam El s₀
  let Q : Finset V := endQ asg fe Fam El s₀
  have hZR : Z = W \ (R ∪ Q) := by simpa [R, Q] using hZ
  change w ∈ R at hw
  have hcLegal : c.Valid G ∧ LongCycles a c.cyc ∧ c.supp = W :=
    hlegal hc.1
  have hcValid : c.Valid G := hcLegal.1
  let E : Finset V := (W \ Q).filter (G.Adj w)
  have hE : #E = p₁ w := by
          simpa [E] using (hp₁ w).symm
  have hex (y : V) (hy : y ∈ E) :
            ∃ j, j < c.path.length ∧ c.path[j]? = some y ∧
              c.path.length - j ≤ a := by
          exact h_extra_path hc hw (Finset.mem_filter.mp hy).1
            (Finset.mem_filter.mp hy).2
  let pos : {y // y ∈ E} → ℕ := fun yy =>
          Classical.choose (hex yy.1 yy.2)
  have hpos_spec (yy : {y // y ∈ E}) :
            pos yy < c.path.length ∧ c.path[pos yy]? = some yy.1 ∧
              c.path.length - pos yy ≤ a := by
          dsimp [pos]
          exact Classical.choose_spec (hex yy.1 yy.2)
  let X : Finset ℕ := E.attach.image (fun yy => pos yy + 1)
  have hpos_inj : Set.InjOn (fun yy : {y // y ∈ E} => pos yy + 1)
            (↑E.attach : Set {y // y ∈ E}) := by
          intro y hy z hz heq
          change pos y + 1 = pos z + 1 at heq
          have hpos : pos y = pos z := by omega
          have hylt := (hpos_spec y).1
          have hzlt := (hpos_spec z).1
          have hyval : c.path[pos y] = y.1 := by
            exact Option.some.inj
              ((List.getElem?_eq_getElem hylt).symm.trans (hpos_spec y).2.1)
          have hzval : c.path[pos z] = z.1 := by
            exact Option.some.inj
              ((List.getElem?_eq_getElem hzlt).symm.trans (hpos_spec z).2.1)
          have hidx : pos y = pos z :=
            hcValid.isPath.2.1.eq_of_getElem_eq hylt hzlt
              (by simp only [hpos])
          apply Subtype.ext
          calc
            y.1 = c.path[pos y] := hyval.symm
            _ = c.path[pos z] := by simp only [hpos]
            _ = z.1 := hzval
  have hcardX : #X = #E := by
          calc
            #X = #E.attach := by
              dsimp [X]
              exact (Finset.card_image_iff.mpr hpos_inj)
            _ = #E := Finset.card_attach
  have hlast : c.path.getLast? = some w := by
          rw [hfe_spec c hcLegal, hc.2.1]
  have hpathne : c.path ≠ [] := hcValid.isPath.1
  have hlenpos : 0 < c.path.length := List.length_pos_iff.mpr hpathne
  have hlast_opt : c.path[c.path.length - 1]? = some w := by
    exact (List.getLast?_eq_getElem?).symm.trans hlast
  have hlast_idx : c.path[c.path.length - 1]'(by omega) = w := by
          exact Option.some.inj
            ((List.getElem?_eq_getElem (by omega)).symm.trans hlast_opt)
  have hXsub : X ⊆ Icc (max 1 (c.path.length - a + 1))
            (c.path.length - 2) := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨yy, hyy, rfl⟩
          have hjlt := (hpos_spec yy).1
          have hjsuf := (hpos_spec yy).2.2
          have hval : c.path[pos yy] = yy.1 := by
            exact Option.some.inj
              ((List.getElem?_eq_getElem hjlt).symm.trans (hpos_spec yy).2.1)
          have hlastne : pos yy + 1 ≠ c.path.length := by
            intro heq
            have hq : pos yy = c.path.length - 1 := by omega
            have hvalw : yy.1 = w := by
              have hopt : c.path[pos yy]? = some w := by
                simpa [hq] using hlast_opt
              exact Option.some.inj
                ((hpos_spec yy).2.1.symm.trans hopt)
            exact hS.oriented.isLoopless w (by simpa [hvalw] using
              (Finset.mem_filter.mp yy.2).2)
          have hsecondne : pos yy + 1 ≠ c.path.length - 1 := by
            intro heq
            have hq : pos yy = c.path.length - 2 := by omega
            have hnext : G.Adj c.path[pos yy] c.path[pos yy + 1] :=
              List.IsChain.getElem hcValid.isPath.2.2 (pos yy) (by omega)
            have hback : G.Adj c.path[pos yy + 1] c.path[pos yy] := by
              have hy : G.Adj w (c.path[pos yy]) := by
                simpa [hval] using (Finset.mem_filter.mp yy.2).2
              have hw' : c.path[pos yy + 1] = w := by
                have hopt : c.path[pos yy + 1]? = some w := by
                  simpa [show pos yy + 1 = c.path.length - 1 by omega] using
                    hlast_opt
                exact Option.some.inj
                  ((List.getElem?_eq_getElem (by omega)).symm.trans hopt)
              simpa [hw'] using hy
            exact hS.oriented hnext hback
          have hjpos : 1 ≤ pos yy + 1 := by omega
          have hjhi : pos yy + 1 ≤ c.path.length - 2 := by
            omega
          simp only [Finset.mem_Icc]
          constructor
          · have hsuf : c.path.length - a + 1 ≤ pos yy + 1 := by omega
            exact max_le hjpos hsuf
          · exact hjhi
  let O : Finset ℕ := X.filter (fun j => j + 1 ∈ X)
  let Ypos : Finset V :=
    O.attach.image (fun jj =>
      c.path[jj.1 - 1]'(by
        have hjX := (Finset.mem_filter.mp jj.2).1
        have hjI := hXsub hjX
        simp only [Finset.mem_Icc] at hjI
        omega))
  have hYsub : Ypos ⊆ Z := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨jj, hjj, rfl⟩
          let j := jj.1
          have hjO : j ∈ O := jj.2
          have hjX := (Finset.mem_filter.mp hjO).1
          have hjnext := (Finset.mem_filter.mp hjO).2
          have hjI := hXsub hjX
          simp only [Finset.mem_Icc] at hjI
          have hprevlt : j - 1 < c.path.length := by omega
          change c.path[j - 1]'hprevlt ∈ Z
          rw [hZR]
          rcases Finset.mem_image.mp hjX with ⟨yy, hyy, hjpos⟩
          rcases Finset.mem_image.mp hjnext with ⟨yy', hyy', hjpos'⟩
          have hjpos_eq : pos yy + 1 = j := hjpos
          have hjpos'_eq : pos yy' + 1 = j + 1 := hjpos'
          have hq : j - 1 = pos yy := by omega
          have hqnext : pos yy + 1 = j := by omega
          have hnextlt : j < c.path.length := by
            have := (hpos_spec yy').1
            omega
          have hval : c.path[j - 1] = yy.1 := by
            have hval' : c.path[pos yy] = yy.1 := by
              exact Option.some.inj
                ((List.getElem?_eq_getElem (hpos_spec yy).1).symm.trans
                  (hpos_spec yy).2.1)
            simpa [hq] using hval'
          have hvalnext : c.path[j] = yy'.1 := by
            have hval' : c.path[pos yy'] = yy'.1 := by
              exact Option.some.inj
                ((List.getElem?_eq_getElem (hpos_spec yy').1).symm.trans
                  (hpos_spec yy').2.1)
            have hpos_eq : pos yy' = j := by omega
            simpa [hpos_eq] using hval'
          have hasg : asg c (c.path[j - 1]) = some (c.path[j]) := by
            rw [h_asg]
            apply (hcValid.asg_eq_some_iff).2
            right
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using
              h_infix_getElem c.path (j - 1) (by omega)
          have hxnotR : c.path[j - 1] ∉ R := by
            intro hxR
            have hyQ := hmemQ hc hxR hasg
            have hyQ' : yy'.1 ∈ Q := by
              rw [← hvalnext]
              exact hyQ
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp yy'.2).1).2 hyQ'
          have hxW : c.path[j - 1] ∈ W := by
            rw [← hcLegal.2.2]
            exact Finset.mem_union_left _ (by
              simp)
          have hxnotQ : c.path[j - 1] ∉ Q := by
            intro hxQ
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp yy.2).1).2
              (by simpa [hval] using hxQ)
          refine Finset.mem_sdiff.mpr ⟨hxW, ?_⟩
          intro hxU
          rcases Finset.mem_union.mp hxU with hxR | hxQ
          · exact hxnotR hxR
          · exact hxnotQ hxQ
  have hcardY : #Ypos = #O := by
          calc
            #Ypos = #O.attach := by
              dsimp [Ypos]
              rw [Finset.card_image_iff]
              intro jj hjj ll hll heq
              let j := jj.1
              let l := ll.1
              have hj : j ∈ O := by simp [j]
              have hl : l ∈ O := by simp [l]
              have hjmem := (Finset.mem_filter.mp hj).1
              have hlmem := (Finset.mem_filter.mp hl).1
              have hjpos : j - 1 < c.path.length := by
                rcases Finset.mem_image.mp hjmem with ⟨yy, hyy, hEq⟩
                have := (hpos_spec yy).1
                omega
              have hlpos : l - 1 < c.path.length := by
                rcases Finset.mem_image.mp hlmem with ⟨yy, hyy, hEq⟩
                have := (hpos_spec yy).1
                omega
              have hjone : 1 ≤ j := by
                have hJ := hXsub hjmem
                simp only [Finset.mem_Icc] at hJ
                omega
              have hlone : 1 ≤ l := by
                have hL := hXsub hlmem
                simp only [Finset.mem_Icc] at hL
                omega
              have heq' : c.path[j - 1] = c.path[l - 1] := by
                simpa [j, l] using heq
              have hidx : j - 1 = l - 1 :=
                hcValid.isPath.2.1.eq_of_getElem_eq
                  hjpos hlpos heq'
              apply Subtype.ext
              change j = l
              omega
            _ = #O := Finset.card_attach
  have hYsubProt
      (hprotect : ∀ (j : ℕ) (hj : j < k - 1) (hjc : j < c.path.length),
        ¬ G.Adj w (c.path[j]'hjc)) :
      Ypos ⊆ Z \ Prot := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨jj, hjj, rfl⟩
          let j := jj.1
          have hjO : j ∈ O := jj.2
          have hjX := (Finset.mem_filter.mp hjO).1
          have hjnext := (Finset.mem_filter.mp hjO).2
          have hjI := hXsub hjX
          simp only [Finset.mem_Icc] at hjI
          have hprevlt : j - 1 < c.path.length := by omega
          change c.path[j - 1]'hprevlt ∈ Z \ Prot
          have hxY : c.path[j - 1]'hprevlt ∈ Ypos := by
            exact Finset.mem_image.mpr ⟨jj, hjj, rfl⟩
          refine Finset.mem_sdiff.mpr ⟨hYsub hxY, ?_⟩
          intro hxP
          rcases Finset.mem_image.mp hjX with ⟨yy, hyy, hjpos⟩
          have hq : j - 1 = pos yy := by omega
          have hval : c.path[pos yy] = yy.1 := by
            exact Option.some.inj
              ((List.getElem?_eq_getElem (hpos_spec yy).1).symm.trans
                (hpos_spec yy).2.1)
          have hhead : G.Adj w c.path[j - 1] := by
            simpa [hq, hval] using (Finset.mem_filter.mp yy.2).2
          have hxTake : c.path[j - 1] ∈ s₀.path.take (k - 1) := by
            exact hProt hxP
          obtain ⟨i, hi, hival⟩ := List.getElem_of_mem hxTake
          have hi' : i < k - 1 := by
            rw [List.length_take, Nat.min_eq_left (by omega)] at hi
            exact hi
          have hopt := hprefix c hc i (by omega)
          have hsome : c.path[i]? = some s₀.path[i] := by
            calc
              c.path[i]? = s₀.path[i]? := hopt
              _ = some s₀.path[i] := by
                rw [List.getElem?_eq_getElem (by omega)]
          obtain ⟨hic, hivalc⟩ := List.getElem?_eq_some_iff.mp hsome
          have hvals : s₀.path[i] = c.path[j - 1] :=
            (List.getElem_take).symm.trans hival
          have hEq : c.path[i] = c.path[j - 1] := hivalc.trans hvals
          have hidx := hcValid.isPath.nodup.getElem_inj_iff.mp hEq
          have hlt : j - 1 < k - 1 := by omega
          exact hprotect (j - 1) hlt hprevlt hhead
  have hO : #O ≤ #Z := by
    rw [← hcardY]
    exact Finset.card_le_card hYsub
  have hwin := two_mul_card_le_window X
    (Nat.le_max_left _ _) hXsub
  have hwin' : 2 * #X ≤
      (c.path.length - 2 + 2 - max 1 (c.path.length - a + 1)) + #O := by
    simpa [O] using hwin
  exact ⟨E, X, O, Ypos, hE, hcardX, hXsub, hcardY, hYsub, hO, hwin',
    hYsubProt⟩

private theorem window_bound_first
    {V : Type*} {a : ℕ} {Z : Finset V}
    {c : Sys V} {w : V} {O : Finset ℕ}
    (hterm : c.path.length - 2 + 2 - max 1 (c.path.length - a + 1) ≤ a - 1)
    (p₁ : V → ℕ)
    (E : Finset V) (X : Finset ℕ) (hE : #E = p₁ w)
    (hcardX : #X = #E) (hO : #O ≤ #Z)
    (hwin : 2 * #X ≤ (c.path.length - 2 + 2 -
      max 1 (c.path.length - a + 1)) + #O) :
    2 * p₁ w ≤ a - 1 + #Z := by
  classical
  have hwinO : 2 * #X ≤ a - 1 + #O := by
    calc
      2 * #X ≤ (c.path.length - 2 + 2 -
        max 1 (c.path.length - a + 1)) + #O := hwin
      _ ≤ a - 1 + #O := Nat.add_le_add_right hterm _
  have hwinZ : 2 * #X ≤ a - 1 + #Z :=
    hwinO.trans (Nat.add_le_add_left hO (a - 1))
  calc
    2 * p₁ w = 2 * #E := by rw [hE]
    _ = 2 * #X := by rw [hcardX]
    _ ≤ a - 1 + #Z := hwinZ

private theorem protected_card_bound
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {k : ℕ} {Z Prot : Finset V}
    {c : Sys V} {w : V} {O : Finset ℕ} {Ypos : Finset V}
    (hcardY : #Ypos = #O)
    (hYsubProt : ∀ (_hprotect : ∀ (j : ℕ) (_hj : j < k - 1)
        (hjc : j < c.path.length), ¬ G.Adj w (c.path[j]'hjc)),
      Ypos ⊆ Z \ Prot)
    (_hprotect : ∀ (j : ℕ) (_hj : j < k - 1)
        (hjc : j < c.path.length), ¬ G.Adj w (c.path[j]'hjc)) :
    #O ≤ #(Z \ Prot) := by
  rw [← hcardY]
  exact Finset.card_le_card (hYsubProt _hprotect)

private theorem protected_nat_bound
    {a n q o e : ℕ}
    (hterm : n - 2 + 2 - max 1 (n - a + 1) ≤ a - 1)
    (hwin : 2 * e ≤ (n - 2 + 2 - max 1 (n - a + 1)) + o)
    (hOp : o ≤ q) :
    2 * e ≤ a - 1 + q := by
  calc
    2 * e ≤ (n - 2 + 2 - max 1 (n - a + 1)) + o := hwin
    _ ≤ a - 1 + o := Nat.add_le_add_right hterm _
    _ ≤ a - 1 + q := Nat.add_le_add_left hOp _

/-- Section 4: the chosen witness system on `W` and its return. -/
theorem exists_prefix (hS : Setting G d) {a : ℕ} {F W : Finset V}
    (hT : Threshold G d a F W) : ∃ P σ h k b p, Prefix G d a W P σ h k b p := by
  classical
  let LegalOn : Sys V → Prop := fun s =>
    s.Valid G ∧ LongCycles a s.cyc ∧ s.supp = W
  obtain ⟨sW, hsW, hlW, hsuppW⟩ := hT.sysW
  have hcardW : #W ≤ 2 * d := by
    rw [← hsuppW]
    exact hT.legal sW hsW hlW
  have hpath_le (s : Sys V) (hs : LegalOn s) : s.path.length ≤ 2 * d := by
    exact hS.short s.path hs.1.isPath
  let Ppred : ℕ → Prop := fun n => ∃ s : Sys V, LegalOn s ∧ s.path.length = n
  have hPpred : Ppred sW.path.length := ⟨sW, ⟨hsW, hlW, hsuppW⟩, rfl⟩
  have hlenW : sW.path.length ≤ 2 * d :=
    hpath_le sW ⟨hsW, hlW, hsuppW⟩
  let nmax := Nat.findGreatest Ppred (2 * d)
  have hnmax : Ppred nmax := by
    exact Nat.findGreatest_spec hlenW hPpred
  obtain ⟨s₀, hs₀, hs₀len⟩ := hnmax
  have hmax (s : Sys V) (hs : LegalOn s) : s.path.length ≤ s₀.path.length := by
    have hlen : s.path.length ≤ 2 * d := hpath_le s hs
    have hle : s.path.length ≤ nmax := Nat.le_findGreatest hlen
      ⟨s, hs, rfl⟩
    simpa [hs₀len] using hle
  let m := #W
  let k := m + a - 2 * d
  have hk_le_a : k ≤ a := by
    have hm : m ≤ 2 * d := by simpa [m] using hcardW
    dsimp [k, m]
    omega
  obtain ⟨τ, hτ, hτF, hcycle⟩ := hT.cycF
  obtain ⟨xF, hxF⟩ := hT.F_nonempty
  have hτx : τ xF ≠ xF := by
    intro hx
    have hc := hcycle xF hxF
    have hc1 : τ.cycleOf xF = 1 :=
      (Equiv.Perm.cycleOf_eq_one_iff τ).2 hx
    rw [hc1] at hc
    simp at hc
    have ha : 3 ≤ a := hT.three_le
    omega
  let tF := Sys.ofCycle τ xF
  have htF : tF.Valid G := Sys.ofCycle_valid hτ hτx
  have htFsupp : tF.supp = F :=
    (Sys.ofCycle_supp hτx).trans hτF
  have htFlen : tF.path.length = a := by
    calc
      tF.path.length = #(τ.cycleOf xF).support := Sys.ofCycle_length
      _ = a := hcycle xF hxF
  have hreplace_valid (s : Sys V) (hs : LegalOn s) :
      (⟨tF.path, s.cyc⟩ : Sys V).Valid G := by
    refine ⟨htF.isPath, hs.1.arc, ?_⟩
    intro y hy
    have hyF : y ∈ F := by
      rw [← htFsupp]
      exact by simp [Sys.supp, hy]
    have hyfix : s.cyc y = y := by
      by_contra hyne
      have hyW : y ∈ W := by
        rw [← hs.2.2]
        exact by simp [Sys.supp, Equiv.Perm.mem_support.mpr hyne]
      exact (Finset.disjoint_left.mp hT.disj hyW) hyF
    exact hyfix
  have hreplace_card (s : Sys V) (hs : LegalOn s) :
      #((⟨tF.path, s.cyc⟩ : Sys V).supp) =
        a + #s.cyc.support := by
    have hpathW : tF.path.toFinset ⊆ F := by
      intro y hy
      rw [← htFsupp]
      exact Finset.mem_union_left _ hy
    have hcycW : s.cyc.support ⊆ W := by
      intro y hy
      rw [← hs.2.2]
      exact Finset.mem_union_right _ hy
    have hdis : Disjoint tF.path.toFinset s.cyc.support := by
      rw [Finset.disjoint_left]
      intro y hyP hyC
      exact (Finset.disjoint_left.mp hT.disj (hcycW hyC)) (hpathW hyP)
    rw [show (⟨tF.path, s.cyc⟩ : Sys V).supp =
        tF.path.toFinset ∪ s.cyc.support by rfl]
    rw [Finset.card_union_of_disjoint hdis]
    have hnodup : tF.path.Nodup :=
      (Digraph.isDirectedPath_iff.mp htF.isPath).2.1
    rw [List.toFinset_card_of_nodup hnodup, htFlen]
  have hs₀len_ge_k : k ≤ s₀.path.length := by
    by_contra hlt
    have hrvalid := hreplace_valid s₀ hs₀
    have hrcard := hreplace_card s₀ hs₀
    have hlegal := hT.legal (⟨tF.path, s₀.cyc⟩ : Sys V) hrvalid hs₀.2.1
    rw [hrcard] at hlegal
    have hscard := Sys.Valid.card_supp hs₀.1
    rw [hs₀.2.2] at hscard
    dsimp [k, m] at hlt
    omega
  let v₀ : V := Classical.choice hS.nonempty
  let fe : Sys V → V := fun s => s.path.getLast?.getD v₀
  have fe_spec (s : Sys V) (hs : LegalOn s) :
      s.path.getLast? = some (fe s) := by
    have hn : s.path ≠ [] := (Digraph.isDirectedPath_iff.mp hs.1.isPath).1
    change s.path.getLast? = some (s.path.getLast?.getD v₀)
    rw [List.getLast?_eq_some_getLast hn]
    simp
  have degree_W (s : Sys V) (hs : LegalOn s) {w : V}
      (hw : s.path.getLast? = some w) :
      d ≤ #(W.filter (G.Adj w)) := by
    have hsub : univ.filter (G.Adj w) ⊆ W.filter (G.Adj w) := by
      intro y hy
      have hyadj : G.Adj w y := (Finset.mem_filter.mp hy).2
      have hyW := hT.heads s hs.1 hs.2.1 hs.2.2 w hw y hyadj
      exact Finset.mem_filter.mpr ⟨hyW, hyadj⟩
    exact (hS.deg w).trans (Finset.card_le_card hsub)
  have hs₀end := fe_spec s₀ hs₀
  have hs₀heads_path {y : V} (hy : G.Adj (fe s₀) y) :
      y ∈ s₀.path.toFinset := by
    have hyW := hT.heads s₀ hs₀.1 hs₀.2.1 hs₀.2.2 (fe s₀) hs₀end y hy
    have hySupp : y ∈ s₀.supp := by
      rw [hs₀.2.2]
      exact hyW
    rcases Finset.mem_union.mp hySupp with hyP | hyC
    · exact hyP
    · have hyne : s₀.cyc y ≠ y :=
        Equiv.Perm.mem_support.mp hyC
      have haC : 0 < #(s₀.cyc.cycleOf y).support := by
        have hcyc : (s₀.cyc.cycleOf y).support.Nonempty := by
          rw [Equiv.Perm.support_cycleOf_nonempty]
          exact hyne
        exact Finset.card_pos.mpr hcyc
      have happvalid :=
        Sys.appendCycle_valid hs₀.1 hs₀end hyne hy
      have happ : LegalOn (s₀.appendCycle y) := by
        refine ⟨happvalid, Sys.appendCycle_longCycles hs₀.2.1, ?_⟩
        exact Sys.appendCycle_supp hs₀.1 hyne |>.trans hs₀.2.2
      have hlen := Sys.appendCycle_length (s := s₀) (y := y)
      have hmax' := hmax (s₀.appendCycle y) happ
      rw [hlen] at hmax'
      omega
  have hs₀len_ge_d : d ≤ s₀.path.length := by
    have hd := degree_W s₀ hs₀ hs₀end
    have hsub : W.filter (G.Adj (fe s₀)) ⊆ s₀.path.toFinset := by
      intro y hy
      exact hs₀heads_path (Finset.mem_filter.mp hy).2
    have hcard : #(s₀.path.toFinset) = s₀.path.length :=
      List.toFinset_card_of_nodup (Digraph.isDirectedPath_iff.mp hs₀.1.isPath).2.1
    have hd' := hd.trans (Finset.card_le_card hsub)
    exact hcard ▸ hd'
  have hs₀len_gt_k : k < s₀.path.length := by
    have ha : a + 2 ≤ d := hT.add_two_le
    omega
  have h_infix_getElem (L : List V) (i : ℕ) (hi : i + 1 < L.length) :
      [L[i], L[i + 1]] <:+: L := by
    refine ⟨L.take i, L.drop (i + 2), ?_⟩
    have hdrop : L.drop i = [L[i], L[i + 1]] ++ L.drop (i + 2) := by
      induction i generalizing L with
      | zero =>
        cases L with
        | nil => simp at hi
        | cons x xs =>
          cases xs with
          | nil => simp at hi
          | cons y ys => simp [List.drop]
      | succ i ih =>
        cases L with
        | nil => simp at hi
        | cons x xs =>
          have hi' : i + 1 < xs.length := by simpa using hi
          exact ih xs hi' |>.trans (by simp [List.drop, Nat.add_assoc])
    have ht := List.take_append_drop i L
    calc
      L.take i ++ [L[i], L[i + 1]] ++ L.drop (i + 2) =
          L.take i ++ ([L[i], L[i + 1]] ++ L.drop (i + 2)) := by
            simp [List.append_assoc]
      _ = L.take i ++ L.drop i := by rw [hdrop]
      _ = L := ht
  let Prot : Finset V := (s₀.path.take (k - 1)).toFinset
  let El₁ : Finset V := W \ Prot
  let asg : Sys V → V → Option V := fun s => s.asg
  let Fam₁ : Set (Sys V) := {s | LegalOn s ∧ s.path.head? = s₀.path.head?}
  let R₁ : Finset V := endR asg fe Fam₁ El₁ s₀
  let Q₁ : Finset V := endQ asg fe Fam₁ El₁ s₀
  let I₁ : Finset V := R₁ ∩ Q₁
  let Z₁ : Finset V := W \ (R₁ ∪ Q₁)
  have hc₀₁ : s₀ ∈ Fam₁ := by
    exact ⟨hs₀, rfl⟩
  have hfe_mem (s : Sys V) (hs : LegalOn s) : fe s ∈ s.supp := by
    have hn : s.path ≠ [] := (Digraph.isDirectedPath_iff.mp hs.1.isPath).1
    have hmem : s.path.getLast hn ∈ s.path := List.getLast_mem hn
    have heq : fe s = s.path.getLast hn := by
      change s.path.getLast?.getD v₀ = s.path.getLast hn
      rw [List.getLast?_eq_some_getLast hn]
      rfl
    have hmem' : fe s ∈ s.path := by
      rw [heq]
      exact hmem
    exact by simp [Sys.supp, hmem']
  have hProtW : Prot ⊆ W := by
    intro x hx
    have hx' : x ∈ s₀.path.take (k - 1) := by
      simpa [Prot] using hx
    have hx'' : x ∈ s₀.path := List.mem_of_mem_take hx'
    rw [← hs₀.2.2]
    exact Finset.mem_union_left _ (by simpa using hx'')
  have hs₀last_idx : s₀.path[s₀.path.length - 1]'(by omega) = fe s₀ := by
    have hlast' : s₀.path[s₀.path.length - 1]? = some (fe s₀) := by
      simpa [List.getLast?_eq_getElem?] using hs₀end
    exact Option.some.inj
      ((List.getElem?_eq_getElem (by omega)).symm.trans hlast')
  have hprot_mem {i : ℕ} (hi : i < k - 1) :
      s₀.path[i] ∈ Prot := by
    have hi' : i < (s₀.path.take (k - 1)).length := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
      exact hi
    simp only [Prot, List.mem_toFinset]
    rw [← List.getElem_take]
    exact List.getElem_mem hi'
  have hnotProtEnd : fe s₀ ∉ Prot := by
    intro hx
    have hx' : fe s₀ ∈ s₀.path.take (k - 1) := by
      simpa [Prot] using hx
    obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hx'
    have hi' : i < k - 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)] at hi
      exact hi
    have hval' : s₀.path[i] = fe s₀ := by
      exact (List.getElem_take).symm.trans hval
    have hidx := (hs₀.1.isPath.nodup.getElem_inj_iff).mp
      (hval'.trans hs₀last_idx.symm)
    omega
  have hel₁ : fe s₀ ∈ El₁ := by
    refine Finset.mem_sdiff.mpr ⟨?_, hnotProtEnd⟩
    rw [← hs₀.2.2]
    exact hfe_mem s₀ hs₀
  have hinj₁ :
      ∀ c ∈ Fam₁, ∀ u v y, asg c u = some y → asg c v = some y → u = v := by
    intro c hc u v y hu hv
    exact (hc.1.1.asg_inj hu hv)
  have himg₁ :
      ∀ c ∈ Fam₁, ∀ y, (∃ u, asg c u = some y) ↔
        (∃ u, asg s₀ u = some y) := by
    intro c hc y
    have hcV := hc.1.1
    have h₀V := hs₀.1
    have hcSupp : c.supp = W := hc.1.2.2
    rw [hcV.exists_asg_eq_some_iff, h₀V.exists_asg_eq_some_iff]
    simp [hcSupp, hs₀.2.2, hc.2]
  have hR₁El : R₁ ⊆ El₁ := by
    exact endR_subset (asg := asg) (fe := fe) (Fam := Fam₁) (El := El₁)
      (c₀ := s₀)
  have hR₁sub : R₁ ⊆ W := by
    intro x hx
    exact (Finset.mem_sdiff.mp (hR₁El hx)).1
  have hQ₁sub : Q₁ ⊆ W := by
    intro y hy
    have hy' : ∃ u ∈ R₁, asg s₀ u = some y := by
      simpa [Q₁, endQ] using hy
    rcases hy' with ⟨u, hu, huy⟩
    have hys : y ∈ s₀.supp :=
      (hs₀.1.exists_asg_eq_some_iff).mp ⟨u, huy⟩ |>.1
    simpa [hs₀.2.2] using hys
  have hdeg_R₁ {w : V} (hw : w ∈ R₁) :
      d ≤ #(W.filter (G.Adj w)) := by
    obtain ⟨c, hc⟩ := exists_isWitness (asg := asg) (fe := fe) (Fam := Fam₁)
      (El := El₁) (c₀ := s₀) hc₀₁ hel₁ hw
    have hcLast : c.path.getLast? = some w := by
      rw [fe_spec c hc.1.1, hc.2.1]
    exact degree_W c hc.1.1 hcLast
  have hblank₁ {c : Sys V} {w : V} (hc : IsWitness asg fe Fam₁ El₁ s₀ c w)
      (hw : w ∈ R₁) :
      R₁.filter (fun y => asg c y = none) = {w} := by
    ext y
    constructor
    · intro hy
      have hyR := (Finset.mem_filter.mp hy).1
      have hynone := (Finset.mem_filter.mp hy).2
      have hyW : y ∈ W := hR₁sub hyR
      have hySupp : y ∈ c.supp := by
        rw [hc.1.1.2.2]
        exact hyW
      have hlast : c.path.getLast? = some w := by
        rw [fe_spec c hc.1.1, hc.2.1]
      have hnone := (hc.1.1.1.asg_eq_none_iff).mp hynone
      rcases hnone with hyoff | hylast
      · exact False.elim (hyoff hySupp)
      · have : y = w := Option.some.inj (hylast.symm.trans hlast)
        simp [this]
    · intro hy
      have hyw : y = w := by simpa using hy
      subst y
      simp only [Finset.mem_filter]
      exact ⟨hw, by
        rw [hc.1.1.1.asg_eq_none_iff]
        right
        rw [fe_spec c hc.1.1, hc.2.1]⟩
  have hcardR₁ : #R₁ = #Q₁ + 1 := by
    have hRmem : fe s₀ ∈ R₁ :=
      fe_mem_endR (asg := asg) (fe := fe) (Fam := Fam₁) (El := El₁)
        (c₀ := s₀) hc₀₁ hel₁
    have hcw := isWitness_ref (asg := asg) (fe := fe) (Fam := Fam₁)
      (El := El₁) (c₀ := s₀) hc₀₁
    have hcard := card_endR_eq (asg := asg) (fe := fe) (Fam := Fam₁)
      (El := El₁) (c₀ := s₀) (hinj := hinj₁) (himg := himg₁)
      hc₀₁ hcw
    rw [hblank₁ hcw hRmem] at hcard
    change #R₁ = 1 + #Q₁ at hcard
    omega
  have hcardW_RQZ :
      #W + #I₁ = #R₁ + #Q₁ + #Z₁ := by
    have hZ := Finset.card_sdiff_add_card_eq_card
      (Finset.union_subset hR₁sub hQ₁sub)
    have hU := Finset.card_inter_add_card_union R₁ Q₁
    dsimp [I₁, Z₁] at hZ hU ⊢
    omega
  let p₁ : V → ℕ := fun w => #((W \ Q₁).filter (G.Adj w))
  have hp₁_def (w : V) :
      p₁ w = #((W \ Q₁).filter (G.Adj w)) := rfl
  have hlow₁_of_empty {w : V} (hw : w ∈ R₁) (hI : #I₁ = 0) :
      2 * (d - #Q₁) ≤ 2 * p₁ w := by
    have hd := hdeg_R₁ hw
    have hce := card_le_extra (G := G) Q₁ W w
    have hp : d ≤ #Q₁ + p₁ w := by
      dsimp [p₁]
      omega
    omega
  have hlow₁_sum (hI : 0 < #I₁) :
      #I₁ * (2 * d - #W + #Z₁ + 2) ≤
        2 * ∑ w ∈ I₁, p₁ w := by
    have hsum := sum_extra_heads (G := G) hS.oriented
      (I := I₁) (Q := Q₁) (W := W) inter_subset_right hQ₁sub
      (d := d) (by
        intro w hw
        exact hdeg_R₁ (inter_subset_left hw))
    have hrel : #W + #I₁ = 2 * #Q₁ + 1 + #Z₁ := by
      omega
    have htarget :
        2 * ∑ w ∈ I₁, p₁ w +
            2 * (#I₁ * #Q₁) ≥
          #I₁ * (2 * d + #I₁ + 1) := by
      simpa [p₁, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsum
    by_cases hq : 2 * #Q₁ ≤ 2 * d + #I₁ + 1
    · have hsub :
          2 * d - #W + #Z₁ + 2 =
            2 * d + #I₁ + 1 - 2 * #Q₁ := by
        omega
      have hmul :
          #I₁ * (2 * d + #I₁ + 1 - 2 * #Q₁) +
              2 * (#I₁ * #Q₁) =
            #I₁ * (2 * d + #I₁ + 1) := by
        calc
          #I₁ * (2 * d + #I₁ + 1 - 2 * #Q₁) +
              2 * (#I₁ * #Q₁) =
              #I₁ * (2 * d + #I₁ + 1 - 2 * #Q₁) +
                #I₁ * (2 * #Q₁) := by ring
          _ = #I₁ * (2 * d + #I₁ + 1) := by
            rw [Nat.mul_sub_left_distrib]
            have hm := Nat.mul_le_mul_left #I₁ hq
            omega
      have hrewrite :
          #I₁ * (2 * d - #W + #Z₁ + 2) +
              2 * (#I₁ * #Q₁) =
            #I₁ * (2 * d + #I₁ + 1) := by
        rw [hsub]
        exact hmul
      have hadd := htarget
      have hadd' :
          #I₁ * (2 * d - #W + #Z₁ + 2) +
              2 * (#I₁ * #Q₁) ≤
            2 * ∑ w ∈ I₁, p₁ w + 2 * (#I₁ * #Q₁) := by
        rw [hrewrite]
        exact hadd
      omega
    · have hz : 2 * d - #W + #Z₁ + 2 = 0 := by
        omega
      rw [hz]
      simp
  have hlow₁_max (hI : 0 < #I₁) :
      ∃ w ∈ I₁, #I₁ * (2 * d - #W + #Z₁ + 2) ≤ 2 * (#I₁ * p₁ w) := by
    let Im := I₁.image p₁
    have hIn : I₁.Nonempty := Finset.card_pos.mp hI
    have hIm : Im.Nonempty := Finset.image_nonempty.mpr hIn
    let pm := Im.max' hIm
    have hpm : pm ∈ Im := Finset.max'_mem Im hIm
    obtain ⟨wₘ, hwm, hwmp⟩ := Finset.mem_image.mp hpm
    have hmax : ∀ w ∈ I₁, p₁ w ≤ p₁ wₘ := by
      intro w hw
      have hwp : p₁ w ∈ Im := Finset.mem_image.mpr ⟨w, hw, rfl⟩
      calc
        p₁ w ≤ pm := Finset.le_max' Im _ hwp
        _ = p₁ wₘ := hwmp.symm
    have hsum_le : (∑ w ∈ I₁, p₁ w) ≤ #I₁ * p₁ wₘ := by
      calc
        (∑ w ∈ I₁, p₁ w) ≤ ∑ w ∈ I₁, p₁ wₘ := by
          exact Finset.sum_le_sum (fun w hw => hmax w hw)
        _ = #I₁ * p₁ wₘ := by
          apply Finset.sum_const_nat
          intro w hw
          rfl
    refine ⟨wₘ, hwm, ?_⟩
    have hs := hlow₁_sum hI
    omega
  have hpathLower (s : Sys V) (hs : LegalOn s) :
      k ≤ s.path.length := by
    by_contra hlt
    have hrvalid := hreplace_valid s hs
    have hrcard := hreplace_card s hs
    have hlegal := hT.legal (⟨tF.path, s.cyc⟩ : Sys V) hrvalid hs.2.1
    rw [hrcard] at hlegal
    have hscard := Sys.Valid.card_supp hs.1
    rw [hs.2.2] at hscard
    dsimp [k, m] at hlt
    omega
  have hnotR_prefix {i : ℕ} (hi : i < k - 1) :
      s₀.path[i] ∉ R₁ := by
    intro hR
    exact (Finset.mem_sdiff.mp (hR₁El hR)).2 (hprot_mem hi)
  have hnotQ_prefix {i : ℕ} (hi : i < k) :
      s₀.path[i] ∉ Q₁ := by
    intro hQ
    have hQ' : ∃ u ∈ R₁, asg s₀ u = some s₀.path[i] := by
      simpa [Q₁, endQ] using hQ
    by_cases hi0 : i = 0
    · subst i
      obtain ⟨u, hu, huy⟩ := hQ'
      have hno : ¬∃ u, asg s₀ u = some s₀.path[0] := by
        intro he
        have he' := (hs₀.1.exists_asg_eq_some_iff).mp he
        have hhead : s₀.path.head? = some s₀.path[0] := by
          rw [List.head?_eq_getElem?,
            List.getElem?_eq_getElem (by omega)]
        exact he'.2 hhead
      exact hno ⟨u, huy⟩
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      obtain ⟨u, hu, huy⟩ := hQ'
      have hprev : i - 1 < k - 1 := by omega
      have hpair := h_infix_getElem s₀.path (i - 1) (by omega)
      have hasg :
          asg s₀ s₀.path[i - 1] = some s₀.path[i] := by
        change s₀.asg s₀.path[i - 1] = some s₀.path[i]
        apply (hs₀.1.asg_eq_some_iff).2
        right
        simpa [Nat.sub_add_cancel hi1] using hpair
      have heq := hinj₁ s₀ hc₀₁ u s₀.path[i - 1] s₀.path[i] huy hasg
      exact hnotR_prefix hprev (heq ▸ hu)
  have hnotQ_opt {i : ℕ} (hi : i < k) {y : V}
      (hval : s₀.path[i]? = some y) : y ∉ Q₁ := by
    have hi_len : i < s₀.path.length := by omega
    have hval' : s₀.path[i]'hi_len = y := by
      exact Option.some.inj ((List.getElem?_eq_getElem hi_len).symm.trans hval)
    intro hy
    exact hnotQ_prefix hi (by simpa [hval'] using hy)
  have hProtZ : Prot ⊆ Z₁ := by
    intro x hx
    have hx' : x ∈ s₀.path.take (k - 1) := by
      simpa [Prot] using hx
    obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hx'
    have hi' : i < k - 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)] at hi
      exact hi
    have hvals : s₀.path[i] = x := (List.getElem_take).symm.trans hval
    have hxW : x ∈ W := hProtW hx
    have hxR : x ∉ R₁ := by
      simpa [hvals] using hnotR_prefix hi'
    have hxQ : x ∉ Q₁ := by
      intro hxq
      exact hnotQ_prefix (Nat.lt_of_lt_of_le hi' (Nat.sub_le _ _))
        (by simpa [hvals] using hxq)
    exact Finset.mem_sdiff.mpr ⟨hxW, by
      intro hxU
      rcases Finset.mem_union.mp hxU with hxR' | hxQ'
      · exact hxR hxR'
      · exact hxQ hxQ'⟩
  have hcardProt : #Prot = k - 1 := by
    dsimp [Prot]
    rw [List.toFinset_card_of_nodup
      (hs₀.1.isPath.nodup.sublist (List.take_sublist (k - 1) s₀.path))]
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hprefix (c : Sys V) {w : V}
      (hc : IsWitness asg fe Fam₁ El₁ s₀ c w) :
      ∀ j, j < k → c.path[j]? = s₀.path[j]? := by
    intro j
    induction j with
    | zero =>
        intro hj
        have hcne : c.path ≠ [] := hc.1.1.1.isPath.1
        have hsne : s₀.path ≠ [] := hs₀.1.isPath.1
        have hcpos : 0 < c.path.length := List.length_pos_iff.mpr hcne
        have hspos : 0 < s₀.path.length := List.length_pos_iff.mpr hsne
        have hhead : c.path[0] = s₀.path[0] := by
          have hh : c.path[0]? = s₀.path[0]? := by
            simpa [List.head?_eq_getElem?] using hc.1.2
          rw [List.getElem?_eq_getElem hcpos,
            List.getElem?_eq_getElem hspos] at hh
          exact Option.some.inj hh
        rw [List.getElem?_eq_getElem hcpos,
          List.getElem?_eq_getElem hspos]
        exact congrArg some hhead
    | succ j ih =>
        intro hj
        have hjref : j < s₀.path.length := by omega
        have hopt := ih (by omega)
        have hsome : c.path[j]? = some s₀.path[j] := by
          calc
            c.path[j]? = s₀.path[j]? := hopt
            _ = some s₀.path[j] := List.getElem?_eq_getElem hjref
        obtain ⟨hjc, hjval⟩ := List.getElem?_eq_some_iff.mp hsome
        have hjref' : j + 1 < s₀.path.length := by omega
        have hpair := h_infix_getElem s₀.path j hjref'
        have hasg₀ :
            asg s₀ s₀.path[j] = some s₀.path[j + 1] := by
          change s₀.asg s₀.path[j] = some s₀.path[j + 1]
          exact (hs₀.1.asg_eq_some_iff).2 (Or.inr hpair)
        have hagree := hc.2.2 (s₀.path[j]) (hnotR_prefix (by omega))
        change c.asg s₀.path[j] = s₀.asg s₀.path[j] at hagree
        have hasgc : c.asg c.path[j] = some s₀.path[j + 1] := by
          calc
            c.asg c.path[j] = c.asg s₀.path[j] := by rw [hjval]
            _ = s₀.asg s₀.path[j] := hagree
            _ = some s₀.path[j + 1] := hasg₀
        rcases (hc.1.1.1.asg_eq_some_iff).mp hasgc with hcyc | hpairc
        · exact (hcyc.1 (hc.1.1.1.fix _ (List.getElem_mem hjc))).elim
        · obtain ⟨hnext, hval⟩ :=
            next_getElem hc.1.1.1.isPath.nodup hjc hpairc
          have hopt' : c.path[j + 1]? = some s₀.path[j + 1] := by
            rw [List.getElem?_eq_getElem hnext]
            exact congrArg some hval
          exact hopt'.trans (List.getElem?_eq_getElem (by omega)).symm
  have hprot_c (c : Sys V) {w : V}
      (hc : IsWitness asg fe Fam₁ El₁ s₀ c w)
      {x : V} (hx : x ∈ Prot) : x ∈ c.path := by
    have hx' : x ∈ s₀.path.take (k - 1) := by
      simpa [Prot] using hx
    obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hx'
    have hi' : i < k - 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)] at hi
      exact hi
    have hopt := hprefix c hc i (by omega)
    have hsome : c.path[i]? = some s₀.path[i] := by
      calc
        c.path[i]? = s₀.path[i]? := hopt
        _ = some s₀.path[i] := by
          rw [List.getElem?_eq_getElem (by omega)]
    obtain ⟨hic, hvalc⟩ := List.getElem?_eq_some_iff.mp hsome
    have hvals : s₀.path[i] = x := (List.getElem_take).symm.trans hval
    have hvalc' : c.path[i] = x := hvalc.trans hvals
    rw [← hvalc']
    exact List.getElem_mem hic
  have h_extra_path
      {c : Sys V} {w y : V}
      (hc : IsWitness asg fe Fam₁ El₁ s₀ c w) (hw : w ∈ R₁)
      (hyWQ : y ∈ W \ Q₁) (hy : G.Adj w y) :
      ∃ j, j < c.path.length ∧ c.path[j]? = some y ∧
        c.path.length - j ≤ a := by
    exact extra_path_of_witness
      (hS := hS) (hT := hT) (Fam := Fam₁) (Prot := Prot) (k := k)
      (hlegal := fun {s} hs => by exact hs.1)
      (hFam := fun {s} hs hh => by exact ⟨hs, hh⟩)
      (hhead := fun {s} hs => by exact hs.2)
      (hpathLower := hpathLower) (hfe_mem := hfe_mem)
      (hfe_spec := fun s hs => fe_spec s hs)
      (hmemQ := fun {c w x y} hc hw hxy =>
        sys_mem_endQ (asg := asg) (fe := fe) (Fam := Fam₁) (El := El₁)
          (s₀ := s₀)
          hinj₁ himg₁ hc₀₁ hc hw hxy)
      (hmemR := fun {c c' w v} hc hw hc' hv hfe hagree =>
        sys_mem_endR (asg := asg) (fe := fe) (Fam := Fam₁) (El := El₁)
          (s₀ := s₀)
          hc₀₁ hel₁ hc hw hc' hv hfe hagree)
      (hprefix := hprefix) (hprot_c := hprot_c)
      (hs₀len := hs₀len_ge_k) (hProt := by simp [Prot])
      (h_infix_getElem := h_infix_getElem)
      (hc := hc) (hw := hw) (hyWQ := hyWQ) (hy := hy)
  have hupper
            {c : Sys V} {w : V}
            (hc : IsWitness asg fe Fam₁ El₁ s₀ c w) (hw : w ∈ R₁) :
            2 * p₁ w ≤ a - 1 + #Z₁ ∧
              (∀ (hprotect : ∀ (j : ℕ) (hj : j < k - 1)
                  (hjc : j < c.path.length),
                  ¬ G.Adj w (c.path[j]'hjc)),
                2 * p₁ w ≤ a - 1 + (#Z₁ - (k - 1))) := by
    obtain ⟨E, X, O, Ypos, hE, hcardX, hXsub, hcardY, hYsub, hO,
        hwin, hYsubProt⟩ :=
      window_data_of_witness
        (hS := hS) (_hT := hT) (asg := asg) (Fam := Fam₁) (El := El₁)
        (Prot := Prot) (Z := Z₁) (h_asg := by intro s x; rfl)
        (hlegal := fun {s} hs => by exact hs.1)
        (hfe_spec := fun s hs => fe_spec s hs) (hprefix := hprefix)
        (hProt := by simp [Prot]) (hk_s₀ := hs₀len_ge_k)
        (hZ := by simp [Z₁, R₁, Q₁])
        (h_infix_getElem := h_infix_getElem)
        (hmemQ := fun {c w x y} hc hw hxy =>
          sys_mem_endQ (asg := asg) (fe := fe) (Fam := Fam₁) (El := El₁)
            (s₀ := s₀) hinj₁ himg₁ hc₀₁ hc hw hxy)
        (h_extra_path := h_extra_path) (p₁ := p₁)
        (hp₁ := by simpa [hp₁_def, asg, sysAsg]) (hc := hc) (hw := hw)
    have hcardZProt := card_sdiff_eq_sub hProtZ hcardProt
    have hterm := window_term (n := c.path.length) hT.three_le
    refine ⟨window_bound_first hterm p₁ E X hE hcardX hO hwin, ?_⟩
    intro hprotect
    have hOp := protected_card_bound hcardY hYsubProt hprotect
    have hnat := protected_nat_bound (a := a) (n := c.path.length)
      (q := #(Z₁ \ Prot)) (o := #O) (e := #X) hterm hwin hOp
    calc
      2 * p₁ w = 2 * #E := by rw [hE]
      _ = 2 * #X := by rw [hcardX]
      _ ≤ a - 1 + #(Z₁ \ Prot) := hnat
      _ = a - 1 + (#Z₁ - (k - 1)) := by rw [hcardZProt]
  have hk_two : 2 ≤ k := by
    by_cases hI : #I₁ = 0
    · have hRmem : fe s₀ ∈ R₁ :=
        fe_mem_endR (asg := asg) (fe := fe) (Fam := Fam₁) (El := El₁)
          (c₀ := s₀) hc₀₁ hel₁
      have hcw := isWitness_ref (asg := asg) (fe := fe) (Fam := Fam₁)
        (El := El₁) (c₀ := s₀) hc₀₁
      have hlow := hlow₁_of_empty hRmem hI
      have hu := (hupper hcw hRmem).1
      have hcard : #W = 2 * #Q₁ + 1 + #Z₁ := by
        omega
      dsimp [k, m]
      omega
    · have hIpos : 0 < #I₁ := Nat.pos_of_ne_zero hI
      obtain ⟨w, hwI, hlow⟩ := hlow₁_max hIpos
      obtain ⟨c, hc⟩ := exists_isWitness_fast
        (asg := asg) (fe := fe) (Fam := Fam₁) (El := El₁) (c₀ := s₀)
        hc₀₁ hel₁ (inter_subset_left hwI)
      have hu := (hupper hc (inter_subset_left hwI)).1
      have hcancel : 2 * d - #W + #Z₁ + 2 ≤ a - 1 + #Z₁ := by
        exact cancel_mul_two_bound (i := #I₁)
          (x := 2 * d - #W + #Z₁ + 2) (p := p₁ w)
          (y := a - 1 + #Z₁) hIpos hlow hu
      dsimp [k, m]
      omega
  have hlen_gt_k_of_Q {c : Sys V} {w : V}
      (hc : IsWitness asg fe Fam₁ El₁ s₀ c w) (hwQ : w ∈ Q₁) :
      k < c.path.length := by
    by_contra hnot
    have hle : c.path.length ≤ k := Nat.le_of_not_gt hnot
    have hlast : c.path.getLast? = some w := by
      rw [fe_spec c hc.1.1, hc.2.1]
    have hlast' : c.path[c.path.length - 1]? = some w := by
      exact (List.getLast?_eq_getElem?).symm.trans hlast
    let i := c.path.length - 1
    have hi : i < k := by
      dsimp [i]
      omega
    have hopt := hprefix c hc i hi
    have hi_s₀ : i < s₀.path.length := by omega
    have hsome : c.path[i]? = some s₀.path[i] := by
      calc
        c.path[i]? = s₀.path[i]? := hopt
        _ = some s₀.path[i] := List.getElem?_eq_getElem hi_s₀
    have hval : s₀.path[i] = w := by
      have hlast_i : c.path[i]? = some w := by
        simpa [i] using hlast'
      exact Option.some.inj (hsome.symm.trans hlast_i)
    exact hnotQ_prefix hi (hval.symm ▸ hwQ)
  obtain ⟨c, w, hc, hwR, hlen, hbase⟩ :
      ∃ (c : Sys V) (w : V),
        IsWitness asg fe Fam₁ El₁ s₀ c w ∧ w ∈ R₁ ∧
          k < c.path.length ∧ a - k + #Z₁ + 1 ≤ 2 * p₁ w := by
    by_cases hI : #I₁ = 0
    · have hRmem : fe s₀ ∈ R₁ :=
        fe_mem_endR (asg := asg) (fe := fe) (Fam := Fam₁) (El := El₁)
          (c₀ := s₀) hc₀₁ hel₁
      have hcw := isWitness_ref (asg := asg) (fe := fe) (Fam := Fam₁)
        (El := El₁) (c₀ := s₀) hc₀₁
      have hlow := hlow₁_of_empty hRmem hI
      have hcard : #W = 2 * #Q₁ + 1 + #Z₁ := by
        omega
      refine ⟨s₀, fe s₀, hcw, hRmem, hs₀len_gt_k, ?_⟩
      dsimp [k, m]
      exact empty_base_bound hcardW hcard hlow
    · have hIpos : 0 < #I₁ := Nat.pos_of_ne_zero hI
      obtain ⟨w, hwI, hlow⟩ := hlow₁_max hIpos
      have hwR := mem_left_of_inter_eq (I := I₁) (A := R₁) (B := Q₁)
        (by rfl) hwI
      have hwQ := mem_right_of_inter_eq (I := I₁) (A := R₁) (B := Q₁)
        (by rfl) hwI
      obtain ⟨c, hc⟩ := exists_isWitness_fast
        (asg := asg) (fe := fe) (Fam := Fam₁) (El := El₁) (c₀ := s₀)
        hc₀₁ hel₁ (inter_subset_left hwI)
      have hlen := hlen_gt_k_of_Q hc hwQ
      have hcancel : 2 * d - #W + #Z₁ + 2 ≤ 2 * p₁ w := by
        exact cancel_mul_two_bound (i := #I₁)
          (x := 2 * d - #W + #Z₁ + 2) (p := p₁ w)
          (y := 2 * p₁ w) hIpos hlow le_rfl
      refine ⟨c, w, hc, hwR, hlen, ?_⟩
      dsimp [k, m]
      exact cancel_to_base_expr hcancel
  have hk1_le_z : k - 1 ≤ #Z₁ := by
    have hcard := Finset.card_le_card hProtZ
    rw [hcardProt] at hcard
    exact hcard
  have hextra :
      ∃ j, j < k - 1 ∧ j < c.path.length ∧
        ∃ y, c.path[j]? = some y ∧ G.Adj w y := by
    exact extra_head_exists_of_bounds hbase hk1_le_z ((hupper hc hwR).2)
  have hlast_c : c.path.getLast? = some w := by
    rw [fe_spec c hc.1.1, hc.2.1]
  have hkeq : k + 2 * d = #W + a := by
    dsimp [k, m] at hk_two ⊢
    exact eq_add_of_two_sub hk_two
  have hpathLower' (s : Sys V) (hs : s.Valid G)
      (hlong : LongCycles a s.cyc) (hsupp : s.supp = W) :
      k ≤ s.path.length := by
    exact hpathLower s ⟨hs, hlong, hsupp⟩
  exact prefix_finish hc hwR hc.1.1.1 hc.1.1.2.1 hc.1.1.2.2 hlast_c hlen hkeq
    hextra hs₀len_ge_k hprefix hnotQ_opt h_extra_path hpathLower'

end Papers.arxiv_2612_09406
