module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), provided
without warranties. Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.SupportBigAux

/-!
# Auxiliary threshold construction for Section 3
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Digraph V} [DecidableRel G.Adj] {d : ℕ}

private lemma big_cyc_support_nonempty (hS : Setting G d) {s : Sys V}
    (hs : s.Valid G) (hbig : 2 * d < #s.supp) :
    s.cyc.support.Nonempty := by
  have hpath : s.path.length ≤ 2 * d := hS.short s.path hs.isPath
  have hcard := Sys.Valid.card_supp hs
  have hpos : 0 < #s.cyc.support := by
    omega
  exact Finset.card_pos.mp hpos

private lemma cycle_card_le_univ {p : Perm V} {x : V} :
    #(p.cycleOf x).support ≤ Fintype.card V := by
  apply card_le_card
  intro y hy
  simp

omit [DecidableRel G.Adj] in
private lemma cycle_end_path {c : Perm V} (hc : c.IsCycle)
    (hca : IsArcPerm G c) {x : V} (hx : x ∈ c.support) :
    ∃ P : List V, G.IsDirectedPath P ∧ P.getLast? = some x ∧
      (∀ y ∈ P, y ∈ c.support) ∧ #c.support ≤ P.length := by
  have hxm : c x ≠ x := Equiv.Perm.mem_support.mp hx
  let t : Sys V := Sys.ofCycle c (c x)
  have ht : t.Valid G := Sys.ofCycle_valid hca (by
    intro h
    exact hxm (c.injective h))
  have hcycle : c.cycleOf (c x) = c := hc.cycleOf_eq (by
    intro h
    exact hxm (c.injective h))
  refine ⟨t.path, ht.isPath, ?_, ?_, ?_⟩
  · rw [show t = Sys.ofCycle c (c x) from rfl,
      Sys.ofCycle_getLast (by
        intro h
        exact hxm (c.injective h))]
    simp
  · intro y hy
    have hy' : y ∈ t.path.toFinset := List.mem_toFinset.mpr hy
    rw [show t = Sys.ofCycle c (c x) from rfl,
      Sys.ofCycle_path_toFinset] at hy'
    simpa [hcycle] using hy'
  · rw [show t = Sys.ofCycle c (c x) from rfl,
      Sys.ofCycle_length, hcycle]

omit [DecidableRel G.Adj] in
private lemma cycle_start_path {c : Perm V} (hc : c.IsCycle)
    (hca : IsArcPerm G c) {x : V} (hx : x ∈ c.support) :
    ∃ P : List V, G.IsDirectedPath P ∧ P.head? = some x ∧
      (∀ y ∈ P, y ∈ c.support) ∧ #c.support ≤ P.length := by
  have hxm : c x ≠ x := Equiv.Perm.mem_support.mp hx
  let t : Sys V := Sys.ofCycle c x
  have ht : t.Valid G := Sys.ofCycle_valid hca hxm
  have hcycle : c.cycleOf x = c := hc.cycleOf_eq hxm
  refine ⟨t.path, ht.isPath, ?_, ?_, ?_⟩
  · rw [show t = Sys.ofCycle c x from rfl, Sys.ofCycle_head hxm]
  · intro y hy
    have hy' : y ∈ t.path.toFinset := List.mem_toFinset.mpr hy
    rw [show t = Sys.ofCycle c x from rfl,
      Sys.ofCycle_path_toFinset] at hy'
    simpa [hcycle] using hy'
  · rw [show t = Sys.ofCycle c x from rfl,
      Sys.ofCycle_length, hcycle]

private lemma reflTransGen_mono_local {α : Type*} {r s : α → α → Prop}
    {x y : α} (h : ∀ u v, r u v → s u v) :
    Relation.ReflTransGen r x y → Relation.ReflTransGen s x y
  | .refl => .refl
  | .tail hxy huv => (reflTransGen_mono_local h hxy).tail (h _ _ huv)

private lemma support_mul_of_disjoint_local {p q : Perm V}
    (h : p.Disjoint q) : (p * q).support = p.support ∪ q.support := by
  ext x
  constructor
  · intro hx
    by_contra hnot
    have hp : p x = x := by
      by_contra hpx
      exact hnot (mem_union.mpr (Or.inl (Equiv.Perm.mem_support.mpr hpx)))
    have hq : q x = x := by
      by_contra hqx
      exact hnot (mem_union.mpr (Or.inr (Equiv.Perm.mem_support.mpr hqx)))
    exact (Equiv.Perm.mem_support.mp hx) (by
      simp [Equiv.Perm.mul_apply, hp, hq])
  · intro hx
    rcases mem_union.mp hx with hp | hq
    · have hqfix : q x = x := by
        rcases h x with hpx | hqx
        · exact (Equiv.Perm.mem_support.mp hp) hpx |>.elim
        · exact hqx
      apply Equiv.Perm.mem_support.mpr
      rw [Equiv.Perm.mul_apply, hqfix]
      exact Equiv.Perm.mem_support.mp hp
    · have hpfix : p x = x := by
        rcases h x with hpx | hqx
        · exact hpx
        · exact (Equiv.Perm.mem_support.mp hq) hqx |>.elim
      rw [h.commute.eq]
      apply Equiv.Perm.mem_support.mpr
      simp only [Equiv.Perm.mul_apply, hpfix]
      exact Equiv.Perm.mem_support.mp hq

private theorem detach_arc_of_endpoint
    (hS : Setting G d) {s : Sys V} (hs : s.Valid G)
    {w : V} (hw : s.path.getLast? = some w) {j : ℕ}
    (hj : j < s.path.length) (hadj : G.Adj w s.path[j]) :
    IsArcPerm G (s.detach j).cyc := by
  classical
  by_cases hj0 : j = 0
  · have hadj0 : G.Adj w s.path[0] := by
      have heq : s.path[j] = s.path[0] := by
        apply Option.some.inj
        calc
          some s.path[j] = s.path[j]? :=
            (List.getElem?_eq_getElem hj).symm
          _ = s.path[0]? := by rw [hj0]
          _ = some s.path[0] :=
            List.getElem?_eq_getElem (by omega)
      convert hadj using 1
      exact heq.symm
    have hhead0 : s.path.head? = some s.path[0] := by
      rw [List.head?_eq_getElem?]
      simp [show 0 < s.path.length by omega]
    have hhead : ∀ r, s.path.head? = some r → G.Adj w r := by
      intro r hr
      have hr0 : r = s.path[0] := by
        exact Option.some.inj (hr.symm.trans hhead0)
      simpa [hr0] using hadj0
    have hclose : IsArcPerm G s.closePerm :=
      Sys.closePerm_isArcPerm hS.oriented hs hw hhead
    have hdet0 : (s.detach j).cyc = s.closePerm := by
      change s.cyc * (s.path.drop j).formPerm =
        s.cyc * s.path.formPerm
      rw [hj0, List.drop_zero]
    rw [hdet0]
    exact hclose
  · have hj1 : 1 ≤ j := by omega
    exact (Sys.detach_valid hS.oriented hs hw hj1 hj hadj).arc

theorem support_exists_threshold (hS : Setting G d) :
    ∃ a F W, Threshold G d a F W := by
  classical
  let AtLeast : ℕ → Sys V → Prop := fun b s =>
    ∀ x, s.cyc x ≠ x → b ≤ #((s.cyc.cycleOf x).support)
  let Big : Sys V → Prop := fun s =>
    s.Valid G ∧ 2 * d < #s.supp
  let P : ℕ → Prop := fun b => ∃ s : Sys V, Big s ∧ AtLeast b s
  obtain ⟨sB, hsB, hbigB⟩ := support_exists_big_system hS
  have hP0 : P 0 := by
    refine ⟨sB, ⟨hsB, hbigB⟩, ?_⟩
    intro x hx
    exact Nat.zero_le _
  have hPbound {b : ℕ} (hP : P b) : b ≤ Fintype.card V := by
    change ∃ s : Sys V, (s.Valid G ∧ 2 * d < #s.supp) ∧ AtLeast b s at hP
    obtain ⟨s, ⟨hs, hbig⟩, hAt⟩ := hP
    obtain ⟨x, hx⟩ := big_cyc_support_nonempty hS hs hbig
    have hmove : s.cyc x ≠ x := Equiv.Perm.mem_support.mp hx
    exact (hAt x hmove).trans (cycle_card_le_univ (p := s.cyc) (x := x))
  let a := Nat.findGreatest P (Fintype.card V)
  have haP : P a := by
    exact Nat.findGreatest_spec (by omega) hP0
  have hP_le {b : ℕ} (hP : P b) : b ≤ a := by
    exact Nat.le_findGreatest (hPbound hP) hP
  change ∃ s : Sys V, (s.Valid G ∧ 2 * d < #s.supp) ∧ AtLeast a s at haP
  obtain ⟨sA0, ⟨hsA0, hbigA0⟩, hAtA0⟩ := haP
  let exactCount : Sys V → ℕ := fun s =>
    #(s.cyc.cycleFactorsFinset.filter (fun c => #c.support = a))
  let E : ℕ → Prop := fun n =>
    ∃ s : Sys V, Big s ∧ AtLeast a s ∧ exactCount s = n
  have hE0 : E (exactCount sA0) := by
    exact ⟨sA0, ⟨hsA0, hbigA0⟩, hAtA0, rfl⟩
  have hEexists : ∃ n, E n := ⟨exactCount sA0, hE0⟩
  let e := Nat.find hEexists
  have heE : E e := Nat.find_spec hEexists
  obtain ⟨sA, ⟨hsA, hbigA⟩, hAtA, hsAexact⟩ := heE
  have hminExact {s : Sys V} (hs : Big s) (hAt : AtLeast a s) :
      e ≤ exactCount s := by
    exact Nat.find_min' hEexists ⟨s, hs, hAt, rfl⟩
  have hnotA : ¬AtLeast (a + 1) sA := by
    intro h
    have hnext : P (a + 1) := ⟨sA, ⟨hsA, hbigA⟩, h⟩
    have hle := hP_le hnext
    omega
  have hexact : ∃ x, sA.cyc x ≠ x ∧
      #((sA.cyc.cycleOf x).support) = a := by
    change ¬ (∀ x, sA.cyc x ≠ x →
      a + 1 ≤ #((sA.cyc.cycleOf x).support)) at hnotA
    simp only [not_forall] at hnotA
    obtain ⟨x, hx, hlt⟩ := hnotA
    refine ⟨x, hx, ?_⟩
    have hge := hAtA x hx
    omega
  obtain ⟨xA, hxA, hcycleA⟩ := hexact
  have ha3 : 3 ≤ a := by
    have hthree := IsArcPerm.three_le hS.oriented hsA.arc hxA
    omega
  let C : Finset (Perm V) :=
    sA.cyc.cycleFactorsFinset.filter (fun c => #c.support = a)
  have hCsub : (C : Set (Perm V)) ⊆
      (sA.cyc.cycleFactorsFinset : Set (Perm V)) := by
    intro c hc
    exact (mem_filter.mp hc).1
  have hcA : sA.cyc.cycleOf xA ∈ C := by
    apply mem_filter.mpr
    refine ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr hxA), ?_⟩
    exact hcycleA
  have hCnonempty : C.Nonempty := ⟨sA.cyc.cycleOf xA, hcA⟩
  have hCcomm : (C : Set (Perm V)).Pairwise Commute := by
    intro c hc q hq hne
    exact (Equiv.Perm.cycleFactorsFinset_mem_commute sA.cyc)
      (hCsub hc) (hCsub hq) hne
  have hCdisj : (C : Set (Perm V)).Pairwise Equiv.Perm.Disjoint := by
    intro c hc q hq hne
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint sA.cyc)
      (hCsub hc) (hCsub hq) hne
  have hfactorArcAll {c : Perm V}
      (hc : c ∈ sA.cyc.cycleFactorsFinset) : IsArcPerm G c := by
    intro x hx
    have hc' := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
    have heq : c x = sA.cyc x := hc' x (Equiv.Perm.mem_support.mpr hx)
    rw [heq]
    exact hsA.arc x (by simpa [heq] using hx)
  let ρ : Perm V := C.noncommProd id hCcomm
  have hρsupport : ρ.support = C.biUnion (fun c => c.support) := by
    dsimp [ρ]
    exact Equiv.Perm.support_noncommProd (by simpa using hCdisj)
  have hfactorArc {c : Perm V} (hc : c ∈ C) : IsArcPerm G c := by
    intro x hx
    have hc' := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hCsub hc)).2
    have heq : c x = sA.cyc x := hc' x (Equiv.Perm.mem_support.mpr hx)
    rw [heq]
    exact hsA.arc x (by simpa [heq] using hx)
  have hρfactors : ρ.cycleFactorsFinset = C := by
    apply (Equiv.Perm.cycleFactorsFinset_eq_finset).2
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hCsub hc)).1
    · exact hCdisj
    · rfl
  have hρarc : IsArcPerm G ρ := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ :=
      Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
        (Equiv.Perm.mem_support.mpr hx)
    have hcC : c ∈ C := by
      rw [← hρfactors]
      exact hc
    have heq : c x = ρ x :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hxc
    rw [← heq]
    exact hfactorArc hcC x (by simpa [heq] using hx)
  let D : Finset (Perm V) := sA.cyc.cycleFactorsFinset \ C
  have hDsub : (D : Set (Perm V)) ⊆
      (sA.cyc.cycleFactorsFinset : Set (Perm V)) := by
    intro c hc
    exact (mem_sdiff.mp hc).1
  have hCD : C ∪ D = sA.cyc.cycleFactorsFinset := by
    ext c
    constructor
    · intro hc
      rcases mem_union.mp hc with hc | hc
      · exact hCsub hc
      · exact hDsub hc
    · intro hc
      by_cases hcC : c ∈ C
      · exact mem_union.mpr (Or.inl hcC)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hc, hcC⟩))
  have hDcomm : (D : Set (Perm V)).Pairwise Commute := by
    intro c hc q hq hne
    exact (Equiv.Perm.cycleFactorsFinset_mem_commute sA.cyc)
      (hDsub hc) (hDsub hq) hne
  have hDdisj : (D : Set (Perm V)).Pairwise Equiv.Perm.Disjoint := by
    intro c hc q hq hne
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint sA.cyc)
      (hDsub hc) (hDsub hq) hne
  let σ : Perm V := D.noncommProd id hDcomm
  have hσsupport : σ.support = D.biUnion (fun c => c.support) := by
    dsimp [σ]
    exact Equiv.Perm.support_noncommProd (by simpa using hDdisj)
  have hσfactors : σ.cycleFactorsFinset = D := by
    apply (Equiv.Perm.cycleFactorsFinset_eq_finset).2
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hDsub hc)).1
    · exact hDdisj
    · rfl
  have hσarc : IsArcPerm G σ := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ :=
      Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
        (Equiv.Perm.mem_support.mpr hx)
    have hcD : c ∈ D := by
      rw [← hσfactors]
      exact hc
    have heq : c x = σ x :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hxc
    rw [← heq]
    exact hfactorArcAll (hDsub hcD) x (by simpa [heq] using hx)
  have hσsupp_sub : σ.support ⊆ sA.cyc.support := by
    rw [hσsupport]
    intro x hx
    rcases mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    exact (Equiv.Perm.mem_cycleFactorsFinset_support_le (hDsub hc)) hxc
  have hσlong : LongCycles a σ := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ :=
      Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
        (Equiv.Perm.mem_support.mpr hx)
    have hcD : c ∈ D := by
      rw [← hσfactors]
      exact hc
    have hcOrig := hDsub hcD
    have hcycle : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcOrig).1
    obtain ⟨z, hzc⟩ := hcycle.nonempty_support
    have hzmove : c z ≠ z := Equiv.Perm.mem_support.mp hzc
    have heq : c z = sA.cyc z :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcOrig).2 z hzc
    have hzmove' : sA.cyc z ≠ z := by simpa [heq] using hzmove
    have hge := hAtA z hzmove'
    have hne : #c.support ≠ a := by
      intro heqcard
      exact (mem_sdiff.mp hcD).2
        (mem_filter.mpr ⟨hcOrig, heqcard⟩)
    have hcyc_eq_z : c = sA.cyc.cycleOf z :=
      Equiv.Perm.cycle_is_cycleOf hzc hcOrig
    have hge' : a ≤ #c.support := by
      simpa [hcyc_eq_z] using hge
    have hgt : a < #c.support := lt_of_le_of_ne hge' (Ne.symm hne)
    have hcyc_eq : c = σ.cycleOf x :=
      (Equiv.Perm.cycle_is_cycleOf hxc hc)
    rw [← hcyc_eq]
    exact hgt
  let F : Finset V := C.biUnion (fun c => c.support)
  let W₀ : Finset V := sA.path.toFinset ∪ σ.support
  have hFsupport : ρ.support = F := by
    simpa [F] using hρsupport
  have hFnonempty : F.Nonempty := by
    obtain ⟨c, hc⟩ := hCnonempty
    obtain ⟨z, hz⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp
      (hCsub hc)).1.nonempty_support
    exact ⟨z, mem_biUnion.mpr ⟨c, hc, hz⟩⟩
  have hpath_cyc_disj : Disjoint sA.path.toFinset sA.cyc.support := by
    rw [Finset.disjoint_left]
    intro x hxP hxC
    exact (Equiv.Perm.mem_support.mp hxC) (hsA.fix x (List.mem_toFinset.mp hxP))
  have hFsub : F ⊆ sA.cyc.support := by
    intro x hx
    rcases mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    exact (Equiv.Perm.mem_cycleFactorsFinset_support_le (hCsub hc)) hxc
  have hFσdisj : Disjoint F σ.support := by
    rw [show F = C.biUnion (fun c => c.support) from rfl, hσsupport,
      Finset.disjoint_left]
    intro x hxF hxσ
    rcases mem_biUnion.mp hxF with ⟨c, hc, hxc⟩
    rcases mem_biUnion.mp hxσ with ⟨q, hq, hxq⟩
    have hcd : c ≠ q := by
      intro heq
      subst q
      exact (mem_sdiff.mp hq).2 hc
    exact (Finset.disjoint_left.mp (Equiv.Perm.Disjoint.disjoint_support
      ((Equiv.Perm.cycleFactorsFinset_pairwise_disjoint sA.cyc)
        (hCsub hc) (hDsub hq) hcd)) hxc hxq)
  have hρσdisj : ρ.Disjoint σ := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support, hρsupport]
    exact hFσdisj
  have hρσfactors :
      (ρ * σ).cycleFactorsFinset = sA.cyc.cycleFactorsFinset := by
    calc
      (ρ * σ).cycleFactorsFinset =
          ρ.cycleFactorsFinset ∪ σ.cycleFactorsFinset :=
        hρσdisj.cycleFactorsFinset_mul_eq_union
      _ = C ∪ D := by rw [hρfactors, hσfactors]
      _ = sA.cyc.cycleFactorsFinset := hCD
  have hsAcyc : ρ * σ = sA.cyc :=
    Equiv.Perm.cycleFactorsFinset_injective hρσfactors
  have hsAcycSupport : sA.cyc.support = ρ.support ∪ σ.support := by
    rw [← hsAcyc, support_mul_of_disjoint_local hρσdisj]
  have hsAsupp : sA.supp = W₀ ∪ F := by
    change sA.path.toFinset ∪ sA.cyc.support = W₀ ∪ F
    rw [hsAcycSupport, hρsupport]
    simp [W₀, F, union_left_comm, union_comm]
  have hσsub_path_disj : Disjoint sA.path.toFinset σ.support :=
    hpath_cyc_disj.mono_right hσsupp_sub
  have hF_Wdisj : Disjoint W₀ F := by
    rw [Finset.disjoint_left]
    intro x hxW hxF
    rcases mem_union.mp hxW with hxP | hxσ
    · exact (Finset.disjoint_left.mp hpath_cyc_disj hxP) (hFsub hxF)
    · exact (Finset.disjoint_left.mp hFσdisj hxF hxσ)
  have hW₀valid : (⟨sA.path, σ⟩ : Sys V).Valid G := by
    refine ⟨hsA.isPath, hσarc, ?_⟩
    intro x hx
    by_contra hxσ
    exact (Finset.disjoint_left.mp hσsub_path_disj (List.mem_toFinset.mpr hx)
      (Equiv.Perm.mem_support.mpr hxσ))
  have hW₀long : LongCycles a σ := hσlong
  have hW₀supp : (⟨sA.path, σ⟩ : Sys V).supp = W₀ := rfl
  let PathP : ℕ → Prop := fun n =>
    ∃ s : Sys V, Big s ∧ AtLeast a s ∧ s.path.length = n
  have hPath0 : PathP sA.path.length := by
    exact ⟨sA, ⟨hsA, hbigA⟩, hAtA, rfl⟩
  have hPathbound {n : ℕ} (hP : PathP n) : n ≤ 2 * d := by
    obtain ⟨s, hs, hAt, rfl⟩ := hP
    exact hS.short s.path hs.1.isPath
  let nM := Nat.findGreatest PathP (2 * d)
  have hnM : PathP nM := Nat.findGreatest_spec
    (P := PathP) (m := sA.path.length) (n := 2 * d)
    (hS.short sA.path hsA.isPath) hPath0
  change ∃ s : Sys V, (s.Valid G ∧ 2 * d < #s.supp) ∧
      AtLeast a s ∧ s.path.length = nM at hnM
  obtain ⟨sM, ⟨hsM, hbigM⟩, hAtM, hsMlen⟩ := hnM
  have hpathmax (s : Sys V) (hs : Big s) (hAt : AtLeast a s) :
      s.path.length ≤ sM.path.length := by
    have hle := Nat.le_findGreatest (P := PathP) (m := s.path.length)
      (n := 2 * d) (hPathbound ⟨s, hs, hAt, rfl⟩)
      ⟨s, hs, hAt, rfl⟩
    simpa [hsMlen] using hle
  have hpM : sM.path ≠ [] := hsM.isPath.ne_nil
  have hwm : sM.path.getLast? = some (sM.path.getLast hpM) :=
    List.getLast?_eq_some_getLast hpM
  let wM : V := sM.path.getLast hpM
  have hwm' : sM.path.getLast? = some wM := hwm
  have hnoFresh : ∀ y, G.Adj wM y → y ∈ sM.supp := by
    intro y hwy
    by_contra hy
    have hext := Sys.extend_valid hsM hwm' hy hwy
    have hbigExt : Big (sM.extend y) := by
      refine ⟨hext, ?_⟩
      rw [Sys.extend_supp]
      have hcard : #(insert y sM.supp) = #sM.supp + 1 := by
        simp [card_insert_of_notMem hy]
      rw [hcard]
      omega
    have hAtExt : AtLeast a (sM.extend y) := by
      intro x hx
      exact hAtM x hx
    have hle := hpathmax (sM.extend y) hbigExt hAtExt
    have hlen : (sM.extend y).path.length = sM.path.length + 1 := by
      simp [Sys.extend]
    rw [hlen] at hle
    omega
  have hnoCycle : ∀ y, y ∈ sM.cyc.support → G.Adj wM y → False := by
    intro y hyC hwy
    have hyne : sM.cyc y ≠ y := Equiv.Perm.mem_support.mp hyC
    have happ := Sys.appendCycle_valid hsM hwm' hyne hwy
    have hAtApp : AtLeast a (sM.appendCycle y) := by
      intro x hx
      have hOrig : sM.cyc x ≠ x := by
        intro hfix
        have heq := Sys.appendCycle_cycleOf (s := sM) (y := y) hx
        have hone : sM.cyc.cycleOf x = 1 :=
          (Equiv.Perm.cycleOf_eq_one_iff sM.cyc).mpr hfix
        have happone : (sM.appendCycle y).cyc.cycleOf x = 1 :=
          heq.trans hone
        have happfix : (sM.appendCycle y).cyc x = x :=
          (Equiv.Perm.cycleOf_eq_one_iff (sM.appendCycle y).cyc).mp happone
        exact hx happfix
      have heq := Sys.appendCycle_cycleOf (s := sM) (y := y) hx
      rw [heq]
      exact hAtM x hOrig
    have hbigApp : Big (sM.appendCycle y) := by
      refine ⟨happ, ?_⟩
      rw [Sys.appendCycle_supp hsM hyne]
      exact hbigM
    have hle := hpathmax (sM.appendCycle y) hbigApp hAtApp
    have hcycpos : 0 < #((sM.cyc.cycleOf y).support) := by
      exact card_pos.mpr (by
        rw [Equiv.Perm.support_cycleOf_nonempty]
        exact hyne)
    rw [Sys.appendCycle_length] at hle
    omega
  have hhead_path : ∀ y, G.Adj wM y → y ∈ sM.path.toFinset := by
    intro y hwy
    have hySupp := hnoFresh y hwy
    rcases mem_union.mp hySupp with hyP | hyC
    · exact hyP
    · exact (hnoCycle y hyC hwy).elim
  have hdegM : d ≤ #(sM.path.toFinset.filter (G.Adj wM)) := by
    have hsub : univ.filter (G.Adj wM) ⊆
        sM.path.toFinset.filter (G.Adj wM) := by
      intro y hy
      have hyadj := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨hhead_path y hyadj, hyadj⟩
    exact (hS.deg wM).trans (card_le_card hsub)
  have hnodupM : sM.path.Nodup :=
    (Digraph.isDirectedPath_iff.mp hsM.isPath).2.1
  have hlastmemM : wM ∈ sM.path := List.getLast_mem hpM
  have hwPM : wM ∈ sM.path.toFinset := List.mem_toFinset.mpr hlastmemM
  have hwNoLoopM : ¬G.Adj wM wM := hS.oriented.isLoopless wM
  have hheads_subM : sM.path.toFinset.filter (G.Adj wM) ⊆
      (sM.path.toFinset).erase wM := by
    intro y hy
    have hyP := (mem_filter.mp hy).1
    have hyne : y ≠ wM := by
      intro hEq
      exact hwNoLoopM (hEq ▸ (mem_filter.mp hy).2)
    exact mem_erase.mpr ⟨hyne, hyP⟩
  have hcardpathM : #sM.path.toFinset = sM.path.length :=
    List.toFinset_card_of_nodup hnodupM
  have hcardheadsM := card_le_card hheads_subM
  rw [card_erase_of_mem hwPM, hcardpathM] at hcardheadsM
  have hlen2M : 2 ≤ sM.path.length := by
    have hpos : 1 ≤ #(sM.path.toFinset.filter (G.Adj wM)) := by
      exact hS.one_le.trans hdegM
    omega
  let vM : V := sM.path[sM.path.length - 2]
  have hvMmem : vM ∈ sM.path := by
    exact List.getElem_mem (by omega)
  have hvMlast : sM.path[sM.path.length - 1] = wM := by
    have hlast := List.getLast_eq_getElem (l := sM.path) hpM
    simpa [wM] using hlast.symm
  have hvMne : vM ≠ wM := by
    intro hEq
    have hEq' : sM.path[sM.path.length - 2] =
        sM.path[sM.path.length - 1] := by
      exact hEq.trans hvMlast.symm
    have hEq'' := hnodupM.getElem_inj_iff.mp hEq'
    omega
  have hvMArc : G.Adj vM wM := by
    have hchain := List.isChain_iff_getElem.mp
      (Digraph.isDirectedPath_iff.mp hsM.isPath).2.2
      (sM.path.length - 2) (by omega)
    have hchain' : G.Adj sM.path[sM.path.length - 2]
        sM.path[sM.path.length - 1] := by
      simpa only [show sM.path.length - 2 + 1 = sM.path.length - 1 by omega] using hchain
    simpa [vM, hvMlast] using hchain'
  have hvMNo : ¬G.Adj wM vM := hS.oriented hvMArc
  have hheads_subM' : sM.path.toFinset.filter (G.Adj wM) ⊆
      ((sM.path.toFinset).erase wM).erase vM := by
    intro y hy
    have hyP := (mem_filter.mp hy).1
    have hyne1 : y ≠ wM := by
      intro hEq
      exact hwNoLoopM (hEq ▸ (mem_filter.mp hy).2)
    have hyne2 : y ≠ vM := by
      intro hEq
      exact hvMNo (hEq ▸ (mem_filter.mp hy).2)
    exact mem_erase.mpr ⟨hyne2, mem_erase.mpr ⟨hyne1, hyP⟩⟩
  have hvEraseM : vM ∈ (sM.path.toFinset).erase wM := by
    exact mem_erase.mpr ⟨hvMne, List.mem_toFinset.mpr hvMmem⟩
  have herase2M : #(((sM.path.toFinset).erase wM).erase vM) =
      sM.path.length - 2 := by
    rw [card_erase_of_mem hvEraseM, card_erase_of_mem hwPM, hcardpathM]
    omega
  have hcardheadsM' := card_le_card hheads_subM'
  rw [herase2M] at hcardheadsM'
  have hlenM : sM.path.length ≥ d + 2 := by
    omega
  let H : Finset V := sM.path.toFinset.filter (G.Adj wM)
  have hHcard : d ≤ #H := hdegM
  have hHne : H.Nonempty := by
    by_contra hne
    have hzero : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hd0 : d ≤ 0 := by simpa [hzero] using hHcard
    have hdpos : 1 ≤ d := hS.one_le
    omega
  let I : Finset ℕ := H.image sM.path.idxOf
  have hIcard : #I = #H := by
    rw [Finset.card_image_iff]
    intro y hy z hz heq
    have hyP : y ∈ sM.path := List.mem_toFinset.mp (mem_filter.mp hy).1
    have hzP : z ∈ sM.path := List.mem_toFinset.mp (mem_filter.mp hz).1
    have hyidx : sM.path.idxOf y < sM.path.length :=
      List.idxOf_lt_length_of_mem hyP
    have hzidx : sM.path.idxOf z < sM.path.length :=
      List.idxOf_lt_length_of_mem hzP
    have hyval := List.getElem_idxOf hyidx
    have hzval := List.getElem_idxOf hzidx
    have hvaleq : sM.path[sM.path.idxOf y] =
        sM.path[sM.path.idxOf z] := by
      simp [heq]
    exact hyval.symm.trans (hvaleq.trans hzval)
  have hIne : I.Nonempty := by
    have hcardIpos : 0 < #I := by
      rw [hIcard]
      exact Finset.card_pos.mpr hHne
    exact Finset.card_pos.mp hcardIpos
  let j : ℕ := I.min' hIne
  have hjI : j ∈ I := Finset.min'_mem I hIne
  obtain ⟨yJ, hyJH, hyJidx⟩ := Finset.mem_image.mp hjI
  have hjlt : j < sM.path.length := by
    rw [← hyJidx]
    exact List.idxOf_lt_length_of_mem
      (List.mem_toFinset.mp (mem_filter.mp hyJH).1)
  have hJadj : G.Adj wM sM.path[j] := by
    have hyJadj := (mem_filter.mp hyJH).2
    have hyJval := List.getElem_idxOf
      (List.idxOf_lt_length_of_mem
        (List.mem_toFinset.mp (mem_filter.mp hyJH).1))
    have hjval : sM.path[j] = yJ := by
      simpa [hyJidx] using hyJval
    rw [hjval]
    exact hyJadj
  have hJlen : d + 2 ≤ sM.path.length - j := by
    have hupper : ∀ i ∈ I, i + 2 < sM.path.length := by
      intro i hi
      obtain ⟨y, hyH, hyidx⟩ := Finset.mem_image.mp hi
      have hyP := List.mem_toFinset.mp (mem_filter.mp hyH).1
      have hylt := List.idxOf_lt_length_of_mem hyP
      have hyval := List.getElem_idxOf hylt
      have hyneW : y ≠ wM := by
        intro heq
        exact hwNoLoopM (heq ▸ (mem_filter.mp hyH).2)
      have hyneV : y ≠ vM := by
        intro heq
        exact hvMNo (heq ▸ (mem_filter.mp hyH).2)
      have hyval' : sM.path[i] = y := by
        simpa [hyidx] using hyval
      by_contra hnot
      have hiEq : i = sM.path.length - 2 ∨ i = sM.path.length - 1 := by omega
      rcases hiEq with hiEq | hiEq
      · have hidxval : sM.path[i] = sM.path[sM.path.length - 2] := by
          simp [hiEq]
        exact hyneV (by
          calc
            y = sM.path[i] := hyval'.symm
            _ = sM.path[sM.path.length - 2] := hidxval
            _ = vM := rfl)
      · have hidxval : sM.path[i] = sM.path[sM.path.length - 1] := by
          simp [hiEq]
        exact hyneW (by
          calc
            y = sM.path[i] := hyval'.symm
            _ = sM.path[sM.path.length - 1] := hidxval
            _ = wM := hvMlast)
    have hmin := hupper j hjI
    have hIbound : #I ≤ sM.path.length - j - 2 := by
      let R : Finset ℕ := Finset.Icc j (sM.path.length - 3)
      have hsub : I ⊆ R := by
        intro i hi
        have hle := Finset.min'_le I i hi
        have hlt := hupper i hi
        exact Finset.mem_Icc.mpr (by omega)
      have hcardR : #R = sM.path.length - j - 2 := by
        simp [R]
        omega
      rw [← hcardR]
      exact card_le_card hsub
    rw [hIcard] at hIbound
    omega
  have hJmem : sM.path[j] ∈ sM.path.drop j := by
    have hdrop : sM.path.drop j =
        sM.path[j] :: sM.path.drop (j + 1) :=
      List.drop_eq_getElem_cons hjlt
    exact hdrop ▸ List.mem_cons_self
  have hJdropLen : d + 2 ≤ (sM.path.drop j).length := by
    rw [List.length_drop]
    omega
  have hExactM : ∃ x, sM.cyc x ≠ x ∧
      #((sM.cyc.cycleOf x).support) = a := by
    by_contra h
    have hnot : ∀ x, sM.cyc x ≠ x →
        #((sM.cyc.cycleOf x).support) ≠ a := by
      intro x hx hxe
      exact h ⟨x, hx, hxe⟩
    have hnext : P (a + 1) := by
      refine ⟨sM, ⟨hsM, hbigM⟩, ?_⟩
      intro x hx
      have hge := hAtM x hx
      have hne : #((sM.cyc.cycleOf x).support) ≠ a := hnot x hx
      omega
    have hle := hP_le hnext
    omega
  obtain ⟨xE, hxE, hcycleE⟩ := hExactM
  have hτJarc : IsArcPerm G (sM.detach j).cyc := by
    exact detach_arc_of_endpoint hS hsM hwm' hjlt hJadj
  have hdropnodup : (sM.path.drop j).Nodup :=
    hnodupM.sublist (List.drop_sublist j sM.path)
  have hdropne2 : 2 ≤ (sM.path.drop j).length := by
    exact hJdropLen.trans' (by omega)
  have hdropnotSingleton : ∀ z : V, sM.path.drop j ≠ [z] := by
    intro z hz
    rw [hz] at hJdropLen
    simp at hJdropLen
  have hdropSupport :
      (sM.path.drop j).formPerm.support = (sM.path.drop j).toFinset :=
    List.support_formPerm_of_nodup _ hdropnodup hdropnotSingleton
  have hdropDisj :
      sM.cyc.Disjoint (sM.path.drop j).formPerm :=
    by
      intro x
      by_cases hx : x ∈ sM.path.drop j
      · exact Or.inl (hsM.fix x (List.mem_of_mem_drop hx))
      · exact Or.inr (List.formPerm_apply_of_notMem hx)
  have hdropFix : sM.cyc (sM.path[j]) = sM.path[j] := by
    exact hsM.fix _ (List.mem_of_mem_drop hJmem)
  have hdropMove : (sM.path.drop j).formPerm sM.path[j] ≠ sM.path[j] := by
    intro hfix
    have hle := (List.formPerm_apply_mem_eq_self_iff _ hdropnodup
      sM.path[j] hJmem).mp hfix
    omega
  have hJcycle :
      (sM.detach j).cyc.cycleOf sM.path[j] =
        (sM.path.drop j).formPerm := by
    change (sM.cyc * (sM.path.drop j).formPerm).cycleOf sM.path[j] =
      (sM.path.drop j).formPerm
    rw [hdropDisj.cycleOf_mul_distrib]
    rw [(Equiv.Perm.cycleOf_eq_one_iff sM.cyc).mpr hdropFix,
      one_mul, (List.isCycle_formPerm hdropnodup hdropne2).cycleOf_eq hdropMove]
  let cJ : Perm V := (sM.detach j).cyc.cycleOf sM.path[j]
  have hcJmove : (sM.detach j).cyc sM.path[j] ≠ sM.path[j] := by
    intro hfix
    have hone : cJ = 1 :=
      (Equiv.Perm.cycleOf_eq_one_iff (sM.detach j).cyc).mpr hfix
    have hcard := Sys.detach_cycleOf_of_mem hS.oriented hsM hwm' hjlt hJadj hJmem
    have hone' : (sM.detach j).cyc.cycleOf sM.path[j] = 1 := by
      simpa [cJ] using hone
    rw [hone'] at hcard
    have hpos : 0 < sM.path.length - j := by omega
    simp at hcard
    omega
  have hcJ : cJ.IsCycle :=
    Equiv.Perm.isCycle_cycleOf _ hcJmove
  have hcJcard : #cJ.support = sM.path.length - j := by
    simpa [cJ] using
      (Sys.detach_cycleOf_of_mem hS.oriented hsM hwm' hjlt hJadj hJmem)
  have hcJarc : IsArcPerm G cJ := by
    intro x hx
    have hxcJ : x ∈ cJ.support := Equiv.Perm.mem_support.mpr hx
    have hsame :
        (sM.detach j).cyc.SameCycle sM.path[j] x :=
      (Equiv.Perm.mem_support_cycleOf_iff' hcJmove).mp hxcJ
    have heq : cJ x = (sM.detach j).cyc x := by
      exact hsame.cycleOf_apply
    rw [heq]
    apply hτJarc x
    exact Equiv.Perm.mem_support.mp
      (Equiv.Perm.support_cycleOf_le (sM.detach j).cyc sM.path[j] hxcJ)
  have hS1sub : cJ.support ⊆ (sM.path.drop j).toFinset := by
    rw [show cJ = (sM.detach j).cyc.cycleOf sM.path[j] from rfl,
      hJcycle, hdropSupport]
  let cE : Perm V := sM.cyc.cycleOf xE
  have hcEmove : sM.cyc xE ≠ xE := hxE
  have hcE : cE.IsCycle := Equiv.Perm.isCycle_cycleOf _ hcEmove
  have hcEarc : IsArcPerm G cE := by
    intro x hx
    have hxcE : x ∈ cE.support := Equiv.Perm.mem_support.mpr hx
    have hsame : sM.cyc.SameCycle xE x :=
      (Equiv.Perm.mem_support_cycleOf_iff' hcEmove).mp hxcE
    have heq : cE x = sM.cyc x := by
      exact hsame.cycleOf_apply
    rw [heq]
    apply hsM.arc x
    exact Equiv.Perm.mem_support.mp
      (Equiv.Perm.support_cycleOf_le sM.cyc xE hxcE)
  have hS2sub : cE.support ⊆ sM.cyc.support := by
    exact Equiv.Perm.support_cycleOf_le sM.cyc xE
  have hpathM_cyc_disj : Disjoint sM.path.toFinset sM.cyc.support := by
    rw [Finset.disjoint_left]
    intro x hxP hxC
    exact (Equiv.Perm.mem_support.mp hxC) (hsM.fix x (List.mem_toFinset.mp hxP))
  have hSdisj : Disjoint cJ.support cE.support := by
    rw [Finset.disjoint_left]
    intro x hxJ hxE'
    apply Finset.disjoint_left.mp hpathM_cyc_disj
    · exact List.mem_toFinset.mpr
        (List.mem_of_mem_drop (List.mem_toFinset.mp (hS1sub hxJ)))
    · exact hS2sub hxE'
  have hconn : Relation.ReflTransGen
      (fun u v => G.Adj u v ∧ v ∈ (Finset.univ : Finset V))
      sM.path[j] xE := by
    exact reflTransGen_mono_local
      (fun u v huv => ⟨huv, Finset.mem_univ _⟩)
      (hS.conn _ _)
  obtain ⟨P₁, M, P₂, hjoined, hP₁S, hMS, hP₂S, hP₁len, hP₂len⟩ :=
    exists_connector (G := G) (Z := (Finset.univ : Finset V))
      (S₁ := cJ.support) (S₂ := cE.support)
      (by simp) (by simp) hSdisj
      (fun x hx => cycle_end_path hcJ hcJarc hx)
      (fun x hx => cycle_start_path hcE hcEarc hx)
      (by
        have hmemJ : sM.path[j] ∈ cJ.support := by
          rw [show cJ = (sM.detach j).cyc.cycleOf sM.path[j] from rfl]
          exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨
            Equiv.Perm.SameCycle.rfl, Equiv.Perm.mem_support.mpr hcJmove⟩
        exact hmemJ)
      (by
        exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨
          Equiv.Perm.SameCycle.rfl, Equiv.Perm.mem_support.mpr hxE⟩)
      hconn
  have hshort := hS.short (P₁ ++ M ++ P₂) hjoined
  have hP₁lower : d + 2 ≤ P₁.length := by
    have hJlower : d + 2 ≤ #cJ.support := by
      rw [hcJcard]
      simpa [List.length_drop] using hJdropLen
    exact hJlower.trans hP₁len
  have hP₂lower : a ≤ P₂.length := by
    have hEcard : #cE.support = a := by
      simpa [cE] using hcycleE
    rw [← hEcard]
    exact hP₂len
  simp only [List.length_append] at hshort
  have haadd : a + 2 ≤ d := by omega
  have hCcard : #C = e := by
    simpa [C, exactCount] using hsAexact
  let LegalF : Sys V → Prop := fun s =>
    s.Valid G ∧ LongCycles a s.cyc ∧ Disjoint s.supp F
  let R : ℕ → Prop := fun n =>
    ∃ s : Sys V, LegalF s ∧ #s.supp = n
  have hR0 : R #W₀ := by
    refine ⟨(⟨sA.path, σ⟩ : Sys V), ?_, ?_⟩
    · refine ⟨hW₀valid, hW₀long, ?_⟩
      simpa [hW₀supp] using hF_Wdisj
    · rfl
  have hRbound {n : ℕ} (hR : R n) : n ≤ Fintype.card V := by
    obtain ⟨s, hs, rfl⟩ := hR
    exact (card_le_card (Finset.subset_univ s.supp))
  let m := Nat.findGreatest R (Fintype.card V)
  have hmR : R m := Nat.findGreatest_spec
    (P := R) (m := #W₀) (n := Fintype.card V)
    (hRbound hR0) hR0
  change ∃ s : Sys V, LegalF s ∧ #s.supp = m at hmR
  obtain ⟨sW, hsW, hsWcard⟩ := hmR
  have hWmax (s : Sys V) (hs : LegalF s) :
      #s.supp ≤ #sW.supp := by
    have hle := Nat.le_findGreatest (P := R) (m := #s.supp)
      (n := Fintype.card V) (hRbound ⟨s, hs, rfl⟩) ⟨s, hs, rfl⟩
    simpa [hsWcard] using hle
  have hW0le : #W₀ ≤ #sW.supp := by
    have hle := hWmax (⟨sA.path, σ⟩ : Sys V) (by
      refine ⟨hW₀valid, hW₀long, ?_⟩
      simpa [hW₀supp] using hF_Wdisj)
    simpa [hW₀supp] using hle
  have hAsuppcard : #sA.supp = #W₀ + #F := by
    rw [hsAsupp, Finset.card_union_of_disjoint hF_Wdisj]
  have hWbigF : 2 * d < #sW.supp + #F := by
    have hbigF : 2 * d < #W₀ + #F := by
      rw [← hAsuppcard]
      exact hbigA
    omega
  let W : Finset V := sW.supp
  have hWdisj : Disjoint W F := by
    simpa [W] using hsW.2.2
  have hWlegal : sW.Valid G ∧ LongCycles a sW.cyc :=
    ⟨hsW.1, hsW.2.1⟩
  have hlegal (s : Sys V) (hs : s.Valid G) (hlong : LongCycles a s.cyc) :
      #s.supp ≤ 2 * d := by
    by_contra hgt
    have hgt' : 2 * d < #s.supp := by omega
    have hAt : AtLeast (a + 1) s := by
      intro x hx
      have h := hlong x hx
      omega
    have hnext : P (a + 1) := ⟨s, ⟨hs, hgt'⟩, hAt⟩
    have hle := hP_le hnext
    omega
  have hcycF :
      ∃ τ : Perm V, IsArcPerm G τ ∧ τ.support = F ∧
        ∀ x ∈ F, #(τ.cycleOf x).support = a := by
    refine ⟨ρ, hρarc, hFsupport, ?_⟩
    intro x hx
    have hxρ : x ∈ ρ.support := by
      rw [hFsupport]
      exact hx
    obtain ⟨c, hc, hxc⟩ :=
      Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
        hxρ
    have hcC : c ∈ C := by
      rw [← hρfactors]
      exact hc
    have hcyc : ρ.cycleOf x = c :=
      (Equiv.Perm.cycle_is_cycleOf hxc hc).symm
    rw [hcyc]
    exact (mem_filter.mp hcC).2
  have hopen_append :
      ∀ (s : Sys V), s.Valid G → LongCycles a s.cyc → s.supp = W →
        ∀ w, s.path.getLast? = some w → ∀ y, y ∈ F → G.Adj w y →
        ∃ t : Sys V, t.Valid G ∧ AtLeast a t ∧
          2 * d < #t.supp ∧ exactCount t < e := by
    intro s hs hlong hssupp w hw y hyF hwy
    have hsF : Disjoint s.supp F := by
      simpa [hssupp] using hWdisj
    have hcycsub : s.cyc.support ⊆ s.supp := by
      intro x hx
      exact mem_union.mpr (Or.inr hx)
    have hcycρ : s.cyc.Disjoint ρ := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, hFsupport]
      exact hsF.mono_left hcycsub
    let q : Perm V := s.cyc * ρ
    have hqarc : IsArcPerm G q :=
      IsArcPerm.mul hcycρ hs.arc hρarc
    have hqsupport : q.support = s.cyc.support ∪ F := by
      dsimp [q]
      rw [support_mul_of_disjoint_local hcycρ, hFsupport]
    have hqvalid : (⟨s.path, q⟩ : Sys V).Valid G := by
      refine ⟨hs.isPath, hqarc, ?_⟩
      intro x hx
      have hxs : s.cyc x = x := hs.fix x hx
      have hxS : x ∈ s.supp :=
        mem_union_left _ (List.mem_toFinset.mpr hx)
      have hxF : x ∉ F := by
        intro hxF
        exact (Finset.disjoint_left.mp hsF hxS) hxF
      have hxρ : ρ x = x := by
        by_contra hne
        apply hxF
        rw [← hFsupport]
        exact Equiv.Perm.mem_support.mpr hne
      simp [q, Equiv.Perm.mul_apply, hxs, hxρ]
    have hyq : q y ≠ y := by
      apply Equiv.Perm.mem_support.mp
      rw [hqsupport]
      exact mem_union.mpr (Or.inr (by simpa [hFsupport] using hyF))
    have hrvalid : (⟨s.path, q⟩ : Sys V).Valid G := hqvalid
    have hrlast : (⟨s.path, q⟩ : Sys V).path.getLast? = some w := by
      simpa using hw
    let t : Sys V := (⟨s.path, q⟩ : Sys V).appendCycle y
    have htvalid : t.Valid G := by
      simpa [t] using Sys.appendCycle_valid hrvalid hrlast hyq hwy
    have htSupp : t.supp = s.supp ∪ F := by
      calc
        t.supp = (⟨s.path, q⟩ : Sys V).supp :=
          Sys.appendCycle_supp hrvalid hyq
        _ = s.path.toFinset ∪ q.support := rfl
        _ = (s.path.toFinset ∪ s.cyc.support) ∪ F := by
          rw [hqsupport]
          ac_rfl
        _ = s.supp ∪ F := by rfl
    have htbig : 2 * d < #t.supp := by
      rw [htSupp, card_union_of_disjoint hsF]
      simpa [hssupp, W] using hWbigF
    have hqfactors :
        q.cycleFactorsFinset = s.cyc.cycleFactorsFinset ∪ C := by
      dsimp [q]
      rw [hcycρ.cycleFactorsFinset_mul_eq_union, hρfactors]
    let cY : Perm V := q.cycleOf y
    have hcYq : cY ∈ q.cycleFactorsFinset := by
      dsimp [cY]
      exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Equiv.Perm.mem_support.mpr hyq)
    have hsy : s.cyc y = y := by
      by_contra hne
      have hyS : y ∈ s.cyc.support := Equiv.Perm.mem_support.mpr hne
      exact (Finset.disjoint_left.mp hsF (hcycsub hyS)) hyF
    have hqcycleρ : q.cycleOf y = ρ.cycleOf y := by
      change (s.cyc * ρ).cycleOf y = ρ.cycleOf y
      rw [hcycρ.commute.eq]
      exact Equiv.Perm.cycleOf_mul_of_apply_right_eq_self
        hcycρ.commute.symm y hsy
    have hcYC : cY ∈ C := by
      rw [show cY = ρ.cycleOf y from hqcycleρ]
      rw [← hρfactors]
      have hyρ : y ∈ ρ.support := by
        rw [hFsupport]
        exact hyF
      exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        hyρ
    have htfactors :
        t.cyc.cycleFactorsFinset = q.cycleFactorsFinset \ {cY} := by
      change (q * (q.cycleOf y)⁻¹).cycleFactorsFinset =
        q.cycleFactorsFinset \ {cY}
      simpa [cY] using
        Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hcYq
    have hsExact :
        s.cyc.cycleFactorsFinset.filter (fun c => #c.support = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c hc hcard
      obtain ⟨hcycle, heq⟩ :=
        Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
      obtain ⟨z, hz⟩ := hcycle.nonempty_support
      have hzmove : s.cyc z ≠ z := by
        have heqz := heq z hz
        exact by simpa [heqz] using Equiv.Perm.mem_support.mp hz
      have hlongz := hlong z hzmove
      have hcyc : c = s.cyc.cycleOf z :=
        Equiv.Perm.cycle_is_cycleOf hz hc
      have hlongz' : a < #c.support := by
        rw [hcyc]
        exact hlongz
      omega
    have hCfilter :
        C.filter (fun c => #c.support = a) = C := by
      exact Finset.filter_eq_self.mpr (fun c hc => (mem_filter.mp hc).2)
    have hfactorDisj :
        Disjoint s.cyc.cycleFactorsFinset C := by
      rw [← hρfactors]
      exact hcycρ.disjoint_cycleFactorsFinset
    have hTfilter :
        (q.cycleFactorsFinset \ {cY}).filter
            (fun c => #c.support = a) = C.erase cY := by
      rw [hqfactors]
      ext c
      by_cases hcS : c ∈ s.cyc.cycleFactorsFinset
      · have hcC : c ∉ C :=
          (Finset.disjoint_left.mp hfactorDisj) hcS
        have hcN : #c.support ≠ a := by
          intro hca
          have : c ∈ s.cyc.cycleFactorsFinset.filter
              (fun z => #z.support = a) := mem_filter.mpr ⟨hcS, hca⟩
          rw [hsExact] at this
          simp at this
        simp [hcS, hcC, hcN]
      · have hcS' : c ∉ s.cyc.cycleFactorsFinset := hcS
        simp only [mem_filter, mem_sdiff, mem_union, mem_singleton, mem_erase]
        constructor
        · rintro ⟨⟨hcA | hcC, hcn⟩, hca⟩
          · exact (hcS hcA).elim
          · exact ⟨hcn, hcC⟩
        · rintro ⟨hcn, hcC⟩
          have hca : #c.support = a := (mem_filter.mp hcC).2
          exact ⟨⟨Or.inr hcC, hcn⟩, hca⟩
    have htecount : exactCount t = e - 1 := by
      change #(t.cyc.cycleFactorsFinset.filter
        (fun c => #c.support = a)) = e - 1
      rw [htfactors, hTfilter, card_erase_of_mem hcYC, hCcard]
    have hAtT : AtLeast a t := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
          (Equiv.Perm.mem_support.mpr hx)
      have hct : c = t.cyc.cycleOf x :=
        Equiv.Perm.cycle_is_cycleOf hxc hc
      have hcQ : c ∈ q.cycleFactorsFinset := by
        rw [htfactors] at hc
        exact (mem_sdiff.mp hc).1
      rw [hqfactors] at hcQ
      rcases mem_union.mp hcQ with hcS | hcC
      · obtain ⟨hcycle, heq⟩ :=
          Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcS
        obtain ⟨z, hz⟩ := hcycle.nonempty_support
        have hzmove : s.cyc z ≠ z := by
          have heqz := heq z hz
          exact by simpa [heqz] using Equiv.Perm.mem_support.mp hz
        have hlongz := hlong z hzmove
        have hcyc : c = s.cyc.cycleOf z :=
          Equiv.Perm.cycle_is_cycleOf hz hcS
        have hlongz' : a < #c.support := by
          rw [hcyc]
          exact hlongz
        exact hct ▸ hlongz'.le
      · exact hct ▸ (mem_filter.mp hcC).2.symm.le
    refine ⟨t, htvalid, hAtT, htbig, ?_⟩
    rw [htecount]
    have hepos : 0 < e := by
      rw [← hCcard]
      exact Finset.card_pos.mpr hCnonempty
    omega
  have hheads :
      ∀ s : Sys V, s.Valid G → LongCycles a s.cyc → s.supp = W →
        ∀ w, s.path.getLast? = some w → ∀ y, G.Adj w y → y ∈ W := by
    intro s hs hlong hssupp w hw y hwy
    by_contra hyW
    have hsF : Disjoint s.supp F := by
      simpa [hssupp] using hWdisj
    by_cases hyF : y ∈ F
    · obtain ⟨t, htvalid, htAt, htbig, hte⟩ :=
        hopen_append s hs hlong hssupp w hw y hyF hwy
      have hmin := hminExact ⟨htvalid, htbig⟩ htAt
      omega
    · have hySupp : y ∉ s.supp := by
        intro hyS
        apply hyW
        simpa [hssupp] using hyS
      have hext := Sys.extend_valid hs hw hySupp hwy
      have hExtDisj : Disjoint (s.extend y).supp F := by
        rw [Sys.extend_supp, Finset.disjoint_left]
        intro z hzS hzF
        rcases mem_insert.mp hzS with rfl | hzS
        · exact hyF hzF
        · exact (Finset.disjoint_left.mp hsF hzS) hzF
      have hExtLegal :
          (s.extend y).Valid G ∧ LongCycles a (s.extend y).cyc ∧
            Disjoint (s.extend y).supp F := by
        exact ⟨hext, hlong, hExtDisj⟩
      have hmax := hWmax (s.extend y) hExtLegal
      rw [Sys.extend_supp, card_insert_of_notMem hySupp] at hmax
      have hcard : #s.supp = #sW.supp := by
        simp [hssupp, W]
      omega
  have hopen_cycle :
      ∀ (τ : Perm V), IsArcPerm G τ → LongCycles a τ → τ.support = W →
        ∀ y, y ∈ F → ∃ t : Sys V, t.Valid G ∧ AtLeast a t ∧
          2 * d < #t.supp ∧ exactCount t < e := by
    intro τ hτarc hτlong hτW y hyF
    have hτF : Disjoint τ.support F := by
      simpa [hτW] using hWdisj
    let q : Perm V := τ * ρ
    have hτρdisj : τ.Disjoint ρ := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, hFsupport]
      exact hτF
    have hqarc : IsArcPerm G q :=
      IsArcPerm.mul hτρdisj hτarc hρarc
    have hqsupport : q.support = τ.support ∪ F := by
      dsimp [q]
      rw [support_mul_of_disjoint_local hτρdisj, hFsupport]
    have hyq : q y ≠ y := by
      apply Equiv.Perm.mem_support.mp
      rw [hqsupport]
      exact mem_union.mpr (Or.inr (by simpa [hFsupport] using hyF))
    let t : Sys V := Sys.ofCycle q y
    have htvalid : t.Valid G := by
      simpa [t] using Sys.ofCycle_valid hqarc hyq
    have htSupp : t.supp = τ.support ∪ F := by
      calc
        t.supp = q.support := by
          simpa [t] using Sys.ofCycle_supp hyq
        _ = τ.support ∪ F := hqsupport
    have htbig : 2 * d < #t.supp := by
      rw [htSupp, card_union_of_disjoint hτF]
      simpa [hτW, W] using hWbigF
    have hqfactors :
        q.cycleFactorsFinset = τ.cycleFactorsFinset ∪ C := by
      dsimp [q]
      rw [hτρdisj.cycleFactorsFinset_mul_eq_union, hρfactors]
    let cY : Perm V := q.cycleOf y
    have hcYq : cY ∈ q.cycleFactorsFinset := by
      dsimp [cY]
      exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Equiv.Perm.mem_support.mpr hyq)
    have hτy : τ y = y := by
      by_contra hne
      have hyτ : y ∈ τ.support := Equiv.Perm.mem_support.mpr hne
      exact (Finset.disjoint_left.mp hτF hyτ) hyF
    have hqcycleρ : q.cycleOf y = ρ.cycleOf y := by
      change (τ * ρ).cycleOf y = ρ.cycleOf y
      rw [hτρdisj.commute.eq]
      exact Equiv.Perm.cycleOf_mul_of_apply_right_eq_self
        hτρdisj.commute.symm y hτy
    have hcYC : cY ∈ C := by
      rw [show cY = ρ.cycleOf y from hqcycleρ]
      rw [← hρfactors]
      have hyρ : y ∈ ρ.support := by
        rw [hFsupport]
        exact hyF
      exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hyρ
    have htfactors :
        t.cyc.cycleFactorsFinset = q.cycleFactorsFinset \ {cY} := by
      change (q * (q.cycleOf y)⁻¹).cycleFactorsFinset =
        q.cycleFactorsFinset \ {cY}
      simpa [cY] using
        Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hcYq
    have hτExact :
        τ.cycleFactorsFinset.filter (fun c => #c.support = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c hc hcard
      obtain ⟨hcycle, heq⟩ :=
        Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
      obtain ⟨z, hz⟩ := hcycle.nonempty_support
      have hzmove : τ z ≠ z := by
        have heqz := heq z hz
        exact by simpa [heqz] using Equiv.Perm.mem_support.mp hz
      have hlongz := hτlong z hzmove
      have hcyc : c = τ.cycleOf z :=
        Equiv.Perm.cycle_is_cycleOf hz hc
      have hlongz' : a < #c.support := by
        rw [hcyc]
        exact hlongz
      omega
    have hfactorDisj :
        Disjoint τ.cycleFactorsFinset C := by
      rw [← hρfactors]
      exact hτρdisj.disjoint_cycleFactorsFinset
    have hTfilter :
        (q.cycleFactorsFinset \ {cY}).filter
            (fun c => #c.support = a) = C.erase cY := by
      rw [hqfactors]
      ext c
      by_cases hcτ : c ∈ τ.cycleFactorsFinset
      · have hcC : c ∉ C :=
          (Finset.disjoint_left.mp hfactorDisj) hcτ
        have hcN : #c.support ≠ a := by
          intro hca
          have : c ∈ τ.cycleFactorsFinset.filter
              (fun z => #z.support = a) := mem_filter.mpr ⟨hcτ, hca⟩
          rw [hτExact] at this
          simp at this
        simp [hcτ, hcC, hcN]
      · simp only [mem_filter, mem_sdiff, mem_union, mem_singleton, mem_erase]
        constructor
        · rintro ⟨⟨hcA | hcC, hcn⟩, hca⟩
          · exact (hcτ hcA).elim
          · exact ⟨hcn, hcC⟩
        · rintro ⟨hcn, hcC⟩
          have hca : #c.support = a := (mem_filter.mp hcC).2
          exact ⟨⟨Or.inr hcC, hcn⟩, hca⟩
    have htecount : exactCount t = e - 1 := by
      change #(t.cyc.cycleFactorsFinset.filter
        (fun c => #c.support = a)) = e - 1
      rw [htfactors, hTfilter, card_erase_of_mem hcYC, hCcard]
    have hAtT : AtLeast a t := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
          (Equiv.Perm.mem_support.mpr hx)
      have hct : c = t.cyc.cycleOf x :=
        Equiv.Perm.cycle_is_cycleOf hxc hc
      have hcQ : c ∈ q.cycleFactorsFinset := by
        rw [htfactors] at hc
        exact (mem_sdiff.mp hc).1
      rw [hqfactors] at hcQ
      rcases mem_union.mp hcQ with hcτ | hcC
      · obtain ⟨hcycle, heq⟩ :=
          Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcτ
        obtain ⟨z, hz⟩ := hcycle.nonempty_support
        have hzmove : τ z ≠ z := by
          have heqz := heq z hz
          exact by simpa [heqz] using Equiv.Perm.mem_support.mp hz
        have hlongz := hτlong z hzmove
        have hcyc : c = τ.cycleOf z :=
          Equiv.Perm.cycle_is_cycleOf hz hcτ
        have hlongz' : a < #c.support := by
          rw [hcyc]
          exact hlongz
        exact hct ▸ hlongz'.le
      · exact hct ▸ (mem_filter.mp hcC).2.symm.le
    refine ⟨t, htvalid, hAtT, htbig, ?_⟩
    rw [htecount]
    have hepos : 0 < e := by
      rw [← hCcard]
      exact Finset.card_pos.mpr hCnonempty
    omega
  have hnoCover :
      ∀ τ : Perm V, IsArcPerm G τ → LongCycles a τ → τ.support ≠ W := by
    intro τ hτarc hτlong hτW
    obtain ⟨y, hyF⟩ := hFnonempty
    obtain ⟨t, htvalid, htAt, htbig, hte⟩ :=
      hopen_cycle τ hτarc hτlong hτW y hyF
    have hmin := hminExact ⟨htvalid, htbig⟩ htAt
    omega
  refine ⟨a, F, W, ?_⟩
  refine ⟨ha3, haadd, hlegal, hcycF, hFnonempty, hWdisj, ?_, hheads, hnoCover⟩
  exact ⟨sW, hsW.1, hsW.2.1, rfl⟩

end Papers.arxiv_2612_09406
