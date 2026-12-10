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
# Endpoint assignments (Lemma 2.1)

An abstract form of Lemma `endpoints` of `arXiv:2612.09406v1` (Section 2). A family `Fam` of
configurations (of an arbitrary type `C`) is given through their successor assignments
`asg c : V → Option V` and their free ends `fe c`, together with a set `El` of eligible vertices
and a reference member `c₀`.

* `Qualifies`, `endR`: qualifying sets and their union `R` (part (a)).
* `IsWitness`: a member exposing `w` and agreeing with the reference outside `R`.
* `mem_endR_of_expose`, `mem_endR_of_switch`: the exposure statement of part (a).
* `endQ`, `mem_endQ_of_witness`, `card_endR_eq`: the image set `Q` and the blank count of
  part (b).
* `sum_extra_heads`, `card_le_extra`: the degree counts behind `eq:lower` (part (c)).
* `two_mul_card_eq_window`, `two_mul_card_le_window`: the shift identity `eq:shift` and the
  window bound of part (d).
* `two_mul_sum_card_adj_le`, `two_mul_add_one_le_card`: the arc count of an oriented graph
  (at most `binom s 2` arcs among `s` vertices) used throughout the paper.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset

section Abstract

variable {V C : Type*} [Fintype V] [DecidableEq V]
variable (asg : C → V → Option V) (fe : C → V) (Fam : Set C) (El : Finset V) (c₀ : C)

/-- `B` qualifies: it consists of eligible vertices, contains the reference free end, and each
of its vertices is exposed by a member of the family agreeing with the reference outside `B`. -/
@[expose] def Qualifies (B : Finset V) : Prop :=
  B ⊆ El ∧ fe c₀ ∈ B ∧ ∀ w ∈ B, ∃ c ∈ Fam, fe c = w ∧ ∀ x ∉ B, asg c x = asg c₀ x

/-- The union `R` of all qualifying sets. -/
@[expose] noncomputable def endR : Finset V := by
  classical exact (univ.powerset.filter (Qualifies asg fe Fam El c₀)).sup id

/-- A witness for `w`: a member exposing `w` and agreeing with the reference outside `R`. -/
@[expose] def IsWitness (c : C) (w : V) : Prop :=
  c ∈ Fam ∧ fe c = w ∧ ∀ x ∉ endR asg fe Fam El c₀, asg c x = asg c₀ x

/-- The set `Q` of nonblank images of `R` under the reference assignment. -/
@[expose] noncomputable def endQ : Finset V := by
  classical exact univ.filter (fun y => ∃ x ∈ endR asg fe Fam El c₀, asg c₀ x = some y)

variable {asg fe Fam El c₀}

/-- Lemma `endpoints`(a): `R` qualifies. -/
theorem endR_qualifies (hc₀ : c₀ ∈ Fam) (hel : fe c₀ ∈ El) :
    Qualifies asg fe Fam El c₀ (endR asg fe Fam El c₀) := by
  classical
  let R := endR asg fe Fam El c₀
  have hsingle : Qualifies asg fe Fam El c₀ {fe c₀} := by
    refine ⟨?_, by simp, ?_⟩
    · intro x hx
      simp only [mem_singleton] at hx
      subst x
      exact hel
    · intro w hw
      simp only [mem_singleton] at hw
      subst w
      exact ⟨c₀, hc₀, rfl, fun x _ => rfl⟩
  have hmem_single : {fe c₀} ∈
      univ.powerset.filter (Qualifies asg fe Fam El c₀) := by
    simp [hsingle]
  have hRmem : ∀ B ∈ univ.powerset.filter (Qualifies asg fe Fam El c₀),
      B ⊆ R := by
    intro B hB x hx
    exact (Finset.le_sup (f := id) hB) hx
  have hsub : R ⊆ El := by
    intro x hx
    rcases (Finset.mem_sup.mp hx) with ⟨B, hB, hxB⟩
    exact (Finset.mem_filter.mp hB).2.1 hxB
  have hfe : fe c₀ ∈ R := by
    exact (Finset.le_sup (f := id) hmem_single) (by simp)
  refine ⟨hsub, hfe, ?_⟩
  intro w hw
  rcases Finset.mem_sup.mp hw with ⟨B, hB, hwB⟩
  rcases (Finset.mem_filter.mp hB).2.2.2 w hwB with ⟨c, hc, hcw, hagree⟩
  refine ⟨c, hc, hcw, ?_⟩
  intro x hx
  exact hagree x (fun hxB => hx (hRmem B hB hxB))

theorem endR_subset : endR asg fe Fam El c₀ ⊆ El := by
  classical
  intro x hx
  rcases Finset.mem_sup.mp hx with ⟨B, hB, hxB⟩
  exact (Finset.mem_filter.mp hB).2.1 hxB

theorem fe_mem_endR (hc₀ : c₀ ∈ Fam) (hel : fe c₀ ∈ El) : fe c₀ ∈ endR asg fe Fam El c₀ := by
  exact (endR_qualifies (asg := asg) (fe := fe) (Fam := Fam)
    (El := El) (c₀ := c₀) hc₀ hel).2.1

theorem isWitness_ref (hc₀ : c₀ ∈ Fam) : IsWitness asg fe Fam El c₀ c₀ (fe c₀) := by
  exact ⟨hc₀, rfl, fun _ _ => rfl⟩

theorem exists_isWitness (_hc₀ : c₀ ∈ Fam) (_hel : fe c₀ ∈ El) {w : V}
    (hw : w ∈ endR asg fe Fam El c₀) : ∃ c, IsWitness asg fe Fam El c₀ c w := by
  classical
  rcases Finset.mem_sup.mp hw with ⟨B, hB, hwB⟩
  rcases (Finset.mem_filter.mp hB).2.2.2 w hwB with ⟨c, hc, hcw, hagree⟩
  have hBR : B ⊆ endR asg fe Fam El c₀ := by
    intro x hx
    exact (Finset.le_sup (f := id) hB) hx
  refine ⟨c, hc, hcw, ?_⟩
  intro x hx
  exact hagree x (fun hxB => hx (hBR hxB))

/-- Lemma `endpoints`(a): no member exposes an eligible `v ∉ R` while agreeing with the
reference outside `R ∪ {v}`. -/
theorem mem_endR_of_expose (hc₀ : c₀ ∈ Fam) (hel : fe c₀ ∈ El) {c : C} {v : V} (hc : c ∈ Fam)
    (hv : v ∈ El) (hfe : fe c = v)
    (hagree : ∀ x ∉ insert v (endR asg fe Fam El c₀), asg c x = asg c₀ x) :
    v ∈ endR asg fe Fam El c₀ := by
  classical
  let R := endR asg fe Fam El c₀
  have hR := endR_qualifies (asg := asg) (fe := fe) (Fam := Fam)
    (El := El) (c₀ := c₀) hc₀ hel
  have hnew : Qualifies asg fe Fam El c₀ (insert v R) := by
    refine ⟨?_, mem_insert_of_mem hR.2.1, ?_⟩
    · intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | hx
      · exact hv
      · exact hR.1 hx
    · intro w hw
      simp only [mem_insert] at hw
      rcases hw with rfl | hw
      · exact ⟨c, hc, hfe, hagree⟩
      · rcases exists_isWitness (asg := asg) (fe := fe) (Fam := Fam)
          (El := El) (c₀ := c₀) hc₀ hel hw with ⟨c', hc'⟩
        refine ⟨c', hc'.1, hc'.2.1, ?_⟩
        intro x hx
        exact hc'.2.2 x (fun hxR => hx (mem_insert_of_mem hxR))
  have hmem : insert v R ∈ univ.powerset.filter
      (Qualifies asg fe Fam El c₀) := by
    simp [hnew]
  exact (Finset.le_sup (f := id) hmem) (by simp)

/-- The switching form of Lemma `endpoints`(a): a member obtained from a witness for `w` by
changing the assignment only at `w` and at its new free end `v` (eligible) has `v ∈ R`. -/
theorem mem_endR_of_switch (hc₀ : c₀ ∈ Fam) (hel : fe c₀ ∈ El) {c c' : C} {w v : V}
    (hc : IsWitness asg fe Fam El c₀ c w) (hw : w ∈ endR asg fe Fam El c₀) (hc' : c' ∈ Fam)
    (hv : v ∈ El) (hfe : fe c' = v) (hagree : ∀ x, x ≠ w → x ≠ v → asg c' x = asg c x) :
    v ∈ endR asg fe Fam El c₀ := by
  apply mem_endR_of_expose (asg := asg) (fe := fe) (Fam := Fam)
    (El := El) (c₀ := c₀) hc₀ hel hc' hv hfe
  intro x hx
  have hxR : x ∉ endR asg fe Fam El c₀ := by
    intro hxR
    exact hx (mem_insert_of_mem hxR)
  have hxw : x ≠ w := by
    intro h
    exact hxR (h ▸ hw)
  have hxv : x ≠ v := by
    intro h
    exact hx (by simp [h])
  exact (hagree x hxw hxv).trans (hc.2.2 x hxR)

/-- Lemma `endpoints`(b): in every witness the nonblank images of `R` lie in `Q`, provided
assignments are injective on nonblank values and all members have the same image set. -/
theorem mem_endQ_of_witness
    (hinj : ∀ c ∈ Fam, ∀ x x' y, asg c x = some y → asg c x' = some y → x = x')
    (himg : ∀ c ∈ Fam, ∀ y, (∃ x, asg c x = some y) ↔ (∃ x, asg c₀ x = some y))
    (_hc₀ : c₀ ∈ Fam) {c : C} {w : V} (hc : IsWitness asg fe Fam El c₀ c w) {x y : V}
    (hx : x ∈ endR asg fe Fam El c₀) (hxy : asg c x = some y) :
    y ∈ endQ asg fe Fam El c₀ := by
  classical
  have himg' := (himg c hc.1 y).1 ⟨x, hxy⟩
  rcases himg' with ⟨x', hx'⟩
  have hx'R : x' ∈ endR asg fe Fam El c₀ := by
    by_contra hx'R
    have hcx' : asg c x' = some y := (hc.2.2 x' hx'R).trans hx'
    have heq : x = x' := hinj c hc.1 x x' y hxy hcx'
    exact hx'R (heq ▸ hx)
  simpa [endQ] using ⟨x', hx'R, hx'⟩

/-- Lemma `endpoints`(b): in every witness, `|R| = ℓ + |Q|` where `ℓ` counts the blanks in `R`. -/
theorem card_endR_eq
    (hinj : ∀ c ∈ Fam, ∀ x x' y, asg c x = some y → asg c x' = some y → x = x')
    (himg : ∀ c ∈ Fam, ∀ y, (∃ x, asg c x = some y) ↔ (∃ x, asg c₀ x = some y))
    (hc₀ : c₀ ∈ Fam) {c : C} {w : V} (hc : IsWitness asg fe Fam El c₀ c w) :
    #(endR asg fe Fam El c₀) =
      #((endR asg fe Fam El c₀).filter (fun x => asg c x = none)) +
        #(endQ asg fe Fam El c₀) := by
  classical
  let R := endR asg fe Fam El c₀
  let N := R.filter (fun x => ∃ y, asg c x = some y)
  let f : ∀ x, x ∈ N → V := fun x hx =>
    Classical.choose (Finset.mem_filter.mp
      (show x ∈ R.filter (fun x => ∃ y, asg c x = some y) from hx)).2
  have hf : ∀ x (hx : x ∈ N), asg c x = some (f x hx) := by
    intro x hx
    exact Classical.choose_spec (Finset.mem_filter.mp hx).2
  have hNQ : #N = # (endQ asg fe Fam El c₀) := by
    refine Finset.card_bij f ?_ ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact mem_endQ_of_witness (asg := asg) (fe := fe) (Fam := Fam)
        (El := El) (c₀ := c₀) hinj himg hc₀ hc hx'.1 (hf x hx)
    · intro x₁ hx₁ x₂ hx₂ heq
      apply hinj c hc.1 x₁ x₂ (f x₁ hx₁)
      · exact hf x₁ hx₁
      · simpa [heq] using hf x₂ hx₂
    · intro y hy
      rcases (by simpa [endQ] using hy) with ⟨x₀, hx₀, h₀⟩
      rcases (himg c hc.1 y).2 ⟨x₀, h₀⟩ with ⟨x, hxy⟩
      have hxR : x ∈ R := by
        by_contra hxR
        have h₀x : asg c₀ x = some y := by
          rw [← hc.2.2 x hxR]
          exact hxy
        have heq : x = x₀ := hinj c₀ hc₀ x x₀ y h₀x h₀
        exact hxR (heq ▸ hx₀)
      have hxN : x ∈ N := by
        exact Finset.mem_filter.mpr ⟨hxR, ⟨y, hxy⟩⟩
      refine ⟨x, hxN, ?_⟩
      exact Option.some.inj ((hf x hxN).symm.trans hxy)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := R) (fun x => ∃ y, asg c x = some y)
  have hcomp :
      R.filter (fun x => ¬∃ y, asg c x = some y) =
        R.filter (fun x => asg c x = none) := by
    apply Finset.ext
    intro x
    by_cases hx : x ∈ R
    · simp only [Finset.mem_filter, hx, true_and]
      cases h : asg c x <;> simp
    · simp [hx]
  rw [hcomp] at hpart
  dsimp [R, N] at hpart hNQ ⊢
  omega

end Abstract

section Counting

variable {V : Type*} {G : Digraph V} [DecidableRel G.Adj]

/-- An oriented graph has at most `binom s 2` arcs among any `s` vertices. -/
theorem two_mul_sum_card_adj_le (hG : G.IsOriented) (W : Finset V) :
    2 * ∑ x ∈ W, #(W.filter (G.Adj x)) ≤ #W * (#W - 1) := by
  classical
  have hlocal : ∀ x ∈ W,
      #(W.filter (G.Adj x)) + #(W.filter (fun y => G.Adj y x)) ≤ #W - 1 := by
    intro x hx
    have hloop : ¬G.Adj x x := fun h => hG h h
    have hdis : Disjoint (W.filter (G.Adj x))
        (W.filter (fun y => G.Adj y x)) := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact hG (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
    have hsub₁ : W.filter (G.Adj x) ⊆ W.erase x := by
      intro y hy
      have hyW := (Finset.mem_filter.mp hy).1
      have hyne : y ≠ x := by
        intro heq
        subst y
        exact hloop (Finset.mem_filter.mp hy).2
      exact Finset.mem_erase.mpr ⟨hyne, hyW⟩
    have hsub₂ : W.filter (fun y => G.Adj y x) ⊆ W.erase x := by
      intro y hy
      have hyW := (Finset.mem_filter.mp hy).1
      have hyne : y ≠ x := by
        intro heq
        subst y
        exact hloop (Finset.mem_filter.mp hy).2
      exact Finset.mem_erase.mpr ⟨hyne, hyW⟩
    calc
      #(W.filter (G.Adj x)) + #(W.filter (fun y => G.Adj y x)) =
          #((W.filter (G.Adj x)) ∪ (W.filter (fun y => G.Adj y x))) := by
            symm
            exact Finset.card_union_of_disjoint hdis
      _ ≤ #(W.erase x) := Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
      _ = #W - 1 := Finset.card_erase_of_mem hx
  have hsum := Finset.sum_le_sum (s := W) (fun x hx => hlocal x hx)
  have hin :
      (∑ x ∈ W, #(W.filter (fun y => G.Adj y x))) =
        ∑ y ∈ W, #(W.filter (G.Adj y)) := by
    calc
      (∑ x ∈ W, #(W.filter (fun y => G.Adj y x))) =
          ∑ x ∈ W, ∑ y ∈ W, if G.Adj y x then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.card_filter]
      _ = ∑ y ∈ W, ∑ x ∈ W, if G.Adj y x then 1 else 0 := by
            exact Finset.sum_comm
      _ = ∑ y ∈ W, #(W.filter (G.Adj y)) := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.card_filter]
  calc
    2 * ∑ x ∈ W, #(W.filter (G.Adj x)) =
        (∑ x ∈ W, #(W.filter (G.Adj x))) +
          (∑ x ∈ W, #(W.filter (G.Adj x))) := by omega
    _ = (∑ x ∈ W, #(W.filter (G.Adj x))) +
          (∑ x ∈ W, #(W.filter (fun y => G.Adj y x))) := by rw [hin]
    _ = ∑ x ∈ W, (#(W.filter (G.Adj x)) +
          #(W.filter (fun y => G.Adj y x))) := by
            rw [Finset.sum_add_distrib]
    _ ≤ ∑ x ∈ W, (#W - 1) := hsum
    _ = #W * (#W - 1) := by
      apply Finset.sum_const_nat
      intro x hx
      rfl

/-- If every vertex of a nonempty set `W` has at least `d` outneighbors in `W`, then
`|W| ≥ 2d + 1` (average outdegree bound, Section 3). -/
theorem two_mul_add_one_le_card (hG : G.IsOriented) {W : Finset V} (hW : W.Nonempty) {d : ℕ}
    (h : ∀ x ∈ W, d ≤ #(W.filter (G.Adj x))) : 2 * d + 1 ≤ #W := by
  classical
  have hsum : #W * d ≤ ∑ x ∈ W, #(W.filter (G.Adj x)) := by
    calc
      #W * d = ∑ x ∈ W, d := by
        symm
        apply Finset.sum_const_nat
        intro x hx
        rfl
      _ ≤ ∑ x ∈ W, #(W.filter (G.Adj x)) :=
        Finset.sum_le_sum (fun x hx => h x hx)
  have hmul : 2 * (#W * d) ≤ #W * (#W - 1) := by
    calc
      2 * (#W * d) ≤ 2 * ∑ x ∈ W, #(W.filter (G.Adj x)) :=
        Nat.mul_le_mul_left 2 hsum
      _ ≤ #W * (#W - 1) := two_mul_sum_card_adj_le hG W
  have hpos : 0 < #W := Finset.card_pos.mpr hW
  have hcancel : 2 * d ≤ #W - 1 := by
    apply Nat.le_of_mul_le_mul_left
    · simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
    · exact hpos
  omega

/-- Lemma `endpoints`(c), one vertex: at most `|Q|` outneighbors lie in `Q`. -/
theorem card_le_extra [DecidableEq V] (Q W : Finset V) (w : V) :
    #(W.filter (G.Adj w)) ≤ #Q + #((W \ Q).filter (G.Adj w)) := by
  classical
  have hsub : W.filter (G.Adj w) ⊆
      Q ∪ ((W \ Q).filter (G.Adj w)) := by
    intro x hx
    by_cases hxQ : x ∈ Q
    · exact Finset.mem_union.mpr (Or.inl hxQ)
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp hx).1, hxQ⟩, (Finset.mem_filter.mp hx).2⟩))
  calc
    #(W.filter (G.Adj w)) ≤ #(Q ∪ ((W \ Q).filter (G.Adj w))) :=
      Finset.card_le_card hsub
    _ ≤ #Q + #((W \ Q).filter (G.Adj w)) := Finset.card_union_le _ _

/-- Lemma `endpoints`(c), summed over `I ⊆ Q`: with at most `i (|Q| - i)` arcs from `I` to
`Q \ I` and at most `binom i 2` arcs inside `I`,
`i (2d + i + 1) ≤ 2 ∑_{w ∈ I} p_w + 2 i |Q|`. -/
theorem sum_extra_heads (hG : G.IsOriented) [DecidableEq V] {I Q W : Finset V} (hIQ : I ⊆ Q)
    (_hQW : Q ⊆ W)
    {d : ℕ} (hdeg : ∀ w ∈ I, d ≤ #(W.filter (G.Adj w))) :
    #I * (2 * d + #I + 1) ≤
      2 * ∑ w ∈ I, #((W \ Q).filter (G.Adj w)) + 2 * #I * #Q := by
  classical
  have hsplitW : ∀ w ∈ I,
      #(W.filter (G.Adj w)) ≤
        #((W \ Q).filter (G.Adj w)) + #(Q.filter (G.Adj w)) := by
    intro w hw
    have hsub : W.filter (G.Adj w) ⊆
        ((W \ Q).filter (G.Adj w)) ∪ (Q.filter (G.Adj w)) := by
      intro x hx
      by_cases hxQ : x ∈ Q
      · exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨hxQ, (Finset.mem_filter.mp hx).2⟩))
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨(Finset.mem_filter.mp hx).1, hxQ⟩, (Finset.mem_filter.mp hx).2⟩))
    calc
      #(W.filter (G.Adj w)) ≤
          #(((W \ Q).filter (G.Adj w)) ∪ (Q.filter (G.Adj w))) :=
        Finset.card_le_card hsub
      _ ≤ #((W \ Q).filter (G.Adj w)) + #(Q.filter (G.Adj w)) :=
        Finset.card_union_le _ _
  have hsplitQ : ∀ w ∈ I,
      #(Q.filter (G.Adj w)) ≤
        #((Q \ I).filter (G.Adj w)) + #(I.filter (G.Adj w)) := by
    intro w hw
    have hsub : Q.filter (G.Adj w) ⊆
        ((Q \ I).filter (G.Adj w)) ∪ (I.filter (G.Adj w)) := by
      intro x hx
      by_cases hxI : x ∈ I
      · exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨hxI, (Finset.mem_filter.mp hx).2⟩))
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨(Finset.mem_filter.mp hx).1, hxI⟩, (Finset.mem_filter.mp hx).2⟩))
    calc
      #(Q.filter (G.Adj w)) ≤
          #(((Q \ I).filter (G.Adj w)) ∪ (I.filter (G.Adj w))) :=
        Finset.card_le_card hsub
      _ ≤ #((Q \ I).filter (G.Adj w)) + #(I.filter (G.Adj w)) :=
        Finset.card_union_le _ _
  let e := ∑ w ∈ I, #((W \ Q).filter (G.Adj w))
  let r := ∑ w ∈ I, #((Q \ I).filter (G.Adj w))
  let a := ∑ w ∈ I, #(I.filter (G.Adj w))
  have hbase : #I * d ≤ e + r + a := by
    calc
      #I * d ≤ ∑ w ∈ I, #(W.filter (G.Adj w)) := by
        calc
          #I * d = ∑ w ∈ I, d := by
            symm
            apply Finset.sum_const_nat
            intro w hw
            rfl
          _ ≤ ∑ w ∈ I, #(W.filter (G.Adj w)) :=
            Finset.sum_le_sum (fun w hw => hdeg w hw)
      _ ≤ ∑ w ∈ I, (#((W \ Q).filter (G.Adj w)) +
          #((Q \ I).filter (G.Adj w)) + #(I.filter (G.Adj w))) := by
        apply Finset.sum_le_sum
        intro w hw
        exact (hsplitW w hw).trans (by
          simpa [add_assoc] using
            Nat.add_le_add_left (hsplitQ w hw)
              #((W \ Q).filter (G.Adj w)))
      _ = e + r + a := by
        simp only [e, r, a, Finset.sum_add_distrib, add_assoc]
  have hr : r ≤ #I * #(Q \ I) := by
    dsimp [r]
    calc
      ∑ w ∈ I, #((Q \ I).filter (G.Adj w)) ≤
          ∑ w ∈ I, #(Q \ I) := by
        apply Finset.sum_le_sum
        intro w hw
        exact Finset.card_filter_le _ _
      _ = #I * #(Q \ I) := by
        apply Finset.sum_const_nat
        intro w hw
        rfl
  have ha : 2 * a ≤ #I * (#I - 1) := by
    dsimp [a]
    exact two_mul_sum_card_adj_le hG I
  have hbound :
      2 * (#I * d) ≤ 2 * e + 2 * (#I * #(Q \ I)) + #I * (#I - 1) := by
    exact by omega
  have hdiff : #(Q \ I) + #I = #Q :=
    Finset.card_sdiff_add_card_eq_card hIQ
  have hsumI : #I * (#I - 1) + #I * (#I + 1) =
      2 * (#I * #I) := by
    by_cases hI : #I = 0
    · simp [hI]
    · have hIpos : 1 ≤ #I := Nat.one_le_iff_ne_zero.mpr hI
      have hsub : #I - 1 + (#I + 1) = 2 * #I := by omega
      calc
        #I * (#I - 1) + #I * (#I + 1) =
            #I * ((#I - 1) + (#I + 1)) := by ring
        _ = #I * (2 * #I) := by rw [hsub]
        _ = 2 * (#I * #I) := by ring
  calc
    #I * (2 * d + #I + 1) =
        2 * (#I * d) + #I * (#I + 1) := by ring
    _ ≤ (2 * e + 2 * (#I * #(Q \ I)) + #I * (#I - 1)) +
        #I * (#I + 1) := Nat.add_le_add_right hbound _
    _ = 2 * e + 2 * #I * #Q := by
      calc
        _ = 2 * e + 2 * (#I * #(Q \ I)) +
            (#I * (#I - 1) + #I * (#I + 1)) := by
              ring
        _ = 2 * e + 2 * (#I * #(Q \ I)) + 2 * (#I * #I) := by
          rw [hsumI]
        _ = 2 * e + 2 * (#I * #Q) := by
          calc
            _ = 2 * e + 2 * (#I * (#(Q \ I) + #I)) := by ring
            _ = 2 * e + 2 * (#I * #Q) := by rw [hdiff]
        _ = 2 * e + 2 * #I * #Q := by ring
    _ = 2 * ∑ w ∈ I, #((W \ Q).filter (G.Adj w)) + 2 * #I * #Q := by
      dsimp [e]

end Counting

section Window

/-- Lemma `endpoints`(d), `eq:shift`: for positions `X` (numbered from `1`),
`2|X| = |X ∪ (X - 1)| + |X ∩ (X - 1)|`, the overlap being the positions `j ∈ X` with
`j + 1 ∈ X`. -/
theorem two_mul_card_eq_window (X : Finset ℕ) (h0 : 0 ∉ X) :
    2 * #X = #(X ∪ X.image (· - 1)) + #(X.filter (fun j => j + 1 ∈ X)) := by
  classical
  have himage : #(X.image (· - 1)) = #X := by
    rw [Finset.card_image_iff]
    intro a ha b hb hab
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun ha0 => h0 (ha0 ▸ ha))
    have hb0 : 0 < b := Nat.pos_of_ne_zero (fun hb0 => h0 (hb0 ▸ hb))
    have haeq : a - 1 + 1 = a := by omega
    have hbeq : b - 1 + 1 = b := by omega
    have hab' : a - 1 = b - 1 := by simpa using hab
    calc
      a = a - 1 + 1 := haeq.symm
      _ = b - 1 + 1 := by rw [hab']
      _ = b := hbeq
  have hinter :
      X ∩ X.image (· - 1) = X.filter (fun j => j + 1 ∈ X) := by
    ext j
    constructor
    · intro hj
      have hjX := (Finset.mem_inter.mp hj).1
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hj).2 with
        ⟨k, hk, hkj⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero (fun hk0 => h0 (hk0 ▸ hk))
      have hkj' : k = j + 1 := by omega
      subst k
      exact Finset.mem_filter.mpr ⟨hjX, hk⟩
    · intro hj
      have hj' := Finset.mem_filter.mp hj
      exact Finset.mem_inter.mpr
        ⟨hj'.1, Finset.mem_image.mpr ⟨j + 1, hj'.2, by omega⟩⟩
  calc
    2 * #X = #X + #X := by omega
    _ = #X + #(X.image (· - 1)) := by rw [himage]
    _ = #(X ∪ X.image (· - 1)) + #(X ∩ X.image (· - 1)) := by
      rw [Finset.card_union_add_card_inter]
    _ = #(X ∪ X.image (· - 1)) + #(X.filter (fun j => j + 1 ∈ X)) := by
      rw [hinter]

/-- Lemma `endpoints`(d), window bound: if the positions lie in `[lo, hi]` with `lo ≥ 1`, the
positions together with their predecessors use at most `hi + 2 - lo` positions. -/
theorem two_mul_card_le_window (X : Finset ℕ) {lo hi : ℕ} (hlo : 1 ≤ lo)
    (hX : X ⊆ Icc lo hi) :
    2 * #X ≤ (hi + 2 - lo) + #(X.filter (fun j => j + 1 ∈ X)) := by
  classical
  have h0 : 0 ∉ X := by
    intro hzero
    have hz := hX hzero
    simp only [mem_Icc] at hz
    omega
  have hsub : X ∪ X.image (· - 1) ⊆ Icc (lo - 1) hi := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hx' := hX hx
      simp only [mem_Icc] at hx' ⊢
      omega
    · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hy' := hX hy
      simp only [mem_Icc] at hy' ⊢
      exact ⟨Nat.sub_le_sub_right hy'.1 1,
        (Nat.sub_le _ _).trans hy'.2⟩
  have hcard : #(Icc (lo - 1) hi) = hi + 2 - lo := by
    rw [Nat.card_Icc]
    omega
  calc
    2 * #X = #(X ∪ X.image (· - 1)) +
        #(X.filter (fun j => j + 1 ∈ X)) :=
      two_mul_card_eq_window X h0
    _ ≤ #(Icc (lo - 1) hi) + #(X.filter (fun j => j + 1 ∈ X)) := by
      gcongr
    _ = (hi + 2 - lo) + #(X.filter (fun j => j + 1 ∈ X)) := by
      rw [hcard]

end Window

end Papers.arxiv_2612_09406
