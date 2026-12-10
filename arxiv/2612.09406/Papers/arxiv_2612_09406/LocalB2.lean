module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.LocalB3
/-! The endpoint-counting proof of Lemma 6.1(b). -/
public section
namespace Papers.arxiv_2612_09406
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

/-- Lemma 6.1(b): no two-path configuration on `U` satisfies (i) or (ii). -/
theorem local_b (hG : G.IsOriented) {d a : ℕ} (ha : 3 ≤ a) {U A Y : Finset V} (hA : A ⊆ U)
    (hY : Y ⊆ U) (hU : #U + a + 1 ≤ 2 * d) (hdeg : CommonDeg G d a U A Y) {K H : List V}
    {τ : Perm V} (hK : G.IsDirectedPath K) (hH : G.IsDirectedPath H) (hKH : (K ++ H).Nodup)
    (hτ : IsArcPerm G τ) (hτl : LongCycles a τ) (hfix : ∀ x ∈ K ++ H, τ x = x)
    (hcov : (K ++ H).toFinset ∪ τ.support = U) {α β v : V} (hα : α ∈ A) (hβ : β ∈ Y)
    (hroots : (K.head? = some α ∧ H.head? = some β) ∨ (K.head? = some β ∧ H.head? = some α))
    (hv : K.getLast? = some v) (hvα : G.Adj v α) (hvβ : G.Adj v β)
    (hcase : a < K.length ∨
      (K.head? = some α ∧ ∃ x γ, [x, γ] <:+: K ∧ γ ∈ Y ∧ G.Adj x β)) :
    False := by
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
  let R : Finset V := endR (fun c : C => asg c) free Fam U c₀
  let Q : Finset V := endQ (fun c : C => asg c) free Fam U c₀
  let B : Finset V := R.filter (fun x => asg c₀ x = none)
  let I : Finset V := R ∩ Q
  let Z : Finset V := U \ (R ∪ Q)
  let setup : LocalBSetup (G := G) d a U Y α β v c₀ pin free cat asg Fam R Q B I Z :=
    local_b_setup (G := G) hG ha hA hY hU hdeg hK hH hKH hτ hτl hfix hcov
      hα hβ hroots hv hvα hvβ hcase
  have hc₀ := setup.hc₀
  have hgood_parts := @setup.hgood_parts
  have hcat_valid := @setup.hcat_valid
  have hcat_supp := @setup.hcat_supp
  have hpin_spec := @setup.hpin_spec
  have hfree_spec := @setup.hfree_spec
  have hcat_last := @setup.hcat_last
  have hpin_mem := @setup.hpin_mem
  have hfree_mem := @setup.hfree_mem
  have hpin_ne_free := @setup.hpin_ne_free
  have hroot_image_iff := @setup.hroot_image_iff
  have hinj := setup.hinj
  have himg := setup.himg
  have hRmem := setup.hRmem
  have hQsub := setup.hQsub
  have hws := setup.hws
  have hfree_asg_none := @setup.hfree_asg_none
  have hBcard_bounds := setup.hBcard_bounds
  have hcardR := setup.hcardR
  have hcardU := setup.hcardU
  have hdegR := setup.hdegR
  have hno_cycle := @setup.hno_cycle
  have hno_H := @setup.hno_H
  have hno_K := @setup.hno_K
  have hrootQ : α ∉ Q ∧ β ∉ Q := by
    constructor
    · intro hαQ
      have hαQ' : ∃ x ∈ R, asg c₀ x = some α := by
        simpa [Q, endQ] using (Finset.mem_filter.mp hαQ).2
      rcases hαQ' with ⟨x, _, hxa⟩
      exact (hroot_image_iff (c := c₀) hc₀ (y := α)).mp ⟨x, hxa⟩ |>.2.1 rfl
    · intro hβQ
      have hβQ' : ∃ x ∈ R, asg c₀ x = some β := by
        simpa [Q, endQ] using (Finset.mem_filter.mp hβQ).2
      rcases hβQ' with ⟨x, _, hxb⟩
      exact (hroot_image_iff (c := c₀) hc₀ (y := β)).mp ⟨x, hxb⟩ |>.2.2 rfl
  have hc0_none_iff {x : V} (hx : x ∈ U) :
      asg c₀ x = none ↔ x = pin c₀ ∨ x = free c₀ := by
    by_cases hxp : x = pin c₀
    · subst x
      constructor
      · intro _
        exact Or.inl rfl
      · intro _
        dsimp [asg]
        exact ite_eq_left rfl
    · rw [show asg c₀ x = (cat c₀).asg x by simp [asg, hxp]]
      constructor
      · intro hxnone
        rcases (hcat_valid hc₀).asg_eq_none_iff.mp hxnone with hxout | hxlast
        · exact (hxout (by simpa [hcat_supp hc₀] using hx)).elim
        · exact Or.inr (Option.some.inj (hxlast.symm.trans (hcat_last hc₀)))
      · rintro (hxf | hxf)
        · exact (hxp hxf).elim
        · subst x
          exact (hcat_valid hc₀).asg_eq_none_iff.mpr (Or.inr (hcat_last hc₀))
  have hblank_count {c : C} {w : V}
      (hcw : IsWitness asg free Fam U c₀ c w) :
      (R.filter (fun x => asg c x = none)).card = B.card := by
    have hcR : R.card =
        (R.filter (fun x => asg c x = none)).card + Q.card := by
      simpa [R, Q] using
        (card_endR_eq hinj himg hc₀ hcw)
    omega
  have hpin_not_R_of_B1 {c : C} {w : V}
      (hcw : IsWitness asg free Fam U c₀ c w) (hwR : w ∈ R)
      (hB1 : B.card = 1) : pin c ∉ R := by
    intro hpinR
    have hfreeR : free c ∈ R := by simpa [hcw.2.1] using hwR
    have hfreeBlank : asg c (free c) = none := hfree_asg_none hcw.1
    have hpinBlank : asg c (pin c) = none := by
      dsimp [asg]
      exact ite_eq_left rfl
    have hsub : ({free c, pin c} : Finset V) ⊆
        R.filter (fun x => asg c x = none) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨hfreeR, hfreeBlank⟩
      · have : x = pin c := by simpa using hx
        subst x
        exact Finset.mem_filter.mpr ⟨hpinR, hpinBlank⟩
    have hcard := Finset.card_le_card hsub
    have hne := hpin_ne_free hcw.1
    have htwo : ({free c, pin c} : Finset V).card = 2 := by
      simp [Ne.symm hne]
    rw [htwo] at hcard
    rw [hblank_count hcw, hB1] at hcard
    omega
  have hpin_fixed_of_B1 {c : C} {w : V}
      (hcw : IsWitness asg free Fam U c₀ c w) (hwR : w ∈ R)
      (hB1 : B.card = 1) : pin c = pin c₀ := by
    have hpnot := hpin_not_R_of_B1 hcw hwR hB1
    have hpinU := hpin_mem hcw.1
    have hnone : asg c₀ (pin c) = none := by
      calc
        asg c₀ (pin c) = asg c (pin c) :=
          (hcw.2.2 (pin c) hpnot).symm
        _ = none := by simp [asg]
    rcases (hc0_none_iff hpinU).mp hnone with h | h
    · exact h
    · exfalso
      apply hpnot
      simpa [h] using hRmem
  have hupper :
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
              (fun y => y ∈ c.2.path) \ {c.2.path.head?.getD v}) :=
    local_b_hupper (G := G) (hG := hG) (ha := ha) (setup := setup)
      (_hblank_count := hblank_count)
      (_hpin_not_R_of_B1 := hpin_not_R_of_B1)
      (_hpin_fixed_of_B1 := hpin_fixed_of_B1)
  have hrel : U.card + I.card = 2 * Q.card + B.card + Z.card := hcardU
  let p : V → ℕ := fun w => #((U \ Q).filter (G.Adj w))
  have hlow {w : V} (hw : w ∈ R) :
      a + Z.card + B.card + 1 ≤ 2 * p w + I.card := by
    have hd := hdegR w hw
    have he := card_le_extra (G := G) Q U w
    have hp : d ≤ Q.card + p w := by
      dsimp [p]
      omega
    have hU' : 2 * Q.card + a + Z.card + B.card + 1 ≤
        2 * d + I.card := by
      omega
    omega
  by_cases hI : I.card = 0
  · have hBcases : B.card = 1 ∨ B.card = 2 := by
      omega
    rcases hBcases with hB1 | hB2
    · have hlow0 : a + Z.card + 2 ≤ 2 * p (free c₀) := by
        have h := hlow hRmem
        rw [hB1] at h
        omega
      have hu := hupper (c := c₀) (w := free c₀) hc₀
        (hfree_spec hc₀) hws hRmem
      have hu' : 2 * p (free c₀) ≤ a + Z.card + 1 := by
        by_cases hlong : c₀.2.path.length > a
        · have h := hu.1 hlong
          rw [hB1] at h
          dsimp [p]
          omega
        · have h := hu.2.1 (by omega)
          rw [hB1] at h
          dsimp [p]
          omega
      omega
    · have hu := hupper (c := c₀) (w := free c₀) hc₀
        (hfree_spec hc₀) hws hRmem
      have hlong0 : c₀.2.path.length > a := by
        by_contra hnot
        have hlow0 := hlow hRmem
        have huS := hu.2.1 (by omega)
        rw [hB2] at hlow0 huS
        dsimp [p] at hlow0
        omega
      have heq0 :
          2 * #((U \ Q).filter (G.Adj (free c₀))) =
            a - 1 + Z.card + 4 := by
        have hlow0 := hlow hRmem
        have huL := hu.1 hlong0
        rw [hB2] at hlow0 huL
        dsimp [p] at hlow0
        omega
      have hZsub0 := hu.2.2 hB2 hlong0 heq0
      have hKne0 : c₀.1.path ≠ [] :=
        (hgood_parts hc₀).1.isPath.ne_nil
      have hHne0 : c₀.2.path ≠ [] :=
        (hgood_parts hc₀).2.1.isPath.ne_nil
      let rK0 : V := c₀.1.path.head hKne0
      let rH0 : V := c₀.2.path.head hHne0
      have hrK0 : c₀.1.path.head? = some rK0 := by
        exact List.head?_eq_some_head hKne0
      have hrH0 : c₀.2.path.head? = some rH0 := by
        exact List.head?_eq_some_head hHne0
      have hrK0' : K.head? = some rK0 := by
        simpa [c₀, rK0] using hrK0
      have hrH0' : H.head? = some rH0 := by
        simpa [c₀, rH0] using hrH0
      have hrootKQ : rK0 ∉ Q := by
        rcases hroots with h | h
        · have heq : rK0 = α :=
            Option.some.inj (hrK0'.symm.trans h.1)
          simpa [heq] using hrootQ.1
        · have heq : rK0 = β :=
            Option.some.inj (hrK0'.symm.trans h.1)
          simpa [heq] using hrootQ.2
      have hrootHQ : rH0 ∉ Q := by
        rcases hroots with h | h
        · have heq : rH0 = β :=
            Option.some.inj (hrH0'.symm.trans h.2)
          simpa [heq] using hrootQ.2
        · have heq : rH0 = α :=
            Option.some.inj (hrH0'.symm.trans h.2)
          simpa [heq] using hrootQ.1
      have hcatSupp0 := hcat_supp hc₀
      change (c₀.1.path ++ c₀.2.path).toFinset ∪
        c₀.1.cyc.support = U at hcatSupp0
      have hrootKU : rK0 ∈ U := by
        have hm :
            rK0 ∈ (c₀.1.path ++ c₀.2.path).toFinset ∪
              c₀.1.cyc.support := by
          apply Finset.mem_union.mpr
          left
          apply List.mem_toFinset.mpr
          exact List.mem_append.mpr (Or.inl (List.head_mem hKne0))
        rw [hcatSupp0] at hm
        exact hm
      have hrootHU : rH0 ∈ U := by
        have hm :
            rH0 ∈ (c₀.1.path ++ c₀.2.path).toFinset ∪
              c₀.1.cyc.support := by
          apply Finset.mem_union.mpr
          left
          apply List.mem_toFinset.mpr
          exact List.mem_append.mpr (Or.inr (List.head_mem hHne0))
        rw [hcatSupp0] at hm
        exact hm
      have hrootHnotZ : rH0 ∉ Z := by
        intro hz
        have hz' := hZsub0 hz
        have hnot := (Finset.mem_sdiff.mp hz').2
        have hheadD : c₀.2.path.head?.getD v = rH0 := by
          simp [hrH0]
        exact hnot (by simp [hheadD])
      have hdis0 : c₀.1.path.Disjoint c₀.2.path := by
        simpa [c₀] using (List.nodup_append'.mp hKH).2.2
      have hrootKnotZ : rK0 ∉ Z := by
        intro hz
        have hz' := hZsub0 hz
        have hpathH :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz').1).2
        exact hdis0 (List.head_mem hKne0) hpathH
      have hrootKR : rK0 ∈ R := by
        by_contra hnotR
        apply hrootKnotZ
        refine Finset.mem_sdiff.mpr ⟨hrootKU, ?_⟩
        intro hRQ
        rcases Finset.mem_union.mp hRQ with hR | hQ
        · exact hnotR hR
        · exact hrootKQ hQ
      have hrootHR : rH0 ∈ R := by
        by_contra hnotR
        apply hrootHnotZ
        refine Finset.mem_sdiff.mpr ⟨hrootHU, ?_⟩
        intro hRQ
        rcases Finset.mem_union.mp hRQ with hR | hQ
        · exact hnotR hR
        · exact hrootHQ hQ
      obtain ⟨cR, hcR⟩ := exists_isWitness (asg := asg) (fe := free)
        (Fam := Fam) (El := U) (c₀ := c₀) hc₀ (hfree_mem hc₀) hrootKR
      have hcRend : cR.2.path.getLast? = some rK0 := by
        rw [hfree_spec hcR.1, hcR.2.1]
      have hlongR : cR.2.path.length > a := by
        by_contra hnot
        have hlowR := hlow hrootKR
        have huR := hupper hcR.1 hcRend hcR hrootKR
        have huS := huR.2.1 (by omega)
        dsimp [p] at hlowR
        omega
      have hKcR := (hgood_parts hcR.1).1
      have hHcR := (hgood_parts hcR.1).2.1
      have hKHcR := (hgood_parts hcR.1).2.2.2.2.1
      have hrootsR := (hgood_parts hcR.1).2.2.2.2.2.1
      have hHneR : cR.2.path ≠ [] := hHcR.isPath.ne_nil
      let rHR : V := cR.2.path.head hHneR
      have hrHR : cR.2.path.head? = some rHR := by
        exact List.head?_eq_some_head hHneR
      have hrK0αβ : rK0 = α ∨ rK0 = β := by
        rcases hroots with h | h
        · left
          exact Option.some.inj (hrK0'.symm.trans h.1)
        · right
          exact Option.some.inj (hrK0'.symm.trans h.1)
      have hrootR_mem :
          rK0 ∈ cR.1.path ∨ rHR = rK0 := by
        rcases hrootsR with h | h
        · rcases hrK0αβ with hkα | hkβ
          · left
            have heq : cR.1.path.head? = some rK0 := by
              simpa [hkα] using h.1
            exact List.mem_of_mem_head? heq
          · right
            have heq : rHR = β :=
              Option.some.inj (hrHR.symm.trans h.2)
            exact heq.trans hkβ.symm
        · rcases hrK0αβ with hkα | hkβ
          · right
            have heq : rHR = α :=
              Option.some.inj (hrHR.symm.trans h.2)
            exact heq.trans hkα.symm
          · left
            have heq : cR.1.path.head? = some rK0 := by
              simpa [hkβ] using h.1
            exact List.mem_of_mem_head? heq
      have hlastRmem : rK0 ∈ cR.2.path := by
        have hlast :
            cR.2.path.getLast hHneR = rK0 :=
          Option.some.inj
            ((List.getLast?_eq_some_getLast hHneR).symm.trans hcRend)
        rw [← hlast]
        exact List.getLast_mem _
      have hroot_eq : rHR = rK0 := by
        rcases hrootR_mem with hmem | heq
        · exact (List.disjoint_iff_ne.mp
            ((List.nodup_append'.mp hKHcR).2.2)
            rK0 hmem rK0 hlastRmem rfl).elim
        · exact heq
      have hheadR :
          cR.2.path[0]'(by have := hHcR.isPath.length_pos; omega) = rK0 := by
        simpa [rHR, hroot_eq] using
          (List.head_eq_getElem hHneR).symm
      have hlastR :
          cR.2.path[cR.2.path.length - 1]'(by
            have := hHcR.isPath.length_pos
            omega) = rK0 := by
        have hlast? :
            cR.2.path[cR.2.path.length - 1]? = some rK0 := by
          simpa [List.getLast?_eq_getElem?, hcRend] using hcRend
        rw [List.getElem?_eq_getElem (by
          have := hHcR.isPath.length_pos
          omega)] at hlast?
        exact Option.some.inj hlast?
      have hlenR : cR.2.path.length ≤ 1 := by
        by_contra hnot
        have hlen2 : 2 ≤ cR.2.path.length := by omega
        have hidx :
            0 = cR.2.path.length - 1 :=
          (hHcR.isPath.nodup.getElem_inj).mp
            (hheadR.trans hlastR.symm)
        omega
      omega
  · have hIpos : 0 < I.card := Nat.pos_of_ne_zero hI
    have hsum := sum_extra_heads (G := G) hG
      (I := I) (Q := Q) (W := U) (inter_subset_right) hQsub
      (d := d) (by
        intro w hw
        exact hdegR w (inter_subset_left hw))
    have hscalar : 2 * Q.card + a + Z.card + B.card + 2 ≤
        2 * d + I.card + 1 := by
      omega
    have hmul := Nat.mul_le_mul_left I.card hscalar
    have hlow_sum :
        I.card * (a + Z.card + B.card + 2) ≤
          2 * ∑ w ∈ I, #((U \ Q).filter (G.Adj w)) := by
      have htarget :
          I.card * (a + Z.card + B.card + 2) +
              2 * I.card * Q.card ≤
            2 * ∑ w ∈ I, #((U \ Q).filter (G.Adj w)) +
              2 * I.card * Q.card := by
        calc
          I.card * (a + Z.card + B.card + 2) +
                2 * I.card * Q.card =
              I.card * (2 * Q.card + a + Z.card + B.card + 2) := by
                ring
          _ ≤ I.card * (2 * d + I.card + 1) := hmul
          _ ≤ 2 * ∑ w ∈ I, #((U \ Q).filter (G.Adj w)) +
                2 * I.card * Q.card := hsum
      omega
    have hupper_term : ∀ w ∈ I,
        2 * p w ≤ a + Z.card + B.card + 1 := by
      intro w hw
      obtain ⟨c, hc⟩ := exists_isWitness (asg := asg) (fe := free)
        (Fam := Fam) (El := U) (c₀ := c₀) hc₀ (hfree_mem hc₀)
        (inter_subset_left hw)
      have hcend : c.2.path.getLast? = some w := by
        rw [hfree_spec hc.1, hc.2.1]
      have hu := hupper hc.1 hcend hc (inter_subset_left hw)
      have hB_le := hBcard_bounds.2
      by_cases hlong : c.2.path.length > a
      · have ht := hu.1 hlong
        dsimp [p]
        omega
      · have ht := hu.2.1 (by omega)
        dsimp [p]
        omega
    have hupper_sum :
        2 * ∑ w ∈ I, p w ≤ I.card * (a + Z.card + B.card + 1) := by
      calc
        2 * ∑ w ∈ I, p w = ∑ w ∈ I, 2 * p w := by
          rw [Finset.mul_sum]
        _ ≤ ∑ w ∈ I, (a + Z.card + B.card + 1) := by
          exact Finset.sum_le_sum (fun w hw => hupper_term w hw)
        _ = I.card * (a + Z.card + B.card + 1) := by
          simp
    have hlow_sum' :
        I.card * (a + Z.card + B.card + 2) ≤ 2 * ∑ w ∈ I, p w := by
      simpa [p] using hlow_sum
    have hlt : I.card * (a + Z.card + B.card + 1) <
        I.card * (a + Z.card + B.card + 2) := by
      exact (Nat.mul_lt_mul_left hIpos).2 (by omega)
    exact (Nat.not_lt_of_ge (hlow_sum'.trans hupper_sum)) hlt

end Papers.arxiv_2612_09406
