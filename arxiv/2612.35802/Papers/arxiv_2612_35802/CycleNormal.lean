/-
Copyright 2026 Duo-Lei Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Duo-Lei Wang, Anti-Ramsey Numbers of Linear Forests with Even-Order Paths,
arXiv:2612.35802v1, https://arxiv.org/abs/2612.35802v1
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Lean adaptation of the author's companion formalization for the Formal Papers module system.
https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416
-/

public import Papers.arxiv_2612_35802.CyclePaths

@[expose] public section

/-! The last step of the short-order case. A tight bound on the cost of
vertex deletions forces the deleted vertices to induce a clique. -/
namespace Papers.arxiv_2612_35802.CycleBound
open Classical
noncomputable section
variable {n k r : Nat} {G H : Graph n} {S B : VSet n} {c : Coloring n} {v w : Fin n}

theorem incidentSize (G : Graph n) (x : Fin n) :
    size (fun e => G e ∧ incident e x) = deg G x := by
  apply Nat.le_antisymm (incidentBound _ _)
  unfold deg
  rw [←starCount x (neighbors G x) (fun h => adjNe h rfl)]
  apply monoSize
  rintro e ⟨h,he⟩
  exact ⟨edgeOfAdj he _ (by simp [onEdges,recover h]),h⟩

theorem countStep {R : Graph n} {B : VSet n} {x : Fin n} (hx : B x) :
    countIn R B + countIn R (outside (without B x)) =
      countIn R (without B x) + countIn R (outside B) + deg R x := by
  let D := without B x
  let L : Graph n := fun e => R e ∧ incident e x ∧ endsIn B e
  let M : Graph n := fun e => R e ∧ incident e x ∧ endsIn (outside D) e
  have hl := splitSize (induced R B) (induced R D) L
    (by unfold D L induced endsIn incident without; grind)
    (by unfold D L induced endsIn incident without; grind)
  have hm := splitSize (induced R (outside D)) (induced R (outside B)) M
    (by unfold M D induced endsIn incident outside without; grind)
    (by unfold M D induced endsIn incident outside without; grind)
  have he := splitSize (fun e => R e ∧ incident e x) L M
    (by unfold L M D endsIn incident outside without; grind)
    (by
      intro e
      have h : e.val.1 ≠ e.val.2 := by have := e.property; omega
      unfold L M D endsIn incident outside without
      grind)
  have hv := incidentSize R x
  unfold countIn
  unfold D at *
  omega

theorem atLeast {R : Graph n} {B : VSet n} {k : Nat}
    (hl : ∀ v, B v → k ≤ deg R v) :
    size R + countIn R B ≥ countIn R (outside B) + k * card B := by
  by_cases h : 0 < card B
  · obtain ⟨x,hx⟩ := cardPos h
    have hd := removeOneCard hx
    have hst := countStep (R := R) hx
    have hi := atLeast (R := R) (B := without B x) (k := k) (fun v hv => hl v hv.1)
    rw [← hd, Nat.mul_add, Nat.mul_one]
    have := hl x hx
    omega
  · have hc : card B = 0 := by omega
    have hz := sixCliqueCap R B
    rw [hc] at hz
    have h0 : chooseTwo 0 = 0 := by decide
    have hm : induced R (outside B) = R := by
      have hx : ∀ v, ¬ B v := by
        intro v hv
        have := removeOneCard hv
        omega
      funext e
      simp [induced, outside, endsIn, hx]
    unfold countIn at *
    rw [hm,hc,Nat.mul_zero]
    omega
termination_by card B
decreasing_by omega


theorem tightDeg (h : ∀ x, B x → r ≤ deg G x) (ht : size G + countIn G B ≤
    countIn G (outside B) + r * card B) (hv : B v) : deg G v = r := by
  have hd := removeOneCard hv
  have hst := countStep (R := G) hv
  have hi := atLeast (R := G) (B := without B v) (k := r) (fun i hi => h i hi.1)
  rw [← hd, Nat.mul_add, Nat.mul_one] at ht
  have := h v hv
  omega

theorem inducedSame (hg : subgraph G (endsIn S)) : induced G S = G := by
  funext e; exact propext ⟨And.left,fun h => ⟨h,hg _ h⟩⟩

theorem swapSample (hg : sample c S G) {e : Edge n} (he : endsIn S e) :
    sample c S (swapIn c G e) := by
  refine ⟨rainbowSwap hg.1 e, fun _ h => h.elim (fun h => h.symm ▸ he) (fun h => hg.2.1 _ h.1),?_⟩
  intro f hf
  obtain ⟨g,hh,heq⟩ := hg.2.2 _ hf
  by_cases h : c g = c e
  · exact ⟨e,.inl rfl,h.symm.trans heq⟩
  exact ⟨g,.inr ⟨hh,h⟩,heq⟩

theorem minSample (hg : sample c S G) (hv : palette c (without S v) + r ≤ palette c S) :
    r ≤ deg G v := by
  have hh := lowCost hg v
  rw [degreeIn,inducedSame hg.2.1] at hh
  omega

theorem protect {e : Edge n} (hg : sample c S G) (he : endsIn S e)
    (hv : palette c (without S v) + r ≤ palette c S) (hd : deg G v = r)
    (hn : ¬incident e v) (ha : adj G v w) : adj (swapIn c G e) v w := by
  apply Classical.byContradiction
  intro h
  have hi : inside (neighbors (swapIn c G e) v) (neighbors G v) := by
    rintro z ⟨f,hf,rfl|hf'⟩
    · exact (hn (pairEnds hf).1).elim
    exact ⟨_,hf,hf'.1⟩
  have hl : deg (swapIn c G e) v < deg G v := cardStrict hi ha h
  have := minSample (swapSample hg he) hv
  omega

theorem normalEnd (hk : 6 ≤ k) (hr : 2 ≤ r) (hu : r < k/2)
    (hs : safe c S k) (hi : inside B S) (hb : card B = k-1) (hn : card S = k-1+r)
    (hd : chooseTwo (k-1) + chooseTwo r + 2 ≤ palette c S)
    (hl : ∀ v, S v → palette c (without S v) + r ≤ palette c S)
    (hc : palette c S ≤ palette c B + chooseTwo (r+1)) : False := by
  obtain ⟨R,hR⟩ := getSample c B
  obtain ⟨G,hg,hg'⟩ := extendSample (S := S) hR.1
    (fun e h => ⟨hi _ (hR.2.1 _ h).1,hi _ (hR.2.1 _ h).2⟩)
  have hle : palette c B ≤ countIn G B := by
    rw [←sampleSize hR]
    exact monoSize (fun _ h => ⟨hg' _ h,hR.2.1 _ h⟩)
  let Y := diffV S B
  have hy : card Y = r := by have : card B + card Y = card S := stableSplit hi;omega
  have hm : ∀ v, Y v → r ≤ deg G v := fun v hv => minSample hg (hl v hv.1)
  have hout : countIn G (outside Y) = countIn G B := by
    unfold countIn
    congr 1;funext e;apply propext
    have := hg.2.1 e
    unfold induced endsIn outside Y diffV
    unfold endsIn at this
    grind
  have h1 := atLeast hm
  have h2 := stableCliques G Y
  have h3 := sampleSize hg
  rw [hy] at h2
  have h4 := twiceChoose r
  rw [nextChoose] at hc
  have h5 : size G + countIn G Y ≤ countIn G (outside Y) + r * card Y := by
    rw [hy,hout]; omega
  have h6 : chooseTwo (card Y) ≤ countIn G Y := by rw [hy,hout] at h1;rw [hy];omega
  obtain ⟨v,hv⟩ := cardPos (S := Y) (by omega)
  obtain ⟨w,hw,hne⟩ := vineOther (L := Y) (by omega) v
  have ha : adj G v w := by
    apply Classical.byContradiction
    intro h
    have hh := gapDegree hv hw hne.symm h
    have hdel := egVertexDelete G Y v
    have ht := removeOneCard hv
    have hd' := stableCliques G (without Y v)
    rw [←ht,nextChoose] at h6
    omega
  have he : ∃ a, B a ∧ adj G v a := by
    apply Classical.byContradiction
    intro h
    have hdeg : deg G v ≤ degreeIn G Y v := by
      apply cardMono
      rintro a ⟨f,hf,hg'⟩
      have hn : ¬B a := fun hh => h ⟨a,hh,f,hf,hg'⟩
      refine ⟨_,hf,hg',?_⟩
      have := pairVertices hf
      have := hg.2.1 _ hg'
      unfold endsIn Y diffV at *
      grind
    have := dcSmallDegree (G := G) hv
    have := hm v hv;omega
  obtain ⟨a,hA,hva⟩ := he
  obtain ⟨b,hB,hba⟩ := vineOther (L := B) (by omega) a
  have hbw : b ≠ w := fun h => hw.2 (h ▸ hB)
  obtain ⟨e,he⟩ := pairExists hbw
  have hef : e ∈ edgeBetween b w := by simp [he]
  have hes : endsIn S e := by
    have := pairVertices hef; have := hi b hB;have := hw.1;unfold endsIn;grind
  have hev : ¬incident e v := by
    have h : b ≠ v := fun h => hv.2 (h ▸ hB)
    have := pairVertices hef;unfold incident;grind
  have hvd := tightDeg hm h5 hv
  have hv1 := protect hg hes (hl _ hv.1) hvd hev hva
  have hv2 := protect hg hes (hl _ hv.1) hvd hev ha
  have hmiss : missing (swapIn c G e) B ≤ card B-4 := by
    have hh : countIn G B ≤ countIn (swapIn c G e) B+1 := swapSize hg.1 (endsIn B) e
    rw [missing,hb];omega
  obtain ⟨P,hp,hh,hl',hL⟩ := nearFull (by omega) hmiss hA hB hba.symm
  have hP := pathPrepend (pathWiden hp hi) hh hv1 hv.1 (fun h => hv.2 (hp.2.2.1 _ h))
  have hQ := pathPrepend hP rfl (adjSym hv2) hw.1 (fun h =>
    hw.2 (hp.2.2.1 _ ((List.mem_cons.mp h).resolve_left hne)))
  have hlast : (w::v::P).getLast? = some b := by
    rw [List.getLast?_cons_of_ne_nil hP.1,List.getLast?_cons_of_ne_nil hp.1,hl']
  have hlen : (w::v::P).length = k := by simp only [List.length_cons];omega
  exact avoidRep hs (rainbowSwap hg.1 e)
    ⟨_,kpClose hQ rfl hlast ⟨_,hef,.inl rfl⟩ (by omega),hlen⟩


end
end Papers.arxiv_2612_35802.CycleBound
