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

public import Papers.arxiv_2612_35802.CycleCore

@[expose] public section

/-! Edges between different components. -/
namespace Papers.arxiv_2612_35802.CycleBound
open Classical
noncomputable section
variable {n k l : Nat} {G H R : Graph n} {S B C D : VSet n} {c : Coloring n}
    {P Q : WalkList n} {x y z a b u v : Fin n} {e f : Edge n}

theorem contain (hc : component G S D) (hb : connected G B) (hi : inside B S)
    (hx : B x) (hd : D x) : inside B D :=
  propagate hb hx hd (fun _ _ h _ h' ha => hc.2.2 _ _ h (hi _ h') ha)

theorem separate (hb : component G S B) (hc : component G S C)
    (hc' : C x) (hn : ¬B x) : apart B C :=
  fun _ h h' => hn (contain hb hc.2.1 hc.1 h' h _ hc')

theorem breakConnected (hp : hasCycle G B (card B)) (f : Edge n)
    (hi : ∀ e, G e → e ≠ f → H e) : connected H B := by
  obtain ⟨P,hp,hl⟩ := hp
  obtain ⟨Q,hq,hm,hn⟩ := breakCycle (cycleWiden hp (S := allV n) (fun _ _ => trivial)) f
  have he := (sameVerts hm).symm.trans (spans hp.2.2.1 hp.2.1 (by omega))
  have hQ : pathOn H (allV n) Q := ⟨hq.1,hq.2.1,hq.2.2.1,fun e h =>
    hi _ (hq.2.2.2 _ h) (fun he' => hn (he' ▸ h))⟩
  rw [←he];exact pathVertexConnected hQ

theorem crossFresh (hk : 4 ≤ k) (hs : safe c S k) (hh : high c S (k/2)) (hg : sample c S H)
    (hb : component (marked c S H) S B) (hc : component (marked c S H) S C)
    (ha : apart B C) (hx : B x) (hy : C y) : fresh c (marked c S H) (col c x y) := by
  intro f hf he
  have h := selective hk hs hh hg
  obtain ⟨h1,_,hB⟩ := h.hamilton hb
  obtain ⟨h2,_,hC⟩ := h.hamilton hc
  obtain ⟨e,he'⟩ := getEdge (x := x) (y := y) (by intro h';exact ha _ hx (h'.symm ▸ hy))
  have hcol := he.trans (eqCol c he').symm
  have hem := edgeEnds he' (hb.1 _ hx) (hc.1 _ hy)
  let J := marked c S (swapIn c H e)
  have hj : Selective c S J k := selective hk hs hh (swapSample hg hem)
  have hi : ∀ g, marked c S H g → g ≠ f → J g := fun g h' hn =>
    ⟨.inr ⟨h'.1,fun hc' => hn (repInject hg.1 h'.1 hf.1 (hc'.trans hcol.symm))⟩,h'.2⟩
  have had : adj J x y := ⟨e,he',.inl rfl,by rw [←hcol];exact hf.2⟩
  obtain ⟨D,hd,hdx⟩ := componentAt J (hb.1 _ hx)
  have hl := disjointCard ha (contain hd (breakConnected hB f hi) hb.1 hx hdx)
    (contain hd (breakConnected hC f hi) hc.1 hy (hd.2.2 _ _ hdx (hc.1 _ hy) had))
  have := (hj.hamilton hd).2.1
  omega

/-- Every host edge between disjoint components of G on S has a color absent from G. -/
def external (c : Coloring n) (S : VSet n) (G : Graph n) :=
  ∀ {B C : VSet n}, component G S B → component G S C → apart B C →
    ∀ {x y}, B x → C y → fresh c G (col c x y)

theorem pathOrder (hp : hasCycle G B (card B)) (hx : B x) (hl : 1 ≤ l) (hu : l ≤ card B) :
    ∃ P, pathOn G B P ∧ P.head? = some x ∧ P.length = l := by
  obtain ⟨C,hc,hn⟩ := hp
  have hm : x ∈ C := by change verts C x;rw [spans hc.2.2.1 hc.2.1 (by omega)];exact hx
  obtain ⟨R,hr,he⟩ := dcRotate hc hm
  have hh : ((x::R).take l).length = l := by rw [List.length_take,←he.length_eq];omega
  have hne : (x::R).take l ≠ [] := by intro he;rw [he] at hh;simp at hh;omega
  have ht := vinePrefix (P := (x::R).take l) (Q := (x::R).drop l)
    (by rw [List.take_append_drop];exact (dcOpen hr).1) hne
  exact ⟨_,ht,by cases l with | zero => omega | succ _ => rfl,hh⟩

theorem third (hc : 3 ≤ card B) (hx : B x) (y : Fin n) : ∃ z, B z ∧ z ≠ x ∧ z ≠ y := by
  have := removeOneCard hx
  obtain ⟨z,hz,hn⟩ := vineOther (L := without B x) (by omega) y
  exact ⟨z,hz.1,hz.2,hn⟩

theorem doubleLink (hs : safe c S k) (hk : 3 ≤ k) (hr : rainbow c G)
    (hp : pathOn G S P) (hq : pathOn G S Q)
    (ha : P.head? = some a) (hb : P.getLast? = some b)
    (hx : Q.head? = some x) (hy : Q.getLast? = some y)
    (hd : apart (verts P) (verts Q)) (hn : P.length+Q.length = k)
    (h1 : fresh c G (col c b x)) (h2 : fresh c G (col c a y)) :
    col c b x = col c a y := by
  have hne : b ≠ x := fun h' => hd _ (List.mem_of_getLast? hb) (h'.symm ▸ List.mem_of_head? hx)
  have hR := kpJoin (plusPath hp b x) (plusPath hq b x) hb hx (adjPlus _ hne) hd
  obtain ⟨e,he,he'⟩ := collide (x := a) (y := y) hs (plusRainbow hr h1) hR
    (by rw [List.head?_append,ha];rfl) (by rw [List.getLast?_append,hy];rfl)
    (by rw [List.length_append,hn]) hk
  rcases hR.2.2.2 _ he with hh|hh
  · exact (h2 _ hh he').elim
  exact (eqCol _ hh).symm.trans he'

variable (h : Selective c S G k)
include h

theorem Selective.filled (hb : component G S B) (hs : card B+2 ≤ k)
    (hz : ¬B z) (hx : B x) (hy : B y) (he : x ≠ y) :
    ∃ P, pathOn G B P ∧ P.head? = some x ∧ P.getLast? = some y ∧ P.length = card B := by
  by_cases hh : 4 ≤ card B
  · exact oreEnds hh hz hx hy he (fun a b h1 h2 _ _ => by
      have := h.degBound hb h1;have := h.degBound hb h2;omega)
  have hk := h.hk
  have hl := (h.hamilton hb).1
  have had (a b) (h1 : B a) (h2 : B b) (h3 : a ≠ b) : adj G a b := by
    apply Classical.byContradiction
    intro hn
    have := gapDegree h1 h2 h3 hn
    have := h.degBound hb h1
    omega
  obtain ⟨w,hw,h1,h2⟩ := third (by omega) hx y
  have hp := pathPrepend (pathSingleton G hy) rfl (had _ _ hw hy h2) hw (by simp [h2])
  exact ⟨_,pathPrepend hp rfl (had _ _ hx hw h1.symm) hx (by simp [he,h1.symm]),
    rfl,rfl,by simp;omega⟩

variable (hf : external c S G)
include hf

theorem Selective.column (hb : component G S B) (hc : component G S C)
    (ha : apart B C) (hu : B u) (hv : B v) (hx : C x) :
    col c u x = col c v x := by
  have hk := h.hk
  obtain ⟨h1,h2,hB⟩ := h.hamilton hb
  obtain ⟨h3,_,hC⟩ := h.hamilton hc
  have hd : ¬B x := fun h' => ha _ h' hx
  have heq {P Q : WalkList n} {a b y : Fin n} (hp : pathOn G B P) (hq : pathOn G C Q)
      (ha' : P.head? = some a) (hb' : P.getLast? = some b)
      (hx' : Q.head? = some x) (hy' : Q.getLast? = some y) (hl : P.length+Q.length=k) :
      col c b x = col c a y :=
    doubleLink h.hs (by omega) h.hr (pathWiden hp hb.1) (pathWiden hq hc.1) ha' hb' hx' hy'
      (fun _ h' h'' => ha _ (hp.2.2.1 _ h') (hq.2.2.1 _ h'')) hl
      (hf hb hc ha (hp.2.2.1 _ (List.mem_of_getLast? hb')) hx)
      (hf hb hc ha (hp.2.2.1 _ (List.mem_of_head? ha')) (hq.2.2.1 _ (List.mem_of_getLast? hy')))
  by_cases ht : card B+2 ≤ k
  · obtain ⟨Q,hq,hh,hl⟩ := pathOrder (l := k-card B) hC hx (by omega) (by omega)
    obtain ⟨w,hw,hwu,hwv⟩ := third (by omega) hu v
    have he (i) (hi : B i) (hne : w ≠ i) : col c i x = col c w (Q.getLast hq.1) := by
      obtain ⟨P,hp,hp1,hp2,hp3⟩ := h.filled hb ht hd hw hi hne
      exact heq hp hq hp1 hp2 hh (List.getLast?_eq_some_getLast hq.1) (by omega)
    exact (he _ hu hwu).trans (he _ hv hwv).symm
  obtain ⟨R,hr,hl⟩ := hB
  have he := spans hr.2.2.1 hr.2.1 (by omega)
  have hR : cycleOn (cycleGraph R) (allV n) R := ⟨hr.1,hr.2.1,fun _ _ => trivial,fun _ h' => h'⟩
  have hi : connected (cycleGraph R) B := by rw [←he];exact pathVertexConnected (openCycle hR).1
  have step (a b) (had : adj (cycleGraph R) a b) : col c a x = col c b x := by
    obtain ⟨e,he',hg⟩ := had
    obtain ⟨P,i,j,hp,hm,hh,hl',hij⟩ := openAtEdge hR hg
    have hp' : pathOn G B P := ⟨hp.1,hp.2.1,fun _ h' => hr.2.2.1 _ (hm.mem_iff.mpr h'),
      fun _ h' => hr.2.2.2 _ (hp.2.2.2 _ h')⟩
    have := heq hp' (pathSingleton G hx) hh hl' rfl rfl (by simp;have := hm.length_eq;omega)
    have := pairVertices he';have := pairVertices hij;grind
  exact propagate (T := fun z => col c u x = col c z x) hi hu rfl
    (fun _ _ h' _ _ had => h'.trans (step _ _ had)) _ hv

theorem Selective.blockColor (hb : component G S B) (hc : component G S C)
    (ha : apart B C) (hu : B u) (hv : B v) (hx : C x) (hy : C y) :
    col c u x = col c v y := by
  rw [h.column hf hb hc ha hu hv hx,colSym c v x,colSym c v y]
  exact h.column hf hc hb (fun _ h' h'' => ha _ h'' h') hx hy hv

theorem Selective.triangle (hb : component G S B) (hc : component G S C)
    (hd : component G S D) (hbc : apart B C) (hbd : apart B D) (hcd : apart C D)
    (hx : B x) (hy : C y) (hz : D z)
    (h1 : col c x y ≠ col c x z) (h2 : col c x y ≠ col c y z)
    (h3 : col c y z ≠ col c x z) : False := by
  have hk := h.hk
  obtain ⟨hB,_,hb'⟩ := h.hamilton hb
  obtain ⟨hC,_,hc'⟩ := h.hamilton hc
  obtain ⟨P,hp,hp1,hL⟩ := pathOrder (l := k/2) hb' hx (by omega) (by omega)
  obtain ⟨Q,hq,hq1,hM⟩ := pathOrder (l := k-k/2-1) hc' hy (by omega) (by omega)
  let a := P.getLast hp.1
  let b := Q.getLast hq.1
  have hp2 : P.getLast? = some a := List.getLast?_eq_some_getLast hp.1
  have hq2 : Q.getLast? = some b := List.getLast?_eq_some_getLast hq.1
  have ha := hp.2.2.1 _ (List.mem_of_getLast? hp2)
  have hbb := hq.2.2.1 _ (List.mem_of_getLast? hq2)
  have hr := plusRainbow h.hr (hf hb hc hbc ha hy)
  have hn : a ≠ y := by intro h';exact hbc _ ha (h'.symm ▸ hy)
  have ht := kpJoin (plusPath (pathWiden hp hb.1) a y) (plusPath (pathWiden hq hc.1) a y)
    hp2 hq1 (adjPlus _ hn) (fun _ h' h'' => hbc _ (hp.2.2.1 _ h') (hq.2.2.1 _ h''))
  have he := doubleLink h.hs (by omega) hr ht (pathSingleton _ (hd.1 _ hz))
    (x := z) (y := z) (a := x) (b := b)
    (by rw [List.head?_append,hp1];rfl) (by rw [List.getLast?_append,hq2];rfl) rfl rfl
    (by
      intro i hi hi'
      have : i = z := by simpa [verts] using hi'
      subst i
      exact (List.mem_append.mp hi).elim (fun h' => hbd _ (hp.2.2.1 _ h') hz)
        (fun h' => hcd _ (hq.2.2.1 _ h') hz))
    (by simp;omega) (plusFresh (hf hc hd hcd hbb hz) (by
      rw [h.column hf hb hc hbc ha hx hy,h.column hf hc hd hcd hbb hy hz];exact h2))
    (plusFresh (hf hb hd hbd hx hz) (by rw [h.column hf hb hc hbc ha hx hy];exact h1))
  rw [h.column hf hc hd hcd hbb hy hz] at he
  exact h3 he

-- Only one color on the cut can be lost on removing a component.
theorem Selective.unique (hb : component G S B) (hx : B x) (hu : B u)
    (hy : S y) (hv : S v) (hny : ¬B y) (hnv : ¬B v)
    (h1 : fresh c (endsIn (diffV S B)) (col c x y))
    (h2 : fresh c (endsIn (diffV S B)) (col c u v)) :
    col c x y = col c u v := by
  obtain ⟨C,hc,hy'⟩ := componentAt G hy
  obtain ⟨D,hd,hv'⟩ := componentAt G hv
  have hbc := separate hb hc hy' hny
  have hbd := separate hb hd hv' hnv
  by_cases hcv : C v
  · exact h.blockColor hf hb hc hbc hx hu hy' hcv
  have hcd := separate hc hd hv' hcv
  have hyv : y ≠ v := fun h' => hcv (h' ▸ hy')
  obtain ⟨e,he⟩ := getEdge hyv
  have hmem := edgeEnds (S := diffV S B) he ⟨hy,hny⟩ ⟨hv,hnv⟩
  rw [h.column hf hb hd hbd hu hx hv'] at h2 ⊢
  apply Classical.byContradiction
  intro hne
  exact h.triangle hf hb hc hd hbc hbd hcd hx hy' hv' hne
    (fun h' => h1 _ hmem ((eqCol c he).trans h'.symm))
    (fun h' => h2 _ hmem ((eqCol c he).trans h'))

end
end Papers.arxiv_2612_35802.CycleBound
