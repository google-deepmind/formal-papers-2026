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

public import Papers.arxiv_2612_35802.CycleStars

@[expose] public section

/-! Components of a selective graph of large minimum outdegree. -/
namespace Papers.arxiv_2612_35802.CycleBound
open Classical
noncomputable section
variable {n k : Nat} {G H : Graph n} {S B : VSet n} {c : Coloring n}
    {P Q : WalkList n} {x y z a b u v : Fin n}

theorem cycleWiden (hp : cycleOn G B P) (hi : inside B S) : cycleOn G S P :=
  ⟨hp.1,hp.2.1,fun _ h => hi _ (hp.2.2.1 _ h),hp.2.2.2⟩

theorem hitCons (S : VSet n) (x : Fin n) (P : WalkList n) :
    hits S (x::P) = hits S P + (if S x then 1 else 0) := by
  by_cases h : S x <;> simp [hits,h]

theorem hitSnoc (S : VSet n) (x : Fin n) (P : WalkList n) :
    hits S (P++[x]) = hits S P + (if S x then 1 else 0) := by
  by_cases h : S x <;> simp [hits,h]

theorem hitHead (hp : P.head? = some x) :
    hits (neighbors G x) P.tail = hits (neighbors G x) P := by
  obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp hp
  rw [hitCons,ite_eq_right (show ¬neighbors G x x from fun h => adjNe h rfl)]
  rfl

theorem hitLast (hp : P.getLast? = some x) :
    hits (neighbors G x) P.dropLast = hits (neighbors G x) P := by
  obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp hp
  rw [hitSnoc,ite_eq_right (show ¬neighbors G x x from fun h => adjNe h rfl)]
  simp

theorem closeHits (hp : pathOn G B P) (hl : P.head? = some x) (hr : P.getLast? = some y)
    (hn : 3 ≤ P.length) (hd : P.length ≤ hits (neighbors G x) P + hits (neighbors G y) P) :
    hasCycle G B P.length := by
  rw [←hitHead hl,←hitLast hr] at hd
  obtain ⟨U,V,i,j,h,h1,h2,hi,hj⟩ := jointIndex _ _ P hd hp.1
  subst P
  have hd' := (List.nodup_append.mp hp.2.1).2.1
  have hg := linkSplit (G := G) (P := U) (Q := V) hp.2.2.2
  have hu : U.head? = some x := by
    cases U <;> first | exact hl | simp at h1
  have hv : V.getLast? = some y := by
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h2
    rw [List.getLast?_append,List.getLast?_eq_some_getLast (by simp : j::t ≠ [])] at hr
    rw [List.getLast?_eq_some_getLast (by simp : j::t ≠ [])]
    exact hr
  have he := List.Perm.append_left U (List.reverse_perm V).symm
  have hq := linkJoin hg.1 (linkReverse hg.2 hd') h1
    (by rw [List.head?_reverse,hv]) (adjSym hi)
  have hp' : pathOn G B (U ++ V.reverse) :=
    ⟨by have := he.length_eq;grind,he.nodup hp.2.1,fun _ hh => hp.2.2.1 _ (he.mem_iff.mpr hh),hq⟩
  exact ⟨_,kpClose hp' (by simp [List.head?_append,hu])
    (by simp [List.getLast?_append,List.getLast?_reverse,h2]) (adjSym hj)
    (by rw [←he.length_eq];exact hn),he.length_eq.symm⟩

variable (h : Selective c S G k)
include h

theorem Selective.trapped (hp : pathOn G B (a::P)) (hl : (a::P).getLast? = some z)
    (hn : (a::P).length+2 = k) (hx : pins c S G z x) (ho : x ∉ a::P)
    (hi : inside B S) : k/2 ≤ hits (neighbors G a) (a::P ++ [x]) := by
  have hh := pathWiden hp hi
  apply h.pinInside (hh.2.2.1 a (by simp [verts]))
  intro y hy
  apply Classical.byContradiction
  intro hno
  have ht := pathPrepend hh rfl (adjSym hy.1) (h.inSet hy.1)
    (fun h' => hno (List.mem_append_left _ h'))
  exact h.noPins ht (by rw [List.getLast?_cons_of_ne_nil hp.1,hl]) (by simp at hn ⊢;omega)
    (by simp at hno ho ⊢;grind) hy hx

theorem Selective.pivot (hp : pathOn G S (a::b::P)) (hl : (a::b::P).getLast? = some z)
    (hn : (a::b::P).length+1 = k) (hx : pins c S G z x) (ho : x ∉ a::b::P)
    (ha : k/2 ≤ hits (neighbors G a) (a::b::P)) (haz : ¬adj G a z)
    (hbx : ¬adj G b x) : False := by
  have hk := h.hk
  have hP : P ≠ [] := by rintro rfl;simp at hn;omega
  have hL : P.getLast? = some z := by
    rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_cons_of_ne_nil hP] at hl
    exact hl
  have hb := h.trapped (kpRight (A := [a]) (B := b::P) hp (by simp))
    (by rw [List.getLast?_cons_of_ne_nil hP,hL]) (by simp at hn ⊢;omega) hx
    (fun h' => ho (List.mem_cons_of_mem _ h')) (fun _ h' => h')
  have h1 : k/2 ≤ hits (neighbors G a) P.dropLast + 1 := by
    rw [hitCons,ite_eq_right (show ¬neighbors G a a from fun h' => adjNe h' rfl),hitCons] at ha
    obtain ⟨L,he⟩ := List.getLast?_eq_some_iff.mp hL
    rw [he,hitSnoc,ite_eq_right (show ¬neighbors G a z from haz)] at ha
    simp [he];split at ha <;> omega
  have h2 : k/2 ≤ hits (neighbors G b) P.tail + 1 := by
    rw [hitSnoc,ite_eq_right (show ¬neighbors G b x from hbx),hitCons,ite_eq_right (show ¬neighbors G b b from fun h' => adjNe h' rfl)] at hb
    cases P with
    | nil => contradiction
    | cons u L => rw [hitCons] at hb;simp;split at hb <;> omega
  obtain ⟨U,V,i,j,hUV,hu,hv,h1',h2'⟩ := jointIndex (neighbors G b) (neighbors G a) P
    (by simp at hn;omega) hP
  subst P
  have hne : U ≠ [] := by rintro rfl;simp at hu
  have hne' : V ≠ [] := by rintro rfl;simp at hv
  have hq := kpRight (A := [a]) (B := b::(U++V)) hp (by simp)
  have hU := vinePrefix (P := b::U) (Q := V) hq (by simp)
  have hV := kpRight (A := b::U) (B := V) hq hne'
  have hd : apart (verts (b::U).reverse) (verts V) := by
    intro w hw hw'
    exact (List.nodup_append.mp (show ((b::U)++V).Nodup from hq.2.1)).2.2
      _ (List.mem_reverse.mp hw) _ hw' rfl
  have hr := kpJoin (pathReverse hU) hV (by rw [List.getLast?_reverse];rfl) hv h2' hd
  have hm := List.Perm.append_right V (List.reverse_perm (b::U))
  have hi : ((b::U).reverse ++ V).head? = some i := by
    rw [List.head?_append,List.head?_reverse,List.getLast?_cons_of_ne_nil hne,hu];rfl
  have he : ((b::U).reverse ++ V).getLast? = some z := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast hne'] at hL ⊢
    exact hL
  have hR := pathPrepend hr hi h1' (hp.2.2.1 a (by simp [verts]))
    (fun h' => (List.nodup_cons.mp hp.2.1).1 (hm.mem_iff.mp h'))
  have hf : col c x z ≠ col c x a := by
    intro hh
    obtain ⟨e,he'⟩ := getEdge (x := x) (y := a) (by grind)
    have h' := (pairEnds he').2.2 _ (hx.2 e (edgeEnds he' (h.inSet hx.1) (h.inSet (adjSym h1')))
      (by rw [eqCol c he',colSym c z x,hh]))
    have := adjNe hx.1; have := List.mem_of_getLast? hL
    have := (List.nodup_cons.mp hp.2.1).1;grind
  have hcol := (h.shift hp hl hn (h.inSet hx.1) ho (h.adjFresh hp (adjSym hx.1) ho) hf).1
  have hcol' : col c a i = col c x a := by
    obtain ⟨L,hpp⟩ := List.head?_eq_some_iff.mp hi
    have hperm := hm.cons a
    rw [hpp] at hR hperm he
    have ho' := fun h' => ho (hperm.mem_iff.mp h')
    exact (h.shift hR (by rw [List.getLast?_cons_of_ne_nil (by simp),he])
      (by rw [hperm.length_eq];exact hn) (h.inSet hx.1) ho'
      (h.adjFresh hR (adjSym hx.1) ho') hf).1
  obtain ⟨e,hg,he'⟩ := headAdj hp
  obtain ⟨f,hf',hf''⟩ := h1'
  have := repInject h.hr he' hf'' (by rw [eqCol c hg,eqCol c hf',hcol,hcol'])
  have := pairVertices hg;have := pairVertices hf'
  have hni : b ≠ i := fun h' => (List.nodup_cons.mp hU.2.1).1 (h'.symm ▸ List.mem_of_getLast? hu)
  grind

theorem Selective.reach (hc : component G S B) (hp : pathOn G B P)
    (hl : P.getLast? = some z) (hn : P.length+1 = k)
    (hh : P.head? = some a) (ha : k/2 ≤ hits (neighbors G a) P)
    (hf : ¬hasCycle G B (k-1)) :
    ∃ x, pins c S G z x ∧ x ∉ P := by
  apply Classical.byContradiction
  intro he
  have h' : k/2 ≤ hits (neighbors G z) P := h.pinInside (hc.1 _ (hp.2.2.1 _ (List.mem_of_getLast? hl)))
    (fun y hy => Classical.byContradiction fun ho => he ⟨y,hy,ho⟩)
  have := h.hk
  apply hf
  rw [show k-1 = P.length by omega]
  exact closeHits hp hh hl (by omega) (by omega)

theorem Selective.advance (hc : component G S B) (hf : ¬hasCycle G B (k-1))
    (hp : pathOn G B P) (hl : P.getLast? = some z) (hn : P.length+1 = k)
    (hx : pins c S G z x) (ho : x ∉ P) : False := by
  have hk := h.hk
  have hu : 3 ≤ P.length := by omega
  obtain ⟨w,a,b,L,rfl⟩ : ∃ w a b L, P = w::a::b::L := by
    match P with
    | [] | [_] | [_,_] => simp at hu
    | w::a::b::L => exact ⟨_,_,_,_,rfl⟩
  have hx' := hc.2.2 _ _ (hp.2.2.1 _ (List.mem_of_getLast? hl)) (h.inSet hx.1) hx.1
  have hr := kpRight (A := [w]) (B := a::b::L) hp (by simp)
  rw [List.getLast?_cons_of_ne_nil hr.1] at hl
  have ho' : x ∉ a::b::L := fun h' => ho (List.mem_cons_of_mem _ h')
  have hq := pathSnoc hr hl hx.1 hx' ho'
  have ha := h.trapped hr hl hn hx ho' hc.1
  have hL : (a::b::L ++ [x]).length+1 = k := by simp at hn ⊢;omega
  have hlast : (a::b::L ++ [x]).getLast? = some x := by rw [List.getLast?_append];rfl
  obtain ⟨y,hy,hy'⟩ := h.reach hc hq hlast hL rfl ha hf
  apply h.pivot (pathWiden hq hc.1) hlast hL hy hy' ha
  · intro hadj
    exact hf ⟨_,kpClose hq rfl hlast (adjSym hadj) (by omega),by omega⟩
  intro hadj
  have ht := kpRight (A := [a]) (B := b::(L++[x])) hq (by simp)
  change (a::b::(L++[x])).getLast? = some x at hlast
  rw [List.getLast?_cons_of_ne_nil ht.1] at hlast
  have hyB := hc.2.2 _ _ hx' (h.inSet hy.1) hy.1
  have hT := pathSnoc ht hlast hy.1 hyB (fun h' => hy' (List.mem_cons_of_mem _ h'))
  exact hf ⟨_,kpClose hT rfl (by rw [List.getLast?_append];rfl) (adjSym hadj) (by simp),
    by simp at hL ⊢;omega⟩

theorem Selective.cycleD (hc : component G S B) (hp : pathOn G B P) (hn : P.length+1 = k) :
    hasCycle G B (k-1) := by
  apply Classical.byContradiction
  intro hf
  have hh := List.head?_eq_some_head hp.1
  have hl := List.getLast?_eq_some_getLast hp.1
  have ha : k/2 ≤ hits (neighbors G (P.head hp.1)) P := by
    apply h.pinInside (hc.1 _ (hp.2.2.1 _ (List.mem_of_head? hh)))
    intro y hy
    apply Classical.byContradiction
    intro ho
    exact h.advance hc hf (pathReverse hp) (by rw [List.getLast?_reverse,hh])
      (by rw [List.length_reverse,hn]) hy (by simpa using ho)
  obtain ⟨_,hx,ho⟩ := h.reach hc hp hl hn hh ha hf
  exact h.advance hc hf hp hl hn hx ho

theorem Selective.degBound (hc : component G S B) (ha : B a) :
    k/2 ≤ degreeIn G B a := by
  apply Nat.le_trans (h.many _ (hc.1 _ ha))
  apply cardMono
  rintro y ⟨had,_⟩
  have hy := hc.2.2 _ _ ha (h.inSet had) had
  obtain ⟨e,he,hg⟩ := had
  exact ⟨_,he,hg,edgeEnds he ha hy⟩

theorem Selective.hamilton (hc : component G S B) :
    k/2 < card B ∧ card B < k ∧ hasCycle G B (card B) := by
  obtain ⟨a,ha⟩ := hc.2.1.1
  have hlo := Nat.lt_of_le_of_lt (h.degBound hc ha) (dcSmallDegree ha)
  have hk := h.hk
  refine ⟨hlo,?_⟩
  obtain ⟨P,hp⟩ := getLongest G ha
  by_cases hn : k-1 ≤ P.length
  · obtain ⟨Q,hq,hl⟩ := pathLengthDown hp.1 (k := k-1) (by omega) hn
    obtain ⟨R,hr,hh⟩ := h.cycleD hc hq (by omega)
    obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos (l := R) (by omega)
    have hi : inside B (verts R) := propagate hc.2.1 (hr.2.2.1 _ hb) hb
      (fun _ _ h' _ _ had => h.isolated (cycleWiden hr hc.1) (by omega) h' (adjSym had))
    have he := cardMono hi
    have he' := cardMono hr.2.2.1
    rw [cardList hr.2.1] at he he'
    exact ⟨by omega,_,hr,by omega⟩
  have hc' : component G (allV n) B := ⟨fun _ _ => trivial,hc.2.1,
    fun _ _ h' _ had => hc.2.2 _ _ h' (h.inSet had) had⟩
  have hd : ∀ x, B x → k/2 ≤ deg G x := fun v hv =>
    Nat.le_trans (h.many _ (hc.1 _ hv)) (cardMono (fun _ h' => h'.1))
  have hh := List.head?_eq_some_head hp.1.1
  have hl := List.getLast?_eq_some_getLast hp.1.1
  obtain ⟨R,x,y,hr,hm,h1,h2,had⟩ := closeLongest hc' hp hh hl (by
    have := hd _ (hp.1.2.2.1 _ (List.mem_of_head? hh))
    have := hd _ (hp.1.2.2.1 _ (List.mem_of_getLast? hl))
    omega)
  have := longestSpans hc.2.1 hr h1 h2 had
  have := hm.length_eq
  have hl' := cardMono hr.1.2.2.1
  rw [cardList hr.1.2.1] at hl'
  exact ⟨by omega,_,kpClose hr.1 h1 h2 had (by omega),by omega⟩

end
end Papers.arxiv_2612_35802.CycleBound
