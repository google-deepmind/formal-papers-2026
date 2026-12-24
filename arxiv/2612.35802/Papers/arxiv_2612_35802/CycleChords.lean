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

public import Papers.arxiv_2612_35802.CycleGroups

@[expose] public section

/-! Density around a longest cycle. For a missing cycle length k, complementary
shifts by k-3 and L-k+1 match the forbidden pairs of chords at adjacent ends
of a Hamilton path on the L cycle vertices. -/
namespace Papers.arxiv_2612_35802.CycleBound
open Classical
noncomputable section
variable {n k i j : Nat} {G : Graph n} {S A B : VSet n} {P Q : WalkList n}
    {x y u v : Fin n}

theorem aligned (hl : P.length = Q.length)
    (h : ∀ (i : Nat) x y, P[i]? = some x → Q[i]? = some y → A x → ¬ B y) :
    hits A P + hits B Q ≤ P.length := by
  induction P generalizing Q with
  | nil => have he : Q = [] := List.eq_nil_of_length_eq_zero hl.symm; simp [he,hits]
  | cons x P ih =>
    cases Q with
    | nil => simp at hl
    | cons y Q =>
      have ht := ih (Q := Q) (by simpa using hl) (fun i => h (i+1))
      have := h 0 x y rfl rfl
      by_cases ha : A x <;> by_cases hb : B y <;> simp [hits,ha,hb] at ht ⊢ <;> grind

theorem segment (hx : P[i]? = some x) (hy : P[j]? = some y) (h : i ≤ j) :
    ∃ U V W, P = U ++ V ++ W ∧ V.head? = some x ∧ V.getLast? = some y ∧
      V.length+i = j+1 := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hy
  refine ⟨P.take i,(P.drop i).take (j-i+1),P.drop i |>.drop (j-i+1),
    by rw [List.append_assoc,List.take_append_drop,List.take_append_drop],?_,?_,?_⟩
  · rw [List.drop_eq_getElem_cons hi];rfl
  · rw [List.take_succ_eq_append_getElem (by rw [List.length_drop];omega)]
    rw [List.getLast?_append];simp only [List.getElem_drop,Nat.add_sub_of_le h];rfl
  · rw [List.length_take,List.length_drop];omega

theorem outerCuts (hx : P[i]? = some x) (hy : P[j]? = some y) (h : i < j) :
    ∃ U V W, P = U ++ V ++ W ∧ U.getLast? = some x ∧ W.head? = some y ∧
      U.length = i+1 ∧ W.length+j = P.length := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hy
  refine ⟨P.take (i+1),(P.drop (i+1)).take (j-(i+1)),P.drop j,?_,?_,?_,?_,?_⟩
  · rw [List.append_assoc,show P.drop j = (P.drop (i+1)).drop (j-(i+1)) by
      rw [List.drop_drop];congr 1;omega,List.take_append_drop,List.take_append_drop]
  · rw [List.take_succ_eq_append_getElem hi,List.getLast?_append];rfl
  · rw [List.drop_eq_getElem_cons hj];rfl
  · rw [List.length_take];omega
  · rw [List.length_drop];omega

theorem noChordPair (hk : 3 ≤ k) (hf : ¬ hasCycle G S k)
    (hp : pathOn G S ((u::P) ++ [v])) (hlong : k ≤ P.length+2) (he : adj G v u)
    (hx : P[i]? = some x) (hy : P[j]? = some y)
    (hux : adj G u x) (hvy : adj G v y) :
    j+3 ≠ i+k ∧ i+k ≠ j+P.length+3 := by
  constructor
  · intro hn
    obtain ⟨U,V,W,rfl,hh,hl,hv⟩ := segment hx hy (by omega)
    have hdecomp : pathOn G S ((u::U) ++ V ++ (W++[v])) := by simpa [List.append_assoc] using hp
    have hpre := vinePrefix hdecomp (by simp)
    have hmid := kpRight hpre (by intro h;rw [h] at hh;contradiction)
    have hsub : pathOn G S (u::V) := pathPrepend hmid hh hux
      (hpre.2.2.1 _ (by simp [verts])) (by
        have hd := List.nodup_append.mp hpre.2.1
        exact fun h => hd.2.2 _ List.mem_cons_self _ h rfl)
    have hu : (u::V).getLast? = some y := by rw [List.getLast?_cons_of_ne_nil hmid.1,hl]
    have hv' : v ∉ u::V := by
      intro h
      apply (List.nodup_append.mp hdecomp.2.1).2.2 v _ v (by simp) rfl
      simp at h ⊢;grind
    have hpath := pathSnoc hsub hu (adjSym hvy) (hdecomp.2.2.1 _ (by simp [verts])) hv'
    have hlen : ((u::V) ++ [v]).length = k := by simp;omega
    exact hf ⟨_,kpClose hpath (u := u) (by simp) (by rw [List.getLast?_append];rfl) he (by omega),hlen⟩
  intro hn
  obtain ⟨U,V,W,rfl,hh,hl,hU,hW⟩ := outerCuts hy hx (by omega)
  have hp' : pathOn G S ((u::U) ++ V ++ (W++[v])) := by simpa [List.append_assoc] using hp
  have h1 := vinePrefix (vinePrefix hp' (by simp)) (by simp)
  have h2 := kpRight hp' (by simp)
  have ha : (u::U).getLast? = some y := by rw [List.getLast?_cons,hh];rfl
  have hb : (W++[v]).head? = some x := by rw [List.head?_append,hl];rfl
  have hq := kpJoin (vineReversePath h1) h2 (u := u) (by simp) hb hux (by
    intro a h h'
    exact (List.nodup_append.mp hp'.2.1).2.2 _ (List.mem_append_left _ (List.mem_reverse.mp h)) _ h' rfl)
  have hlen : ((u::U).reverse ++ (W++[v])).length = k := by simp;omega
  exact hf ⟨_,kpClose hq (by rw [List.head?_append,List.head?_reverse,ha];rfl)
    (by rw [List.getLast?_append,List.getLast?_append];rfl) hvy (by omega),hlen⟩

theorem pathChordBound (hk : 3 ≤ k) (hf : ¬ hasCycle G S k)
    (hp : pathOn G S ((u::P) ++ [v])) (he : adj G v u) (hlong : k ≤ P.length+2) :
    hits (neighbors G u) P + hits (neighbors G v) P ≤ P.length := by
  let A := P.take (k-3)
  let B := P.drop (k-3)
  have hl : A.length = k-3 := by simp [A];omega
  have hr : B.length = P.length+3-k := by simp [B];omega
  have hd : A ++ B = P := List.take_append_drop _ _
  have h : hits (neighbors G u) P + hits (neighbors G v) (B ++ A) ≤ P.length := by
    apply aligned (by simp [hl,hr];omega)
    intro i x y hx hy ha hb
    by_cases hi : i < B.length
    · rw [List.getElem?_append_left hi] at hy
      have hy' : P[A.length+i]? = some y := by
        rw [← hd,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hy]
      exact (noChordPair hk hf hp hlong he hx hy' ha hb).1 (by omega)
    rw [List.getElem?_append_right (by omega)] at hy
    have hin := (List.getElem?_eq_some_iff.mp hy).choose
    have hy' : P[i-B.length]? = some y := by
      rw [← hd,List.getElem?_append_left hin,hy]
    exact (noChordPair hk hf hp hlong he hx hy' ha hb).2 (by omega)
  rw [hitsAppend,Nat.add_comm (hits _ B),←hitsAppend,hd] at h
  exact h

theorem bondyPair (hk : 3 ≤ k) (hf : ¬hasCycle G S k)
    (hp : pathOn G S P) (hu : P.head? = some u) (hv : P.getLast? = some v)
    (he : adj G v u) (hl : k ≤ P.length) :
    degreeIn G (verts P) u + degreeIn G (verts P) v ≤ P.length := by
  have h1 := kpDegree G P u
  have h2 := kpDegree G P v
  obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp hu
  have hne : R ≠ [] := by intro h; simp [h] at hl;omega
  rw [List.getLast?_cons_of_ne_nil hne] at hv
  obtain ⟨Q,rfl⟩ := List.getLast?_eq_some_iff.mp hv
  have hq := pathChordBound hk hf (P := Q) hp he (by simp at hl;omega)
  have hnu : ¬ neighbors G u u := fun h => adjNe h rfl
  have hnv : ¬ neighbors G v v := fun h => adjNe h rfl
  have huv : neighbors G u v := adjSym he
  have hvu : neighbors G v u := he
  have hr (X : VSet n) (a : Fin n) :
      hits X (a::(Q++[v])) = hits X [a]+(hits X Q+hits X [v]) := by
    rw [←hitsAppend,←hitsAppend];rfl
  rw [hr] at h1 h2
  simp [hits,hnu,hnv,huv,hvu] at h1 h2 hq ⊢
  omega

theorem pairCap {w : Fin n → Nat} {D : Nat}
    (hp : cycleOn G S P) (hd : ∀ e, cycleGraph P e → w e.val.1 + w e.val.2 ≤ D) :
    2*(P.map w).sum ≤ P.length*D := by
  have hpath {Q : WalkList n} (hq : pathOn (cycleGraph P) (allV n) Q)
      {u v : Fin n} (ha : Q.head? = some u) (hb : Q.getLast? = some v) :
      2*(Q.map w).sum + D ≤ Q.length*D + w u + w v := by
    induction Q generalizing u with
    | nil => contradiction
    | cons a Q ih =>
      obtain rfl := Option.some.inj ha
      cases Q with
      | nil => simp at hb;subst v;simp;omega
      | cons b Q =>
        have ht := ih (kpRight (A := [a]) hq (by simp)) (u := b) rfl hb
        obtain ⟨e,he,hh⟩ := indexAdj (i := 0) hq.2.2.2 hq.2.1 rfl rfl
        have ha : w a + w b ≤ D := by have := pairVertices he;have := hd e hh;grind
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul (b::Q).length D]
        omega
  have hcy : cycleOn (cycleGraph P) (allV n) P :=
    ⟨hp.1,hp.2.1,fun _ _ => trivial,fun _ h => h⟩
  obtain ⟨h,hh⟩ := openCycle hcy
  obtain ⟨u,ha⟩ : ∃ u, P.head? = some u := ⟨_,List.head?_eq_some_head h.1⟩
  obtain ⟨v,hb⟩ : ∃ v, P.getLast? = some v := ⟨_,List.getLast?_eq_some_getLast h.1⟩
  obtain ⟨e,he,hh⟩ := hh u v ha hb
  have ha' : w u + w v ≤ D := by have := pairVertices he;have := hd e hh;grind
  have := hpath h ha hb
  omega

theorem degreeTotal (P : WalkList n) (G : Graph n) :
    2*countIn G (verts P) ≤ (P.map (degreeIn G (verts P))).sum := by
  let H := induced G (verts P)
  let F := edges H
  let X := F.map (fun e => (e.val.1,e))
  let Y := F.map (fun e => (e.val.2,e))
  let I := fun v => (edges (fun e => H e ∧ incident e v)).map (fun e => (v,e))
  have h₁ : (X ++ Y).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨mappedDistinct (edgeListNodup _) (fun _ _ _ _ he => congrArg Prod.snd he),
      mappedDistinct (edgeListNodup _) (fun _ _ _ _ he => congrArg Prod.snd he),?_⟩
    intro a ha b hb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hb
    intro h
    have he : e = g := congrArg Prod.snd h
    subst g
    exact Nat.ne_of_lt e.property (congrArg Fin.val (congrArg Prod.fst h))
  have h₂ (l : WalkList n) : (l.flatMap I).length ≤ (l.map (deg H)).sum := by
    induction l with
    | nil => simp
    | cons v l ih =>
      have hi : (I v).length ≤ deg H v := by unfold I; rw [List.length_map]; exact incidentBound H v
      rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add hi ih
  have h₃ : (X ++ Y).length ≤ (P.flatMap I).length := by
    apply lenSubset h₁
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      have h := (memEdges _).mp he
      exact List.mem_flatMap.mpr ⟨_,h.2.1,
        List.mem_map.mpr ⟨e,(memEdges _).mpr ⟨h,Or.inl rfl⟩,rfl⟩⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    have h := (memEdges _).mp he
    exact List.mem_flatMap.mpr ⟨_,h.2.2,
      List.mem_map.mpr ⟨e,(memEdges _).mpr ⟨h,Or.inr rfl⟩,rfl⟩⟩
  unfold X Y at h₃
  rw [List.length_append,List.length_map,List.length_map,←Nat.two_mul] at h₃
  exact Nat.le_trans h₃ (h₂ P)

theorem bondy (hk : 3 ≤ k) (hf : ¬ hasCycle G S k) (hp : cycleOn G S P)
    (hl : k ≤ P.length) : 4*countIn G (verts P) ≤ P.length*P.length := by
  rw [show 4 = 2*2 by rfl,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left 2 (degreeTotal P G))
  apply pairCap hp
  intro e he
  have hcy : cycleOn G (allV n) P := ⟨hp.1,hp.2.1,fun _ _ => trivial,hp.2.2.2⟩
  obtain ⟨Q,a,b,hq,hperm,ha,hb,hab⟩ := openAtEdge hcy he
  have hq' : pathOn G S Q :=
    ⟨hq.1,hq.2.1,fun _ h => hp.2.2.1 _ (hperm.mem_iff.mpr h),hq.2.2.2⟩
  have h := bondyPair hk hf hq' ha hb ⟨e,hab,hp.2.2.2 e he⟩ (by rw [←hperm.length_eq];exact hl)
  have he' : verts Q = verts P := funext fun _ => propext hperm.mem_iff.symm
  rw [he',←hperm.length_eq] at h
  rcases pairVertices hab with h'|h' <;> rw [h'.1,h'.2] <;> omega

theorem outerBound (hp : longestCycle G S P) (hx : S x) (hn : x ∉ P) :
    2*card (n := n) (fun z => z ∈ P ∧ adj G x z) ≤ P.length := by
  let w := fun v => if adj G x v then 1 else 0
  have h := pairCap (w := w) (D := 1) hp.1 (by
    intro e he
    unfold w
    split <;> split <;> try omega
    rename_i h1 h2
    have hcy : cycleOn G (allV n) P :=
      ⟨hp.1.1,hp.1.2.1,fun _ _ => trivial,hp.1.2.2.2⟩
    obtain ⟨Q,hq,hperm⟩ := insertCycle hcy hn he h1 h2
    have hq' : cycleOn G S Q := by
      refine ⟨hq.1,hq.2.1,?_,hq.2.2.2⟩
      intro z hz
      rcases List.mem_cons.mp (hperm.mem_iff.mpr hz) with rfl|h
      · exact hx
      exact hp.1.2.2.1 _ h
    have := hp.2 Q hq'
    rw [←hperm.length_eq,List.length_cons] at this
    omega)
  have hl (Q : WalkList n) : (Q.map w).sum = hits (neighbors G x) Q := by
    induction Q with
    | nil => simp [hits]
    | cons a Q ih =>
      rw [List.map_cons,List.sum_cons,ih]
      by_cases ha : adj G x a <;> simp [w,hits,neighbors,ha,Nat.add_comm]
  rw [hl,Nat.mul_one] at h
  apply Nat.le_trans _ h
  apply Nat.mul_le_mul_left
  apply lenSubset (distinctVertices _) (r := P.filter fun v => decide (neighbors G x v))
  intro v hv
  have ht := vertexMem.mp hv
  exact List.mem_filter.mpr ⟨ht.1,decide_eq_true ht.2⟩

theorem cutCap {A : VSet n} (hp : longestCycle G S P) (ha : inside A S) (hd : apart A (verts P)) :
    2*size (bipart G A (verts P)) ≤ card A * P.length := by
  by_cases hh : 0 < card A
  · obtain ⟨x,hx⟩ := cardPos hh
    have h := cutCap hp (A := without A x) (fun _ h => ha _ h.1) (fun _ h => hd _ h.1)
    rw [fklvSplit G hd hx,Nat.mul_add,←removeOneCard hx,Nat.succ_mul (card _) P.length]
    exact Nat.add_le_add h (outerBound hp (ha x hx) (hd x hx))
  have he := bipartMax G hd
  rw [show card A = 0 by omega,Nat.zero_mul] at he ⊢
  omega
termination_by card A
decreasing_by have := removeOneCard hx; omega

theorem longDensity (hk : 3 ≤ k) (hf : ¬ hasCycle G S k) (hp : longestCycle G S P)
    (hl : k ≤ P.length) :
    4*countIn G S ≤ card S * card S + (card S-P.length)*(card S-P.length) := by
  let A := diffV S (verts P)
  have hi := hp.1.2.2.1
  have hc : P.length + card A = card S := by rw [←cardList hp.1.2.1];exact stableSplit hi
  have hs : countIn G S = countIn G (verts P) + countIn G A +
      size (bipart G A (verts P)) := by rw [bipartFlip];exact stableEdgeSplit hi G
  have h1 := bondy hk hf hp.1 hl
  have h2 := cutCap hp (A := A) (fun _ h => h.1) (fun _ h => h.2)
  have h3 := stableCliques G A
  have h4 := twiceChoose (card A)
  have hm : card A ≤ card S-P.length := by omega
  have := Nat.mul_le_mul hm hm
  have he := congrArg (fun x : Nat => x*x) hc
  grind

end
end Papers.arxiv_2612_35802.CycleBound
