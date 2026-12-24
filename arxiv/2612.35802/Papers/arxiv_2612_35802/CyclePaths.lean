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

public import Papers.arxiv_2612_35802.CycleDense

@[expose] public section

/-! Paths with prescribed endpoints. -/
namespace Papers.arxiv_2612_35802.CycleBound
open Classical
noncomputable section
variable {n k : Nat} {G H : Graph n} {S T : VSet n} {P Q : WalkList n}
    {u v x y z : Fin n}

theorem spans (hi : inside (verts P) S) (hd : P.Nodup) (hl : card S ≤ P.length) :
    verts P = S := by
  funext x; apply propext
  refine ⟨hi x,fun hx => ?_⟩
  apply Classical.byContradiction
  intro hn
  have := cardStrict hi hx hn
  rw [cardList hd] at this;omega

theorem sameVerts (h : P.Perm Q) : verts P = verts Q :=
  funext fun _ => propext h.mem_iff

theorem degreeMono (hs : inside S T) (hg : ∀ e, G e → endsIn S e → H e) (x : Fin n) :
    degreeIn G S x ≤ degreeIn H T x := by
  apply cardMono
  rintro y ⟨e,he,h,ha,hb⟩
  exact ⟨e,he,hg _ h ⟨ha,hb⟩,hs _ ha,hs _ hb⟩

theorem addConnected (hc : connected G S) (_hz : ¬ S z) (hx : S x) (ha : adj G z x) :
    connected G (fun v => S v ∨ v = z) := by
  let T : VSet n := fun v => S v ∨ v = z
  obtain ⟨U,hU,hz'⟩ := componentAt G (S := T) (x := z) (.inr rfl)
  have hi := propagate hc hx (hU.2.2 z x hz' (.inl hx) ha)
    (fun i j h _ hj => hU.2.2 i j h (.inl hj))
  have he : U = T := funext fun v => propext ⟨hU.1 _,fun h =>
    h.elim (hi v) (fun h' => h'.symm ▸ hz')⟩
  rw [he] at hU
  exact hU.2.1

theorem addTwo (hc : twoConnected G S) (hz : ¬ S z) (hx : S x) (hy : S y)
    (hne : x ≠ y) (ha : adj G z x) (hb : adj G z y) :
    twoConnected G (fun v => S v ∨ v = z) := by
  let T : VSet n := fun v => S v ∨ v = z
  have ht : inside S T := fun _ h => .inl h
  refine ⟨Nat.le_trans hc.1 (cardMono ht),addConnected hc.2.1 hz hx ha,?_⟩
  rintro w (hw|hw)
  · have he : without T w = (fun v => without S w v ∨ v = z) := by
      funext v;unfold T without;grind
    change connected G (without T w)
    rw [he]
    by_cases h : x = w
    · exact addConnected (hc.2.2 w hw) (fun h => hz h.1) (x := y) ⟨hy,by grind⟩ hb
    exact addConnected (hc.2.2 w hw) (fun h => hz h.1) (x := x) ⟨hx,h⟩ ha
  subst w
  have he : without T z = S := by funext v;unfold T without;grind
  change connected G (without T z)
  rw [he];exact hc.2.1

theorem wirePath (hc : cycleOn H T P) (hz : z ∈ P)
    (ht : ∀ v, T v → v ≠ z → S v)
    (hn : ∀ v, adj H z v → v = x ∨ v = y)
    (hi : ∀ e, H e → ¬ incident e z → G e) :
    ∃ Q, pathOn G S Q ∧ Q.head? = some x ∧ Q.getLast? = some y ∧ Q.length+1 = P.length := by
  obtain ⟨Q,hq,hperm⟩ := dcRotate hc hz
  have hl := hperm.length_eq
  rw [List.length_cons] at hl
  have hh := hc.1
  obtain ⟨a,b,R,rfl⟩ : ∃ a b R, Q = a::(R++[b]) := by
    obtain ⟨a,Q,rfl⟩ := List.exists_cons_of_length_pos (l := Q) (by omega)
    obtain ⟨R,hR⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast
      (show Q ≠ [] by intro h; simp [h] at hl;omega))
    exact ⟨a,_,R,congrArg (List.cons a) hR⟩
  obtain ⟨hp,hclose⟩ := dcOpen hq
  have ha := hn _ (indexAdj (i := 0) hp.2.2.2 hp.2.1 rfl rfl)
  have hb' : (a::(R++[b])).getLast? = some b := by
    rw [List.getLast?_cons,List.getLast?_append];rfl
  have hb := hn _ (adjSym (hclose _ _ rfl (by rw [List.getLast?_cons,hb'])))
  have hnd := List.nodup_cons.mp hp.2.1
  have hne : a ≠ b := by have := (List.nodup_cons.mp hnd.2).1; simp at this;grind
  have ht' := kpRight (A := [z]) hp (by simp)
  have hpath : pathOn G S (a::(R++[b])) :=
    ⟨ht'.1,ht'.2.1,fun i h => ht _ (ht'.2.2.1 _ h) (fun h' => hnd.1 (h' ▸ h)),
      fun e he => hi e (ht'.2.2.2 e he) (fun h => hnd.1 (pathEnds he _ h))⟩
  have hc' : (a = x ∧ b = y) ∨ (b = x ∧ a = y) := by grind
  rcases hc' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,hpath,rfl,hb',hl.symm⟩
  exact ⟨_,vineReversePath hpath,by rw [List.head?_reverse,hb'],by rw [List.getLast?_reverse];rfl,
    by rw [List.length_reverse];exact hl.symm⟩

-- Attach a new vertex of degree two. In a saturated non-Hamiltonian extension
-- all old vertices would induce a clique of codimension one.
theorem oreEnds (hs : 4 ≤ card S) (hz : ¬ S z) (hx : S x) (hy : S y) (hne : x ≠ y)
    (hd : ∀ a b, S a → S b → a ≠ b → ¬ adj G a b →
      card S + 1 ≤ degreeIn G S a + degreeIn G S b) :
    ∃ P, pathOn G S P ∧ P.head? = some x ∧ P.getLast? = some y ∧ P.length = card S := by
  let T : VSet n := fun v => S v ∨ v = z
  let H : Graph n := fun e => induced G S e ∨ e ∈ edgeBetween z x ∨ e ∈ edgeBetween z y
  have hi : inside S T := fun _ h => .inl h
  have ht : card T = card S + 1 := by
    have he : without T z = S := by funext v;unfold T without;grind
    rw [←removeOneCard (X := T) (x := z) (.inr rfl),he]
  have ha : adj H z x := by
    obtain ⟨e,he⟩ := pairExists (show z ≠ x by grind)
    exact ⟨e,by simp [he],.inr (.inl (by simp [he]))⟩
  have hb : adj H z y := by
    obtain ⟨e,he⟩ := pairExists (show z ≠ y by grind)
    exact ⟨e,by simp [he],.inr (.inr (by simp [he]))⟩
  have hc : twoConnected H T := by
    obtain ⟨P,hp,hl⟩ := ore (G := G) (S := S) (by omega)
      (fun a b h h' e f => Nat.le_trans (by omega) (hd a b h h' e f))
    have hp' : cycleOn H (allV n) P :=
      ⟨hp.1,hp.2.1,fun _ _ => trivial,fun e he => .inl ⟨hp.2.2.2 _ he,
        hp.2.2.1 _ (endsCycle he).1,hp.2.2.1 _ (endsCycle he).2⟩⟩
    have hh := cycleVertexTwoConnected hp'
    rw [spans hp.2.2.1 hp.2.1 (by omega)] at hh
    exact addTwo hh hz hx hy hne ha hb
  obtain ⟨P,hp,hl⟩ : ∃ P, cycleOn H T P ∧ card T ≤ P.length := by
    apply Classical.byContradiction
    intro hn
    have hf : circBelow H T (card T) := fun P h => Nat.lt_of_not_ge (fun h' => hn ⟨P,h,h'⟩)
    obtain ⟨R,hR,hc',hf',hL⟩ := saturate hc hf
    have hcl : clique R S := by
      apply coreComplete
      intro a b h h' e
      apply Classical.byContradiction
      intro hno
      have hu (v) : degreeIn G S v ≤ degreeIn R T v :=
        degreeMono hi (fun _ g he => hR _ (.inl ⟨g,he⟩)) v
      have h1 := stableSum hc' hf' rfl hL (hi a h) (hi b h') e hno
      have h2 := hd a b h h' e (by
        intro ha
        obtain ⟨f,hf,hg⟩ := stableNeigh h h' ha
        exact hno ⟨f,hf,hR _ (.inl hg)⟩)
      have := hu a
      have := hu b
      omega
    have := saturatedCliqueBound (by omega) (Nat.le_refl _) hc' hf' hi hcl
    omega
  have hv := cardMono hp.2.2.1
  rw [cardList hp.2.1] at hv
  have hm : z ∈ P := by change verts P z;rw [spans hp.2.2.1 hp.2.1 hl];exact .inr rfl
  have hside : ∀ v, adj H z v → v = x ∨ v = y := by
    rintro v ⟨e,he,h|h|h⟩
    · have := pairVertices he;unfold induced endsIn at h;grind
    · have := pairVertices he;have := pairVertices h;grind
    · have := pairVertices he;have := pairVertices h;grind
  obtain ⟨Q,hq,hh,he,hlen⟩ := wirePath (G := G) (S := S) hp hm
    (fun _ h he => h.resolve_right he) hside (by
      rintro e (h|h|h) he
      · exact h.1
      · exact (he (pairEnds h).1).elim
      exact (he (pairEnds h).1).elim)
  exact ⟨_,hq,hh,he,by omega⟩

theorem gapDegree (hx : S x) (hy : S y) (hne : x ≠ y) (hn : ¬ adj G x y) :
    degreeIn G S x + 2 ≤ card S := by
  have hlt : degreeIn G S x < card (without S x) := by
    apply cardStrict _ ⟨hy,hne.symm⟩ (by rintro ⟨e,he,hg,_⟩;exact hn ⟨e,he,hg⟩)
    rintro v ⟨e,he,hg,hs⟩
    exact ⟨by have := pairVertices he;unfold endsIn at hs;grind,
      (adjNe (G := G) (x := x) (y := v) ⟨e,he,hg⟩).symm⟩
  have := removeOneCard hx
  omega

theorem denseSum (hs : 4 ≤ card S) (hm : missing G S ≤ card S-4)
    (hx : S x) (hy : S y) (hne : x ≠ y) :
    card S+1 ≤ degreeIn G S x + degreeIn G S y := by
  have hh := egVertexDelete G S x
  have hy' : without S x y := ⟨hy,hne.symm⟩
  have hu := egVertexDelete G (without S x) y
  have hle := degreeMono (G := G) (H := G) (S := without S x) (T := S)
    (fun _ h => h.1) (fun _ h _ => h) y
  have hl := stableCliques G (without (without S x) y)
  have ha := removeOneCard hx
  have hb := removeOneCard hy'
  have he : chooseTwo (card S) = chooseTwo (card (without (without S x) y)) +
      card (without (without S x) y) + card (without S x) := by
    rw [←ha,nextChoose,←hb,nextChoose]
  unfold missing at hm
  omega

theorem omitVertex (hs : 5 ≤ card S) (hm : missing G S ≤ card S-4)
    (hx : S x) (_hy : S y) (_hne : x ≠ y) (ha : adj G x y) :
    ∃ z, S z ∧ x ≠ z ∧ y ≠ z ∧ missing G (without S z) ≤ card (without S z)-4 := by
  have hl (z : Fin n) (hz : S z) (h : degreeIn G S z + 2 ≤ card S) :
      missing G (without S z) ≤ card (without S z)-4 := by
    have hw := removeOneCard hz
    have he := egVertexDelete G S z
    unfold missing at hm ⊢
    rw [←hw,nextChoose] at hm
    omega
  by_cases h : ∃ a b, S a ∧ S b ∧ a ≠ b ∧ ¬adj G a b
  · obtain ⟨a,b,hu,hv,hab,hn⟩ := h
    have hc : (x ≠ a ∧ y ≠ a) ∨ (x ≠ b ∧ y ≠ b) := by have := adjSym ha;grind
    rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨a,hu,h1,h2,hl _ hu (gapDegree hu hv hab hn)⟩
    exact ⟨b,hv,h1,h2,hl _ hv (gapDegree hv hu hab.symm (fun h => hn (adjSym h)))⟩
  have hc : clique G S := coreComplete fun a b h1 h2 he =>
    Classical.byContradiction (fun hh => h ⟨a,b,h1,h2,he,hh⟩)
  have := removeOneCard hx
  obtain ⟨z,⟨hz,hx'⟩,hy'⟩ := vineOther (L := without S x) (by omega) y
  refine ⟨z,hz,hx'.symm,hy'.symm,?_⟩
  have hh : chooseTwo (card (without S z)) ≤ countIn G (without S z) := by
    rw [←cliqueCount]
    exact monoSize (fun _ h' => ⟨hc _ ⟨h'.1.1,h'.2.1⟩,h'⟩)
  unfold missing;omega

theorem nearFull (hs : 5 ≤ card S) (hm : missing G S ≤ card S-4)
    (hx : S x) (hy : S y) (hne : x ≠ y) :
    ∃ P, pathOn G S P ∧ P.head? = some x ∧ P.getLast? = some y ∧ P.length+1 = card S := by
  obtain ⟨e,he⟩ := pairExists hne.symm
  have he' : e ∈ edgeBetween y x := by simp [he]
  let R : Graph n := fun f => G f ∨ f = e
  have ha : adj R x y := adjSym ⟨e,he',.inr rfl⟩
  have hle : countIn G S ≤ countIn R S := monoSize (fun _ h => ⟨.inl h.1,h.2⟩)
  have hm' : missing R S ≤ card S-4 := by unfold missing at *;omega
  obtain ⟨z,hz,hx',hy',hmz⟩ := omitVertex hs hm' hx hy hne ha
  have hu := removeOneCard hz
  have hs' : 4 ≤ card (without S z) := by omega
  obtain ⟨P,hp,hh,hl,hn⟩ := oreEnds (G := R) hs' (z := z) (fun h => h.2 rfl)
    (x := x) (y := y) ⟨hx,hx'⟩ ⟨hy,hy'⟩ hne (fun _ _ h g h' _ => denseSum hs' hmz h g h')
  have he'' := endNotAdjacent hp.2.1 (by omega) hh hl he'
  exact ⟨P,⟨hp.1,hp.2.1,fun _ h => (hp.2.2.1 _ h).1,
    fun _ h => (hp.2.2.2 _ h).resolve_right (fun h' => he'' (h' ▸ h))⟩,hh,hl,by omega⟩

end
end Papers.arxiv_2612_35802.CycleBound
