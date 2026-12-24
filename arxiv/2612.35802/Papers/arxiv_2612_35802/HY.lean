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

public import Papers.arxiv_2612_35802.Lower
public import Papers.arxiv_2612_35802.FKSS.Bound

@[expose] public section

namespace Papers.arxiv_2612_35802.HY
open Classical Papers.arxiv_2612_35802.FKSS
noncomputable section

variable {n m : Nat} {c : Coloring n} {x y z : Fin n} {M : List (Pair n)} {A : VSet n}

/-!
Haas and Young, The anti-Ramsey number of perfect matching (2012).
Edges with no disjoint copy of their color include both the blue and green
edges of their proof. This avoids needing an extremality assumption.
-/
/-- An edge with no vertex-disjoint edge of the same color. -/
def blue (c : Coloring n) (x y : Fin n) : Prop :=
  x ≠ y ∧ ∀ u v, u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    shade c (x,y) ≠ shade c (u,v)

/-- All vertices except x and y. -/
def away (x y : Fin n) : VSet n := fun z => z ≠ x ∧ z ≠ y
/-- Outside vertices whose edges to x have colors absent after x and y are removed. -/
def leak (c : Coloring n) (x y : Fin n) : VSet n :=
  fun z => away x y z ∧ shade c (x,z) ∉ colors c (endsIn (away x y))

/-- Distinct colors seen from x or y into A and absent within A. -/
def crossFresh (c : Coloring n) (A : VSet n) (x y : Fin n) :=
  ((vertices A).flatMap (fun z => [shade c (x,z),shade c (y,z)])).eraseDups.filter
    (fun a => decide (a ∉ colors c (endsIn A)))

/-- Spanning matching bound in maximum form. -/
def goal (m : Nat) := max (K m+1) (L m (2*m))

/-- The lower estimate on the combined leak and blue degrees for every ordered blue edge. -/
def tight (c : Coloring n) (m : Nat) : Prop :=
  ∀ x y, blue c x y → 2*n ≤ card (leak c x y) + card (blue c y) + 3 + min m 6

theorem blueFlip (h : blue c x y) : blue c y x := by
  refine ⟨h.1.symm,fun u v huv hu hu' hv hv' => ?_⟩
  rw [flipColor c y x]
  exact h.2 u v huv hu' hu hv' hv

theorem colorInside {u v : Fin n} (hu : A u) (hv : A v) (hne : u ≠ v) :
    shade c (u,v) ∈ colors c (endsIn A) := by
  obtain ⟨e,he⟩ := pairExists hne
  have hm : e ∈ edgeBetween u v := by simp [he]
  have h := pairVertices hm
  exact (memColors _).mpr ⟨e,by unfold endsIn; grind,(colorOf hm).symm⟩

theorem valShade (c : Coloring n) (e : Edge n) : shade c e.val = c e := by
  apply colorOf
  simp [edgeBetween,e.property]

theorem redCopy (hne : x ≠ y) (hr : ¬ blue c x y) :
    ∃ u v, u ≠ v ∧ away x y u ∧ away x y v ∧ shade c (x,y) = shade c (u,v) := by
  apply Classical.byContradiction
  exact fun hn => hr ⟨hne,fun u v huv ux uy vx vy he => hn ⟨u,v,huv,⟨ux,uy⟩,⟨vx,vy⟩,he⟩⟩

theorem cardHi {A B : VSet n} (h : ∀ v, A v → ¬ B v) : card A + card B ≤ n := by
  have ht := cardOutside A
  have hs : card B ≤ card (outside A) := lenSubset (distinctVertices B)
    (r := vertices (outside A)) (fun v hv => vertexMem.mpr (fun h' => h _ h' (vertexMem.mp hv)))
  omega

theorem cardLow {A B : VSet n} (h : ∀ v, A v → B v) : card A ≤ card B :=
  lenSubset (distinctVertices A) (r := vertices B) (fun v hv => vertexMem.mpr (h v (vertexMem.mp hv)))

theorem cardUnion {A B C : VSet n} (h : ∀ v, A v → B v ∨ C v) :
    card A ≤ card B + card C := by
  have hs := lenSubset (distinctVertices A) (r := vertices B ++ vertices C)
    (fun v hv => List.mem_append.mpr ((h v (vertexMem.mp hv)).imp vertexMem.mpr vertexMem.mpr))
  rw [List.length_append] at hs
  exact hs

theorem cardMiss {T : VSet n} (h : ∀ v, T v → v ≠ x)
    (hA : ∀ v, A v → ¬ T v) (ha : ∀ v, A v → v ≠ x) : card T + 1 + card A ≤ n := by
  have hn : (x :: vertices T).Nodup := List.nodup_cons.mpr ⟨fun hv => h _ (vertexMem.mp hv) rfl,distinctVertices T⟩
  have hs := cardHi (A := verts (x :: vertices T)) (B := A) (by
    intro v hv hv'
    rcases List.mem_cons.mp hv with h'|h'
    · exact ha _ hv' h'
    exact hA _ hv' (vertexMem.mp h'))
  rw [cardList hn,List.length_cons] at hs
  exact hs

theorem leakMiss (h : x ≠ y) (hA : ∀ v, A v → away x y v)
    (hc : ∀ v, A v → shade c (x,v) ∈ colors c (endsIn (away x y))) :
    card (leak c x y) + 2 + card A ≤ n := by
  have hn : (y :: vertices A).Nodup := List.nodup_cons.mpr
    ⟨fun hv => (hA _ (vertexMem.mp hv)).2 rfl,distinctVertices A⟩
  have hs := cardMiss (x := x) (A := verts (y :: vertices A)) (T := leak c x y)
    (fun _ hv => hv.1.1) (by
      intro v hv hv'
      rcases List.mem_cons.mp hv with rfl|h'
      · exact hv'.1.2 rfl
      exact hv'.2 (hc _ (vertexMem.mp h'))) (by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h'
      · exact h.symm
      exact (hA _ (vertexMem.mp h')).1)
  rw [cardList hn,List.length_cons] at hs
  change card (leak c x y) + 1 + (card A + 1) ≤ n at hs
  omega

theorem leakCap (c : Coloring n) (h : x ≠ y) : card (leak c x y) + 2 ≤ n := by
  have := leakMiss (A := fun _ => False) (c := c) h (fun _ hf => hf.elim) (fun _ hf => hf.elim)
  omega

theorem blueBound (ht : tight c m) (hb : blue c x y) :
    n ≤ card (blue c x) + 1 + min m 6 := by
  have := ht y x (blueFlip hb)
  have := leakCap c hb.1.symm
  omega

theorem colorBudget (c : Coloring n) (L : List Nat)
    (h : ∀ u v, u ≠ v → shade c (u,v) ∈ L) : UsesColors c ≤ L.length := by
  apply lenSubset (distinctErase _) (r := L)
  intro a ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ha)
  rw [← valShade c e]
  exact h e.val.1 e.val.2 (by have := e.property; omega)

theorem deletionLoss (hb : blue c x y) :
    UsesColors c ≤ (colors c (endsIn (away x y))).length + card (leak c x y) + card (blue c y) := by
  let T := colors c (endsIn (away x y))
  let L := T ++ (vertices (leak c x y)).map (fun z => shade c (x,z)) ++
    (vertices (blue c y)).map (fun z => shade c (y,z))
  have hB : ∀ z, blue c y z → shade c (y,z) ∈ L := fun z hz =>
    List.mem_append_right _ (List.mem_map.mpr ⟨z,vertexMem.mpr hz,rfl⟩)
  have hX : ∀ z, z ≠ x → shade c (x,z) ∈ L := by
    intro z hz
    by_cases hy : z = y
    · subst z
      rw [flipColor]
      exact hB x (blueFlip hb)
    apply List.mem_append_left
    by_cases hm : shade c (x,z) ∈ T
    · exact List.mem_append_left _ hm
    exact List.mem_append_right _ (List.mem_map.mpr ⟨z,vertexMem.mpr ⟨⟨hz,hy⟩,hm⟩,rfl⟩)
  have hG : ∀ u v, u ≠ v → u ≠ y → v ≠ y → shade c (u,v) ∈ L := by
    intro u v huv hu hv
    by_cases h : u = x
    · subst u; exact hX _ huv.symm
    by_cases h' : v = x
    · subst v; rw [flipColor]; exact hX _ huv
    exact List.mem_append_left _ (List.mem_append_left _ (colorInside ⟨h,hu⟩ ⟨h',hv⟩ huv))
  have hY : ∀ z, y ≠ z → shade c (y,z) ∈ L := by
    intro z hz
    by_cases h : blue c y z
    · exact hB _ h
    obtain ⟨u,v,huv,hu,hv,he⟩ := redCopy hz h
    rw [he]
    exact hG _ _ huv hu.1 hv.1
  have he : UsesColors c ≤ L.length := by
    apply colorBudget
    intro u v huv
    by_cases h : u = y
    · subst u; exact hY _ huv
    by_cases h' : v = y
    · subst v; rw [flipColor]; exact hY _ huv.symm
    exact hG _ _ huv h h'
  simp only [L,T,List.length_append,List.length_map] at he
  exact he

theorem skipFresh (x : Fin n) (v : Fin (n-1)) : skip x v ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  unfold skip at hv
  split at hv <;> simp at hv <;> omega

theorem skipInject (x : Fin n) {u v : Fin (n-1)} (h : skip x u = skip x v) : u = v := by
  have := skipLt x u v
  have := skipLt x v u
  omega

theorem deleteMap (h : x ≠ y) :
    ∃ f : Fin (n-1-1) → Fin n, (∀ u v, f u = f v → u = v) ∧
      (∀ u, away x y (f u)) ∧ ∀ z, away x y z → ∃ u, f u = z := by
  obtain ⟨w,hw⟩ := skipOnto h.symm
  refine ⟨skip x ∘ skip w,fun _ _ he => skipInject w (skipInject x he),?_,?_⟩
  · intro u
    exact ⟨skipFresh _ _,fun he => skipFresh w u (skipInject x (he.trans hw.symm))⟩
  intro z hz
  obtain ⟨v,hv⟩ := skipOnto hz.1
  obtain ⟨u,hu⟩ := skipOnto (v := w) (x := v) (fun he => hz.2 (hv.symm.trans ((congrArg (skip x) he).trans hw)))
  exact ⟨u,(congrArg (skip x) hu).trans hv⟩

theorem pairEndNe {i : Pair n} (hd : (supp M).Nodup) (hi : i ∈ M) : i.1 ≠ i.2 :=
  fun h => Bool.noConfusion (uniqueTip hd hi hi (a := true) (b := false) h).2

theorem pullMatch {k : Nat} (hb : blue c x y)
    (ha : avoids c (matching (m+1))) (f : Fin k → Fin n)
    (hi : ∀ u v, f u = f v → u = v) (hf : ∀ u, away x y (f u))
    (ho : ∀ z, away x y z → ∃ u, f u = z) :
    (colors c (endsIn (away x y))).length ≤ antiRamsey k (matching m) := by
  let F : Pair k → Pair n := fun i => (f i.1, f i.2)
  let d : Coloring k := fun e => shade c (F e.val)
  have hshade : ∀ u v, u ≠ v → shade d (u,v) = shade c (f u, f v) := by
    intro u v h
    obtain ⟨e,he⟩ := pairExists h
    have hm : e ∈ edgeBetween u v := by simp [he]
    rw [colorOf hm]
    rcases pairVertices hm with h|h <;> simp [d,F,h.1,h.2,flipColor c (f v) (f u)]
  have hcount : (colors c (endsIn (away x y))).length ≤ UsesColors d := by
    apply lenSubset (distinctErase _) (r := ((completeEdges k).map d).eraseDups)
    intro a ha
    obtain ⟨e,he,rfl⟩ := (memColors _).mp ha
    obtain ⟨u,hu⟩ := ho _ he.1
    obtain ⟨v,hv⟩ := ho _ he.2
    have hn : u ≠ v := by
      intro h
      have ht : e.val.1 = e.val.2 := hu.symm.trans ((congrArg f h).trans hv)
      have := e.property
      omega
    obtain ⟨g,hg⟩ := pairExists hn
    have hm : g ∈ edgeBetween u v := by simp [hg]
    refine List.mem_eraseDups.mpr (List.mem_map.mpr ⟨g,allEdges _,?_⟩)
    rw [← colorOf (c := d) hm,hshade u v hn,hu,hv]
    exact valShade c e
  apply Nat.le_trans hcount
  apply arWitness
  intro hd
  obtain ⟨M,hM,hp⟩ := copyEquiv.mp hd
  have hs : supp (M.map F) = (supp M).map f := by
    simp [supp,List.flatMap_map,List.map_flatMap,F,ends]
  have hn := mappedDistinct (f := f) hp.1 (fun _ _ _ _ => hi _ _)
  have hv : ∀ z ∈ supp (M.map F), away x y z := by
    intro z hz
    rw [hs] at hz
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    exact hf u
  have he : (M.map F).map (shade c) = M.map (shade d) := by
    rw [List.map_map]
    exact List.map_congr_left fun i hi' => (hshade _ _ (pairEndNe hp.1 hi')).symm
  apply ha
  apply copyEquiv.mpr
  refine ⟨(x,y)::M.map F,by simp [hM],?_,?_⟩
  · change (x :: y :: supp (M.map F)).Nodup
    exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim hb.1 (fun h => (hv x h).1 rfl),
      List.nodup_cons.mpr ⟨fun h => (hv y h).2 rfl,hs.symm ▸ hn⟩⟩
  · simp only [List.map_cons,he]
    refine List.nodup_cons.mpr ⟨?_,hp.2⟩
    intro h
    obtain ⟨i,hi',he'⟩ := List.mem_map.mp h
    have hl := pairEndNe hp.1 hi'
    exact hb.2 _ _ (fun h => hl (hi _ _ h)) (hf i.1).1 (hf i.1).2 (hf i.2).1 (hf i.2).2
      (he'.symm.trans (hshade _ _ hl))

theorem goalStep (hm : 3 ≤ m) :
    goal m + 2 * (2 * (m+1)) ≤ goal (m+1) + min (m+1) 6 + 4 := by
  by_cases h : m ≤ 6
  · have : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  have hl : L m (2*m) ≤ K m + 1 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ m by omega)
    unfold K L
    rw [show 2*(7+t)-3 = 11 + 2*t by omega,show 7+t-1 = 6+t by omega,
      show 7+t-2 = 5+t by omega]
    apply Nat.sub_le_iff_le_add.mpr
    have := twiceChoose (6+t)
    have := twiceChoose (11+2*t)
    have : 0 ≤ t*t := Nat.zero_le _
    grind
  unfold goal
  rw [Nat.max_eq_left hl]
  have ht : K m + 1 + 2 * (2 * (m+1)) ≤ (K (m+1)+1) + min (m+1) 6 + 4 := by
    unfold K
    rw [show 2*(m+1)-3 = 2*m-3+1+1 by omega,nextChoose,nextChoose]
    omega
  omega

theorem tightOf (hn : n = 2*(m+1)) (hm : 3 ≤ m)
    (hi : antiRamsey (2*m) (matching m) ≤ goal m)
    (ha : avoids c (matching (m+1))) (hbig : goal (m+1) < UsesColors c) :
    tight c (m+1) := by
  intro x y hb
  obtain ⟨f,h1,h2,h3⟩ := deleteMap hb.1
  have hcount := pullMatch hb ha f h1 h2 h3
  rw [show n-1-1 = 2*m by omega] at hcount
  have := goalStep hm
  have := deletionLoss hb
  omega

/-- A list of disjoint blue edges. -/
def valid (c : Coloring n) (M : List (Pair n)) :=
  (supp M).Nodup ∧ ∀ i ∈ M, blue c i.1 i.2

/-- A maximum-cardinality matching consisting of blue edges. -/
structure MaxBlue (c : Coloring n) (M : List (Pair n)) : Prop where
  ok : valid c M
  best : ∀ L, valid c L → L.length ≤ M.length

theorem validCard (h : valid c M) : 2*M.length + card (free M) = n := by
  have := cardOutside (verts (supp M))
  rw [cardList h.1,flatLength] at this
  exact this

theorem takeMax (c : Coloring n) : ∃ M, MaxBlue c M := by
  have more : ∀ d, ∀ L : List (Pair n), valid c L → n ≤ L.length + d → ∃ M, MaxBlue c M := by
    intro d
    induction d with
    | zero =>
      intro L hl h
      refine ⟨L,hl,fun T ht => ?_⟩
      have := validCard ht
      omega
    | succ d ih =>
      intro L hl h
      by_cases hk : ∃ T, valid c T ∧ L.length < T.length
      · obtain ⟨T,ht,hlt⟩ := hk
        exact ih T ht (by omega)
      refine ⟨L,hl,fun T ht => ?_⟩
      exact Nat.le_of_not_lt (fun hlt => hk ⟨T,ht,hlt⟩)
  exact more n [] (by simp [valid,supp]) (by simp)

theorem validExtend {N : List (Pair n)} (hm : valid c M) (hn : proper c N)
    (hf : ∀ v ∈ supp N, free M v) : proper c (N ++ M) := by
  have hcross : ∀ i ∈ M, ∀ v ∈ supp N, v ≠ i.1 ∧ v ≠ i.2 := by
    intro i hi v hv
    exact ⟨fun h => hf _ hv (h.symm ▸ atTip hi true),fun h => hf _ hv (h.symm ▸ atTip hi false)⟩
  have hnod : (M.map (shade c)).Nodup := by
    apply mappedDistinct (uniquePairs hm.1)
    intro i hi j hj he
    apply Classical.byContradiction
    intro hne
    have ht : ∀ a b, tip j a ≠ tip i b := fun a b h => hne (uniqueTip hm.1 hi hj h.symm).1
    exact (hm.2 _ hi).2 _ _ (pairEndNe hm.1 hj) (ht true true) (ht true false)
      (ht false true) (ht false false) he
  refine ⟨?_,?_⟩
  · rw [supp,List.flatMap_append]
    exact List.nodup_append.mpr ⟨hn.1,hm.1,fun a ha b hb h => hf _ ha (h.symm ▸ hb)⟩
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨hn.2,hnod,?_⟩
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  have hu := hcross i hi _ (atTip hj true)
  have hv := hcross i hi _ (atTip hj false)
  exact (hm.2 _ hi).2 _ _ (pairEndNe hn.1 hj) hu.1 hu.2 hv.1 hv.2 hab.symm

theorem fourLeft (hm : valid c M) (hn : n = 2*m) (ha : avoids c (matching m)) :
    4 ≤ card (free M) := by
  have hc := validCard hm
  apply Nat.le_of_not_gt
  intro ht
  by_cases he : M.length = m
  · apply ha
    exact copyEquiv.mpr ⟨[] ++ M,he,validExtend hm (N := []) (by simp [proper,supp]) (by simp [supp])⟩
  have hs : (vertices (free M)).length = 2 := show card (free M) = 2 by omega
  have hd := distinctVertices (free M)
  generalize hV : vertices (free M) = V at hs hd
  obtain ⟨u,v,rfl⟩ : ∃ u v, V = [u,v] := by
    cases V with
    | nil => simp at hs
    | cons u t =>
      have hh : t.length = 1 := by simp at hs; omega
      obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp hh
      exact ⟨_,_,rfl⟩
  apply ha
  refine copyEquiv.mpr ⟨[(u,v)] ++ M,by simp only [List.length_append,List.length_cons,List.length_nil]; omega,
    validExtend hm (N := [(u,v)]) ⟨hd,by simp⟩ ?_⟩
  intro w hw
  exact vertexMem.mp (hV.symm ▸ hw)

theorem MaxBlue.noFree (h : MaxBlue c M) (hx : free M x) (hy : free M y) :
    ¬ blue c x y := by
  intro hb
  have hm : valid c ((x,y)::M) :=
    ⟨List.nodup_cons.mpr ⟨fun hv => (List.mem_cons.mp hv).elim hb.1 hx,
      List.nodup_cons.mpr ⟨hy,h.ok.1⟩⟩,List.forall_mem_cons.mpr ⟨hb,h.ok.2⟩⟩
  have := h.best _ hm
  simp at this
  omega

theorem peelBlue {i : Pair n} (h : valid c M) (hi : i ∈ M) :
    valid c (M.erase i) ∧ free (M.erase i) i.1 ∧ free (M.erase i) i.2 ∧
      (∀ v, free M v → free (M.erase i) v) := by
  have hs : (supp (i :: M.erase i)).Nodup := ((List.perm_cons_erase hi).flatMap_right ends).nodup_iff.mp h.1
  change (i.1 :: i.2 :: supp (M.erase i)).Nodup at hs
  obtain ⟨hx,hs⟩ := List.nodup_cons.mp hs
  obtain ⟨hy,hd⟩ := List.nodup_cons.mp hs
  refine ⟨⟨hd,fun j hj => h.2 _ (List.erase_subset hj)⟩,fun hv => hx (List.mem_cons_of_mem _ hv),
    hy,fun v hv hm => hv ?_⟩
  exact (subSupp (List.erase_sublist (a := i) (l := M))).subset hm

theorem MaxBlue.block {i : Pair n} (h : MaxBlue c M) (hi : i ∈ M)
    (hx : free M x) (hy : free M y) (hne : x ≠ y)
    (hx' : blue c x i.1) (hy' : blue c y i.2) : False := by
  obtain ⟨hb,h1,h2,hf⟩ := peelBlue h.ok hi
  have ht := pairEndNe h.ok.1 hi
  have hu : x ≠ i.2 := fun he => hx (he.symm ▸ atTip hi false)
  have hv : y ≠ i.1 := fun he => hy (he.symm ▸ atTip hi true)
  let T := (x,i.1) :: (y,i.2) :: M.erase i
  have hh : valid c T := by
    refine ⟨?_,List.forall_mem_cons.mpr ⟨hx',List.forall_mem_cons.mpr ⟨hy',hb.2⟩⟩⟩
    change (x :: i.1 :: y :: i.2 :: supp (M.erase i)).Nodup
    have hm := hb.1
    have hfx := hf _ hx
    have hfy := hf _ hy
    have hx1 := hx'.1
    have hy2 := hy'.1
    unfold free at *
    simp only [List.nodup_cons,List.mem_cons]
    grind
  have := h.best _ hh
  simp only [T,List.length_cons,List.length_erase_of_mem hi] at this
  omega

theorem MaxBlue.pairBound (h : MaxBlue c M) (hx : free M x) (hy : free M y)
    (hne : x ≠ y) : card (blue c x) + card (blue c y) ≤ 2*M.length := by
  have hm : ∀ z, blue c y z → ∃ i ∈ M, ∃ a, z = tip i a := by
    intro z hz
    exact memSupp.mp (Classical.byContradiction (fun hfree => h.noFree hy hfree hz))
  let f : Fin n → Fin n := fun z =>
    if hz : blue c y z then tip (hm z hz).choose (!(hm z hz).choose_spec.2.choose) else z
  have hf : ∀ z, blue c y z → ∃ i ∈ M, ∃ a, z = tip i a ∧ f z = tip i (!a) := by
    intro z hz
    exact ⟨_,(hm z hz).choose_spec.1,_,(hm z hz).choose_spec.2.choose_spec,by simp [f,hz]⟩
  have hnd : ((vertices (blue c y)).map f).Nodup := by
    apply mappedDistinct (distinctVertices _)
    intro u hu v hv he
    obtain ⟨i,hi,a,rfl,h1⟩ := hf u (vertexMem.mp hu)
    obtain ⟨j,hj,b,rfl,h2⟩ := hf v (vertexMem.mp hv)
    have hh := uniqueTip h.ok.1 hi hj (h1.symm.trans (he.trans h2))
    simp at hh
    rw [hh.1,hh.2]
  have hd : (vertices (blue c x) ++ (vertices (blue c y)).map f).Nodup := by
    refine List.nodup_append.mpr ⟨distinctVertices _,hnd,?_⟩
    intro u hu v hv he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi,a,rfl,hf'⟩ := hf w (vertexMem.mp hw)
    rw [he,hf'] at hu
    cases a
    · exact h.block hi hx hy hne (vertexMem.mp hu) (vertexMem.mp hw)
    · exact h.block hi hy hx hne.symm (vertexMem.mp hw) (vertexMem.mp hu)
  have hl := lenSubset hd (r := supp M) (by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact Classical.byContradiction (fun hfree => h.noFree hx hfree (vertexMem.mp hz))
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,hi,a,_,h'⟩ := hf w (vertexMem.mp hw)
    rw [h']
    exact atTip hi _)
  rw [List.length_append,List.length_map,flatLength] at hl
  exact hl

/-- Unmatched vertices with no incident blue edge. -/
def dead (c : Coloring n) (M : List (Pair n)) : VSet n :=
  fun z => free M z ∧ ∀ w, ¬blue c z w

theorem deadBound (h : MaxBlue c M) (hn : n = 2*m) (ht : tight c m)
    (ha : avoids c (matching m)) :
    card (free M) ≤ card (dead c M) + 1 := by
  let B : VSet n := fun z => free M z ∧ ∃ w, blue c z w
  have hb : ∀ x y, B x → B y → x = y := by
    rintro x y ⟨hx,u,hux⟩ ⟨hy,v,hvy⟩
    apply Classical.byContradiction
    intro hne
    have := h.pairBound hx hy hne
    have := validCard h.ok
    have := fourLeft h.ok hn ha
    have := blueBound ht hux
    have := blueBound ht hvy
    omega
  have hl : card B ≤ 1 := by
    by_cases hB : ∃ x, B x
    · obtain ⟨x,hx⟩ := hB
      exact lenSubset (distinctVertices B) (r := [x])
        (fun y hy => List.mem_singleton.mpr (hb _ _ (vertexMem.mp hy) hx))
    · have hs : vertices B = [] := List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => hB ⟨x,vertexMem.mp hx⟩)
      change (vertices B).length ≤ 1
      simp [hs]
  have he := cardUnion (A := free M) (B := dead c M) (C := B) (by
    intro v hv
    by_cases hu : ∃ w, blue c v w
    · exact Or.inr ⟨hv,hu⟩
    exact Or.inl ⟨hv,fun w hw => hu ⟨w,hw⟩⟩)
  omega

theorem deadMiss (M : List (Pair n)) (hb : blue c x y) :
    card (blue c x) + 1 + card (dead c M) ≤ n :=
  cardMiss (x := x) (fun _ hv => hv.1.symm)
    (fun _ hv h => hv.2 x (blueFlip h)) (fun _ hv h => hv.2 y (h.symm ▸ hb))

theorem deadSize (h : MaxBlue c M) (hn : n = 2*m) (ht : tight c m)
    (ha : avoids c (matching m)) (hb : blue c x y) :
    card (free M) = 4 ∨ card (free M) = 6 := by
  have := validCard h.ok
  have := fourLeft h.ok hn ha
  have := deadBound h hn ht ha
  have := deadMiss M hb
  have := blueBound ht hb
  omega

theorem deadNotFive (ht : tight c m) (hn : n = 2*m) (hb : blue c x y) :
    card (dead c M) < 5 := by
  apply Nat.lt_of_not_ge
  intro hh
  have h3 : 3 ≤ card (blue c x) := by
    have := deadMiss M hb
    have := blueBound ht hb
    omega
  have three : ∃ a b d, blue c x a ∧ blue c x b ∧ blue c x d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
    have hd := distinctVertices (blue c x)
    change 3 ≤ (vertices (blue c x)).length at h3
    generalize he : vertices (blue c x) = V at hd h3
    cases V with
    | nil => simp at h3
    | cons a T =>
      cases T with
      | nil => simp at h3
      | cons b U =>
        cases U with
        | nil => simp at h3
        | cons d W =>
          refine ⟨a,b,d,vertexMem.mp (by simp [he]),vertexMem.mp (by simp [he]),
            vertexMem.mp (by simp [he]),?_⟩
          simp at hd
          grind
  obtain ⟨a,b,d,ha,hb',hd,hab,had,hbd⟩ := three
  let D := dead c M
  let S : Fin n → VSet n := fun t z =>
    D z ∧ shade c (x,z) ∈ colors c (endsIn (away x t))
  have hs : ∀ t, blue c x t → card (S t) ≤ 1 := by
    intro t h
    have hsub : ∀ z, S t z → away x t z := by
      intro z hz
      exact ⟨fun he => hz.1.2 _ (he.symm ▸ h),fun he => hz.1.2 _ (he.symm ▸ blueFlip h)⟩
    have := leakMiss (c := c) h.1 hsub (fun _ hz => hz.2)
    have := ht x t h
    have := deadMiss M (blueFlip h)
    omega
  let T : VSet n := fun z => S b z ∨ S d z
  have hc : ∀ z, D z → S a z ∨ T z := by
    intro z hz
    obtain ⟨u,v,huv,hu,hv,he⟩ := redCopy (x := x) (y := z)
      (fun h => hz.2 _ (h ▸ hb)) (fun h => hz.2 x (blueFlip h))
    have H : ∀ t, u ≠ t → v ≠ t → S t z := by
      intro t hut hvt
      refine ⟨hz,?_⟩
      rw [he]
      exact colorInside ⟨hu.1,hut⟩ ⟨hv.1,hvt⟩ huv
    unfold T
    grind
  have := cardUnion hc
  have := cardUnion (A := T) (B := S b) (C := S d) (fun _ h => h)
  have := hs a ha
  have := hs b hb'
  have := hs d hd
  unfold D at *
  omega

theorem someBlue (hm : 4 ≤ m) (hn : n = 2*m) (hc : goal m < UsesColors c) :
    ∃ x y, blue c x y := by
  apply Classical.byContradiction
  intro h
  obtain ⟨R,hr,_⟩ := extendRainbow (c := c) (G := fun _ => False) (rainbowOf (by simp))
  let J : Graph n := fun e => ¬ R e
  have he : chooseTwo n = UsesColors c + size J := by
    rw [← completeCount,← repSize hr]
    exact splitSize _ _ _ (by unfold complete J;grind) (fun _ h h' => h' h)
  have hsub : UsesColors c ≤ size J := by
    rw [← paletteSize,size,← List.length_map (f := c)]
    apply lenSubset (distinctErase _)
    intro i hi
    obtain ⟨e,_,rfl⟩ := (memColors _).mp hi
    obtain ⟨f,hf,hcol⟩ := hr.2 e
    have hne : f.val.1 ≠ f.val.2 := by have := f.property; omega
    obtain ⟨u,v,huv,hu,_,heq⟩ := redCopy (c := c) hne (fun h' => h ⟨_,_,h'⟩)
    obtain ⟨g,hg⟩ := pairExists huv
    have hmem : g ∈ edgeBetween u v := by simp [hg]
    have he' : c f = c g := (valShade c f).symm.trans (heq.trans (colorOf hmem))
    have hj : J g := by
      intro hg'
      have hh := repInject hr.1 hf hg' he'
      subst g
      have := pairVertices hmem
      unfold away at hu
      grind
    exact List.mem_map.mpr ⟨g,(memEdges _).mpr hj,he'.symm.trans hcol⟩
  have hgap : chooseTwo (2*m) < 2*(goal m+1) := by
    by_cases h4 : m = 4
    · subst m; decide
    have hm' : 5 ≤ m := by omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm'
    have hl : K (5+t) + 1 ≤ goal (5+t) := Nat.le_max_left _ _
    unfold K at hl
    rw [show 2*(5+t)-3 = 7+2*t by omega] at hl
    have := twiceChoose (7+2*t)
    have := twiceChoose (2*(5+t))
    have := Nat.zero_le (t*t)
    grind
  rw [← hn] at hgap
  omega

-- With equal colors on opposite edges, a single star covers the palette of A.
theorem hyFourPalette (ha : card A = 4)
    (hop : ∀ u v w z, A u → A v → A w → A z → [u,v,w,z].Nodup →
      shade c (u,v) = shade c (w,z)) {u : Fin n} (hu : A u) :
    ∃ p q r, A p ∧ A q ∧ A r ∧ [u,p,q,r].Nodup ∧
      ∀ i ∈ colors c (endsIn A), i ∈ [shade c (u,p),shade c (u,q),shade c (u,r)] := by
  have he (i : Nat) (hi : i ∈ colors c (endsIn A)) :
      ∃ w, A w ∧ w ≠ u ∧ shade c (u,w) = i := by
    obtain ⟨e,⟨hx,hy⟩,rfl⟩ := (memColors _).mp hi
    have hn : e.val.1 ≠ e.val.2 := by have := e.property; omega
    have hcol : shade c (e.val.1,e.val.2) = c e := valShade c e
    by_cases h : u = e.val.1
    · subst u
      exact ⟨_,hy,Ne.symm hn,hcol⟩
    by_cases h' : u = e.val.2
    · subst u
      exact ⟨_,hx,hn,(flipColor ..).trans hcol⟩
    obtain ⟨w,hw,hne⟩ : ∃ w, A w ∧ w ∉ [u,e.val.1,e.val.2] := by
      apply Classical.byContradiction
      intro hn
      have hb : card A ≤ 3 := lenSubset (distinctVertices A) (r := [u,e.val.1,e.val.2])
        (fun w hw => Classical.byContradiction fun h => hn ⟨w,vertexMem.mp hw,h⟩)
      omega
    simp at hne
    exact ⟨w,hw,hne.1,(hop u w _ _ hu hw hx hy (by simp;grind)).trans hcol⟩
  have hd : (u :: vertices (without A u)).Nodup := by simp [without,distinctVertices]
  have hl : (u :: vertices (without A u)).length = card A :=
    lenAgree hd (distinctVertices _) (by intro v; simp [without];grind)
  have hmem (v : Fin n) : v ∈ vertices (without A u) ↔ A v ∧ v ≠ u := vertexMem
  generalize vertices (without A u) = L at hd hl hmem
  match L with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [ha] at hl
  | [p,q,r] =>
    refine ⟨p,q,r,((hmem p).mp (by simp)).1,((hmem q).mp (by simp)).1,
      ((hmem r).mp (by simp)).1,hd,?_⟩
    intro i hi
    obtain ⟨w,hw,hne,rfl⟩ := he i hi
    have := (hmem w).mpr ⟨hw,hne⟩
    simp at this
    rcases this with rfl|rfl|rfl <;> simp

theorem hyFreshSubset {L : List Nat}
    (h : ∀ v, A v → ∀ i ∈ [shade c (x,v),shade c (y,v)],
      i ∉ colors c (endsIn A) → i ∈ L) : (crossFresh c A x y).length ≤ L.length := by
  apply lenSubset (List.Nodup.sublist List.filter_sublist (distinctErase _))
  intro i hi
  obtain ⟨hi,hn⟩ := List.mem_filter.mp hi
  obtain ⟨v,hv,h'⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hi)
  exact h v (vertexMem.mp hv) i h' (of_decide_eq_true hn)

theorem hyTwoPalette {L : List Nat} {a b d : Nat}
    (hd : L.Nodup) (hs : ∀ i ∈ L, i ∈ [a,b,d]) (hn : ¬ [a,b,d].Nodup) : L.length ≤ 2 := by
  by_cases h : a = b ∨ a = d
  · exact lenSubset hd (r := [b,d]) (by intro i hi; have := hs i hi; simp at this ⊢; grind)
  exact lenSubset hd (r := [a,d]) (by intro i hi; have := hs i hi; simp at this hn ⊢; grind)

theorem fourBound {c : Coloring n} {A : VSet n} {x y : Fin n}
    (ha : card A = 4)
    (hop : ∀ u v w z, A u → A v → A w → A z → [u,v,w,z].Nodup →
      shade c (u,v) = shade c (w,z))
    (hno : ∀ u v, A u → A v → u ≠ v →
      ¬ [shade c (x,u),shade c (y,v),shade c (u,v)].Nodup) :
    ((colors c (endsIn A)).length ≤ 3 ∧ (crossFresh c A x y).length ≤ 1) ∨
      ((colors c (endsIn A)).length ≤ 2 ∧ (crossFresh c A x y).length ≤ 2) ∨
      (∀ u, A u → shade c (x,u) ∈ colors c (endsIn A)) ∨
      (∀ u, A u → shade c (y,u) ∈ colors c (endsIn A)) := by
  let L := colors c (endsIn A)
  have hd : L.Nodup := distinctErase _
  by_cases hX : ∀ u, A u → shade c (x,u) ∈ L
  · exact .inr (.inr (.inl hX))
  by_cases hY : ∀ u, A u → shade c (y,u) ∈ L
  · exact .inr (.inr (.inr hY))
  obtain ⟨p,hp,hxp⟩ : ∃ p, A p ∧ shade c (x,p) ∉ L :=
    Classical.byContradiction fun h => hX fun p hp =>
      Classical.byContradiction fun h' => h ⟨p,hp,h'⟩
  obtain ⟨q,hq,hyq⟩ : ∃ q, A q ∧ shade c (y,q) ∉ L :=
    Classical.byContradiction fun h => hY fun q hq =>
      Classical.byContradiction fun h' => h ⟨q,hq,h'⟩
  have hdiff (u v : Fin n) (hu : A u) (hv : A v) (hne : u ≠ v)
      (hx : shade c (x,u) ∉ L) (hy : shade c (y,v) ∉ L) :
      shade c (x,u) = shade c (y,v) := by
    have hh : shade c (u,v) ∈ L := colorInside hu hv hne
    have := hno u v hu hv hne
    simp at this
    grind
  -- New colors on different vertices must agree. The only remaining obstruction
  -- is a vertex u at which both new colors occur and are distinct.
  by_cases hsame : ∀ u, A u → shade c (x,u) ∉ L → shade c (y,u) ∉ L →
      shade c (x,u) = shade c (y,u)
  · have he (u v : Fin n) (hu : A u) (hv : A v) (hx : shade c (x,u) ∉ L)
        (hy : shade c (y,v) ∉ L) : shade c (x,u) = shade c (y,v) := by
      by_cases h : u = v
      · subst v; exact hsame u hu hx hy
      exact hdiff u v hu hv h hx hy
    obtain ⟨a,b,d,_,_,_,_,hsub⟩ := hyFourPalette ha hop hp
    left
    refine ⟨lenSubset hd hsub,?_⟩
    apply hyFreshSubset (L := [shade c (x,p)])
    intro v hv i hi hn
    rcases List.mem_cons.mp hi with h|h
    · subst i
      exact List.mem_singleton.mpr ((he v q hv hq hn hyq).trans (he p q hp hq hxp hyq).symm)
    rw [List.mem_singleton.mp h] at hn ⊢
    exact List.mem_singleton.mpr (he p v hp hv hxp hn).symm
  obtain ⟨u,hu,hx,hy,hne⟩ : ∃ u, A u ∧ shade c (x,u) ∉ L ∧ shade c (y,u) ∉ L ∧
      shade c (x,u) ≠ shade c (y,u) :=
    Classical.byContradiction fun h => hsame fun u hu hx hy =>
      Classical.byContradiction fun h' => h ⟨u,hu,hx,hy,h'⟩
  right;left
  constructor
  · obtain ⟨a,b,d,hA,hB,hD,hnd,hsub⟩ := hyFourPalette ha hop hu
    apply hyTwoPalette hd hsub
    intro hdup
    simp at hnd
    have ha' : shade c (u,a) ∈ L := colorInside hu hA hnd.1.1
    have hb' : shade c (u,b) ∈ L := colorInside hu hB hnd.1.2.1
    have hd' : shade c (u,d) ∈ L := colorInside hu hD hnd.1.2.2
    -- If all three internal colors differ, these three constraints are incompatible.
    have h1 := hno a u hA hu (Ne.symm hnd.1.1)
    have h2 := hno u b hu hB hnd.1.2.1
    have h3 := hno a b hA hB hnd.2.1.1
    rw [flipColor c a u] at h1
    rw [hop a b u d hA hB hu hD (by simp; grind)] at h3
    simp at h1 h2 h3 hdup
    grind
  apply hyFreshSubset (L := [shade c (x,u),shade c (y,u)])
  intro v hv i hi hn
  by_cases h : u = v
  · subst v; exact hi
  rcases List.mem_cons.mp hi with he|he
  · subst i
    exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (hdiff v u hv hu (Ne.symm h) hn hy)))
  rw [List.mem_singleton.mp he] at hn ⊢
  exact List.mem_cons.mpr (.inl (hdiff u v hu hv h hx hn).symm)

-- For a fixed edge e, the remaining four vertices have three possible
-- perfect matchings. At most one can lie in a representative graph, since
-- its two colors must include the color of e. If e is itself representative,
-- none can occur. This Boolean test detects either violation.
/-- Test the forbidden completions of a fixed edge by disjoint pairs on the other four
vertices. -/
def sixLocal (e a b c d f g : Bool) : Bool :=
  let p := a && b
  let q := c && d
  let r := f && g
  ((e && (p || q || r)) || (p && (q || r)) || (q && r))

-- Check all 2^15 edge sets of K₆ by kernel reduction.
theorem sixCheck :
    ∀ e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool,
    (sixLocal e01 e23 e45 e24 e35 e25 e34 ||
      sixLocal e02 e13 e45 e14 e35 e15 e34 ||
      sixLocal e03 e12 e45 e14 e25 e15 e24 ||
      sixLocal e04 e12 e35 e13 e25 e15 e23 ||
      sixLocal e05 e12 e34 e13 e24 e14 e23 ||
      sixLocal e12 e03 e45 e04 e35 e05 e34 ||
      sixLocal e13 e02 e45 e04 e25 e05 e24 ||
      sixLocal e14 e02 e35 e03 e25 e05 e23 ||
      sixLocal e15 e02 e34 e03 e24 e04 e23 ||
      sixLocal e23 e01 e45 e04 e15 e05 e14 ||
      sixLocal e24 e01 e35 e03 e15 e05 e13 ||
      sixLocal e25 e01 e34 e03 e14 e04 e13 ||
      sixLocal e34 e01 e25 e02 e15 e05 e12 ||
      sixLocal e35 e01 e24 e02 e14 e04 e12 ||
      sixLocal e45 e01 e23 e02 e13 e03 e12) = false →
    e45.toNat + e35.toNat + e34.toNat + e25.toNat + e24.toNat +
      e23.toNat + e15.toNat + e14.toNat + e13.toNat + e12.toNat +
      e05.toNat + e04.toNat + e03.toNat + e02.toNat + e01.toNat ≤ 6 := by
  decide +kernel

theorem sixPair {G : Graph 6} {c : Coloring 6} (hr : rep c G)
    (ha : avoids c (matching 3)) {e f g : Edge 6}
    (hd : (supp [e.val,f.val,g.val]).Nodup) (hf : G f) (hg : G g) :
    ¬ G e ∧ (c e = c f ∨ c e = c g) := by
  have hne := uniquePairs hd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hne
  have hfg : c f ≠ c g := fun h => hne.2.1 (congrArg Subtype.val (repInject hr.1 hf hg h))
  have hshade (a : Edge 6) : shade c a.val = c a :=
    colorOf (by simp [edgeBetween,a.property])
  have he : c e = c f ∨ c e = c g := by
    apply Classical.byContradiction
    intro h
    apply ha
    apply copyEquiv.mpr
    exact ⟨[e.val,f.val,g.val],rfl,hd,by simp [hshade,hfg,not_or.mp h |>.1,not_or.mp h |>.2]⟩
  refine ⟨fun h => ?_,he⟩
  rcases he with he|he
  · exact hne.1.1 (congrArg Subtype.val (repInject hr.1 h hf he))
  exact hne.1.2 (congrArg Subtype.val (repInject hr.1 h hg he))

theorem sixLocalBound {G : Graph 6} {c : Coloring 6} (hr : rep c G)
    (ha : avoids c (matching 3)) (e a b u v f g : Edge 6)
    (hp : (supp [e.val,a.val,b.val]).Nodup) (hq : (supp [e.val,u.val,v.val]).Nodup)
    (ht : (supp [e.val,f.val,g.val]).Nodup) (hn : [a,b,u,v,f,g].Nodup) :
    sixLocal (decide (G e)) (decide (G a)) (decide (G b)) (decide (G u))
      (decide (G v)) (decide (G f)) (decide (G g)) = false := by
  have h₁ := sixPair hr ha hp
  have h₂ := sixPair hr ha hq
  have h₃ := sixPair hr ha ht
  have hi (x y : Edge 6) (hx : G x) (hy : G y) (he : c e = c x) (he' : c e = c y) :
      x = y := repInject hr.1 hx hy (he.symm.trans he')
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  simp only [sixLocal,Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not]
  grind

theorem hyBase : antiRamsey 6 (matching 3) ≤ 6 := by
  apply arBound.mpr
  intro c ha
  obtain ⟨G,hr,_⟩ := extendRainbow (c := c) (G := fun _ => False) (rainbowOf (by simp))
  rw [← repSize hr]
  let e01 : Edge 6 := ⟨(0,1),by decide⟩
  let e02 : Edge 6 := ⟨(0,2),by decide⟩
  let e03 : Edge 6 := ⟨(0,3),by decide⟩
  let e04 : Edge 6 := ⟨(0,4),by decide⟩
  let e05 : Edge 6 := ⟨(0,5),by decide⟩
  let e12 : Edge 6 := ⟨(1,2),by decide⟩
  let e13 : Edge 6 := ⟨(1,3),by decide⟩
  let e14 : Edge 6 := ⟨(1,4),by decide⟩
  let e15 : Edge 6 := ⟨(1,5),by decide⟩
  let e23 : Edge 6 := ⟨(2,3),by decide⟩
  let e24 : Edge 6 := ⟨(2,4),by decide⟩
  let e25 : Edge 6 := ⟨(2,5),by decide⟩
  let e34 : Edge 6 := ⟨(3,4),by decide⟩
  let e35 : Edge 6 := ⟨(3,5),by decide⟩
  let e45 : Edge 6 := ⟨(4,5),by decide⟩
  have hl : completeEdges 6 =
      [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45] := by decide +revert
  have hb (b : Bool) : (if b then 1 else 0 : Nat) = b.toNat := by cases b <;> rfl
  rw [size,edges,hl,← List.countP_eq_length_filter]
  simp only [List.countP_cons,List.countP_nil,hb]
  rw [Nat.zero_add]
  apply sixCheck
  simp only [Bool.or_eq_false_iff]
  repeat' apply And.intro
  all_goals apply sixLocalBound hr ha
  all_goals decide +revert

theorem fourRest (ha : card A = 4) (hne : x ≠ y) :
    ∃ w z, A w ∧ A z ∧ [x,y,w,z].Nodup := by
  have hs : ∀ T : List (Fin n), T.length < 4 → ∃ u, A u ∧ u ∉ T := by
    intro T ht
    apply Classical.byContradiction
    intro h
    have hu : card A ≤ T.length := lenSubset (distinctVertices A) (fun u hu =>
      Classical.byContradiction (fun hn => h ⟨u,vertexMem.mp hu,hn⟩))
    omega
  obtain ⟨w,hw,hw'⟩ := hs [x,y] (by simp)
  obtain ⟨z,hz,hz'⟩ := hs [x,y,w] (by simp)
  refine ⟨w,z,hw,hz,?_⟩
  simp at hw' hz' ⊢
  grind

theorem freeOpposite (hm : valid c M) (hn : M.length + 2 = m)
    (ha : avoids c (matching m))
    (u v w z : Fin n) (hu : free M u) (hv : free M v) (hw : free M w) (hz : free M z)
    (hd : [u,v,w,z].Nodup) : shade c (u,v) = shade c (w,z) := by
  apply Classical.byContradiction
  intro he
  apply ha
  refine copyEquiv.mpr ⟨[(u,v),(w,z)] ++ M,by simp; omega,
    validExtend hm (N := [(u,v),(w,z)]) ⟨hd,by simp [he]⟩ ?_⟩
  intro i hi
  change i ∈ [u,v,w,z] at hi
  simp at hi
  grind

theorem freeNoTriple (hm : valid c M) (hn : M.length + 2 = m)
    (ha : avoids c (matching m)) (hh : card (free M) = 4)
    {i : Pair n} (hi : i ∈ M) (u v : Fin n) (hu : free M u) (hv : free M v)
    (hne : u ≠ v) : ¬ [shade c (i.1,u),shade c (i.2,v),shade c (u,v)].Nodup := by
  intro ht
  obtain ⟨w,z,hw,hz,hd⟩ := fourRest hh hne
  rw [freeOpposite hm hn ha u v w z hu hv hw hz hd] at ht
  obtain ⟨hb,h1,h2,hf⟩ := peelBlue hm hi
  have hsub : ∀ a, free M a → a ≠ i.1 ∧ a ≠ i.2 := fun a hf =>
    ⟨fun h => hf (h.symm ▸ atTip hi true),fun h => hf (h.symm ▸ atTip hi false)⟩
  have hd' : [i.1,u,i.2,v,w,z].Nodup := by
    have := hsub u hu
    have := hsub v hv
    have := hsub w hw
    have := hsub z hz
    have := pairEndNe hm.1 hi
    simp at hd ⊢
    grind
  apply ha
  refine copyEquiv.mpr ⟨[(i.1,u),(i.2,v),(w,z)] ++ M.erase i,?_,
    validExtend hb (N := [(i.1,u),(i.2,v),(w,z)]) ⟨hd',ht⟩ ?_⟩
  · have := List.length_pos_of_mem hi
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_erase_of_mem hi]
    omega
  intro a hav
  change a ∈ [i.1,u,i.2,v,w,z] at hav
  simp at hav
  grind

theorem freeNotMono (hb : blue c x y) (ht : tight c m) (ha : card (free M) = 4)
    (hd : 3 ≤ card (dead c M)) (hx : x ∈ supp M) (hy : y ∈ supp M) :
    ¬ (∀ u, free M u → shade c (x,u) ∈ colors c (endsIn (free M))) := by
  intro h
  have hs : ∀ u, free M u → away x y u := fun u hu =>
    ⟨fun he => hu (he.symm ▸ hx),fun he => hu (he.symm ▸ hy)⟩
  have hl := leakMiss (c := c) hb.1 hs (by
    intro u hu
    obtain ⟨e,he,he'⟩ := (memColors _).mp (h u hu)
    exact (memColors _).mpr ⟨e,⟨hs _ he.1,hs _ he.2⟩,he'⟩)
  have := deadMiss M (blueFlip hb)
  have := ht x y hb
  omega

theorem freePairBound (h : MaxBlue c M) (hn : n = 2*m) (ht : tight c m)
    (ha : avoids c (matching m)) (hf : card (free M) = 4) {i : Pair n} (hi : i ∈ M) :
    ((colors c (endsIn (free M))).length ≤ 3 ∧ (crossFresh c (free M) i.1 i.2).length ≤ 1) ∨
    ((colors c (endsIn (free M))).length ≤ 2 ∧ (crossFresh c (free M) i.1 i.2).length ≤ 2) := by
  have hm : M.length + 2 = m := by have := validCard h.ok; omega
  have hd : 3 ≤ card (dead c M) := by have := deadBound h hn ht ha; omega
  rcases fourBound hf (freeOpposite h.ok hm ha) (freeNoTriple h.ok hm ha hf hi) with h1|h2|h3|h4
  · exact Or.inl h1
  · exact Or.inr h2
  · exact False.elim (freeNotMono (h.ok.2 _ hi) ht hf hd (atTip hi true) (atTip hi false) h3)
  · exact False.elim (freeNotMono (blueFlip (h.ok.2 _ hi)) ht hf hd (atTip hi false) (atTip hi true) h4)

theorem acrossCover (c : Coloring n) (M : List (Pair n)) :
    UsesColors c ≤ (colors c (endsIn (free M))).length +
      size (endsIn (verts (supp M))) +
      (M.flatMap fun i => crossFresh c (free M) i.1 i.2).length := by
  let U := colors c (endsIn (free M))
  let B := verts (supp M)
  let W := (edges (endsIn B)).map c
  let T := M.flatMap fun i => crossFresh c (free M) i.1 i.2
  have across : ∀ u v, u ∈ supp M → free M v → shade c (u,v) ∈ U ++ W ++ T := by
    intro u v hu hv
    by_cases h : shade c (u,v) ∈ U
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    apply List.mem_append_right
    obtain ⟨i,hi,a,rfl⟩ := memSupp.mp hu
    refine List.mem_flatMap.mpr ⟨i,hi,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr ?_,decide_eq_true h⟩⟩
    exact List.mem_flatMap.mpr ⟨v,vertexMem.mpr hv,by cases a <;> simp [tip]⟩
  have hb : UsesColors c ≤ (U ++ W ++ T).length := by
    apply colorBudget
    intro u v h
    by_cases hu : u ∈ supp M
    · by_cases hv : v ∈ supp M
      · have hc := colorInside (A := B) (c := c) hu hv h
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_eraseDups.mp hc))
      exact across _ _ hu hv
    by_cases hv : v ∈ supp M
    · rw [flipColor]
      exact across _ _ hv hu
    exact List.mem_append_left _ (List.mem_append_left _ (colorInside (A := free M) hu hv h))
  simp only [List.length_append,W,List.length_map] at hb
  exact hb

theorem crossBound {d : Nat} (c : Coloring n) (A : VSet n)
    (h : ∀ i ∈ M, (crossFresh c A i.1 i.2).length ≤ d) :
    (M.flatMap (fun i => crossFresh c A i.1 i.2)).length ≤ d*M.length := by
  induction M with
  | nil => simp
  | cons i M ih =>
    have hk := List.forall_mem_cons.mp h
    have := ih hk.2
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

theorem maxBlueBound (h : MaxBlue c M) (hn : n = 2*m) (ht : tight c m)
    (ha : avoids c (matching m)) (hf : card (free M) = 4) (hm : 4 ≤ m) :
    UsesColors c ≤ K m + 1 := by
  have hs : M.length + 2 = m := by have := validCard h.ok; omega
  have hu := acrossCover c M
  rw [cliqueCount,cardList h.ok.1,flatLength] at hu
  unfold K
  rw [show 2*m-3 = 2*M.length+1 by omega,nextChoose]
  have hp := fun i hi => freePairBound h hn ht ha hf (i := i) hi
  by_cases hk : (colors c (endsIn (free M))).length ≤ 2
  · have hl := crossBound (M := M) (d := 2) c (free M) (by
      intro i hi
      rcases hp i hi with h|h <;> omega)
    omega
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < M.length by omega)
  have he := hp i hi
  have hl := crossBound (M := M) (d := 1) c (free M) (by
    intro j hj
    rcases hp j hj with h|h <;> omega)
  omega

theorem matchUpper (base : antiRamsey 6 (matching 3) ≤ 6) (hm : 3 ≤ m) :
    antiRamsey (2*m) (matching m) ≤ goal m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 2
    · subst k
      exact Nat.le_trans base (show 6 ≤ goal 3 by decide)
    have hk : 3 ≤ k := by omega
    apply arBound.mpr
    intro c ha
    apply Nat.le_of_not_gt
    intro hg
    have h4 : 4 ≤ k+1 := by omega
    obtain ⟨x,y,hb⟩ := someBlue h4 rfl hg
    obtain ⟨M,hM⟩ := takeMax c
    have ht := tightOf rfl hk (ih hk) ha hg
    have hf : card (free M) = 4 := by
      have hl := deadSize hM rfl ht ha hb
      have := deadBound hM rfl ht ha
      have := deadNotFive (M := M) ht rfl hb
      omega
    exact Nat.not_lt_of_ge (Nat.le_trans (maxBlueBound hM rfl ht ha hf h4)
      (Nat.le_max_left _ _)) hg

theorem matchingSpanningProof (hm : 3 ≤ m)
    (base : antiRamsey 6 (matching 3) ≤ 6)
    (lower : K m + 1 ≤ antiRamsey (2*m) (matching m)) :
    antiRamsey (2*m) (matching m) = max (K m+1) (L m (2*m)) := by
  have he : allEven (matching m) := by simp [allEven, matching, show m ≠ 0 by omega]
  exact Nat.le_antisymm (matchUpper base hm) (Nat.max_le.mpr
    ⟨lower,linearLower hm (by omega) (matchingSum m) he⟩)

end
end Papers.arxiv_2612_35802.HY
