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

public import Papers.arxiv_2612_35802.Blocks
public import Papers.arxiv_2612_35802.Stability

@[expose] public section

namespace Papers.arxiv_2612_35802

open Classical
noncomputable section
variable {n m : Nat}

/- Appendix A. Yuan's even-path formula, initial orders. -/
/-- Number of colors tested in the upper bound for a path of order 2m. -/
def pathColors (m n : Nat) := max (C m+1) (L m n+2)
/-- Initial host-order cutoff in the even-path proof. -/
def pathStart (m : Nat) := if m = 3 then 6 else pairStart m
/-- A coloring with the target forcing count but no rainbow path on 2m vertices. -/
def pathTrial (c : Coloring n) (m : Nat) :=
  3 ≤ m ∧ 2*m ≤ n ∧ UsesColors c = pathColors m n ∧ avoids c [2*m]
/-- A path counterexample in the initial range of host orders. -/
def initialTrial (c : Coloring n) (m : Nat) := pathTrial c m ∧ n ≤ pathStart m
/-- An initial counterexample in the linear regime at the specified equality count. -/
def equalityTrial (c : Coloring n) (m : Nat) :=
  initialTrial c m ∧ 4 ≤ m ∧ 5*m-3 ≤ 2*n ∧ UsesColors c = L m n+2

variable {c : Coloring n} {G : Graph n} {S X Y : VSet n} {x y : Fin n}

-- The outside edges get two fresh colors, both used.
/-- Give edges meeting S distinct labels and distinguish one edge among those outside S. -/
def pathColor (S : VSet n) (f : Edge n) : Coloring n :=
  fun e => if meets S e then edgeCode e else if e = f then 1 else 0


theorem pathPalette (hm : 3 ≤ m) (hn : 2*m ≤ n) (hs : card S = m-2)
    {f : Edge n} (hf : endsIn (outside S) f) : UsesColors (pathColor S f) = L m n+1 := by
  let T : VSet n := fun v => v = f.val.1 ∨ S v
  have ht : card T ≤ card S+1 := by
    exact lenSubset (distinctVertices T) (r := f.val.1 :: vertices S) fun x hx =>
      List.mem_cons.mpr ((vertexMem.mp hx).imp_right vertexMem.mpr)
  obtain ⟨g,hg⟩ := outsidePair (S := T) (by omega)
  have hgf : g ≠ f := fun he => hg.1 (Or.inl (congrArg (fun e : Edge n => e.val.1) he))
  have hg' : ¬ meets S g := fun h => h.elim (fun h' => hg.1 (Or.inr h')) (fun h' => hg.2 (Or.inr h'))
  have hf' : ¬ meets S f := fun h => h.elim hf.1 hf.2
  have hn' : (1::colors (linearColor S) (complete n)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,distinctErase _⟩
    rw [memColors]
    rintro ⟨e,_,he⟩
    unfold linearColor edgeCode at he
    split at he <;> omega
  have he : (colors (pathColor S f) (complete n)).length =
      (1::colors (linearColor S) (complete n)).length := by
    apply lenAgree (show (colors (pathColor S f) (complete n)).Nodup from distinctErase _) hn'
    intro i
    rw [List.mem_cons,memColors,memColors]
    constructor
    · rintro ⟨e,_,rfl⟩
      by_cases h : e = f
      · exact Or.inl (by simp [pathColor,h,hf'])
      exact Or.inr ⟨e,trivial,by simp [pathColor,linearColor,h]⟩
    · rintro (rfl|⟨e,_,rfl⟩)
      · exact ⟨f,trivial,by simp [pathColor,hf']⟩
      by_cases h : e = f
      · exact ⟨g,trivial,by simp [pathColor,hgf,hg',h,linearColor,hf']⟩
      exact ⟨e,trivial,by simp [pathColor,linearColor,h]⟩
  rw [List.length_cons,paletteSize,paletteSize,linearPalette hm hn hs] at he
  exact he

/-- Count occurrences of the special labels zero and one. -/
def lowCount (l : List Nat) := (l.filter (fun i => decide (i < 2))).length
/-- Indicator that the first entry of a nonempty list lies in S. -/
def firstHit (S : VSet n) (p : WalkList n) :=
  match p with
  | [] => 0
  | x::_ => if S x then 1 else 0

theorem pathBudget (S : VSet n) (f : Edge n) (p : WalkList n) (hd : p.Nodup) :
    p.length + firstHit S p ≤
      2*hits S p + lowCount ((pathEdges p).map (pathColor S f)) + 1 := by
  induction p with
  | nil => simp [lowCount,pathEdges,hits,firstHit]
  | cons x t ih =>
    cases t with
    | nil => by_cases hx : S x <;> simp [hits,firstHit,hx,pathEdges,lowCount]
    | cons y t =>
      have hn : x ≠ y := by simp at hd;grind
      obtain ⟨e,he⟩ := pairExists hn
      have h := ih (List.nodup_cons.mp hd).2
      have hu : S x ∨ S y ∨ pathColor S f e < 2 := by
        have hv := pairVertices (e := e) (x := x) (y := y) (by simp [he])
        unfold pathColor meets
        grind
      have hhit : hits S (x::y::t) = hits S (y::t) + (if S x then 1 else 0) := by
        by_cases hx : S x <;> simp [hits,hx]
      rw [hhit,pathEdges,he,List.singleton_append,List.map_cons]
      have hlo (l : List Nat) : lowCount (pathColor S f e::l) =
          lowCount l + (if pathColor S f e < 2 then 1 else 0) := by
        by_cases he' : pathColor S f e < 2 <;> simp [lowCount,he']
      rw [hlo]
      simp only [firstHit,List.length_cons] at h ⊢
      grind

theorem pathConstruction (hm : 3 ≤ m) (hn : 2*m ≤ n) (hs : card S = m-2)
    {f : Edge n} (hf : endsIn (outside S) f) :
    UsesColors (pathColor S f) = L m n+1 ∧ avoids (pathColor S f) [2*m] := by
  refine ⟨pathPalette hm hn hs hf,?_⟩
  rintro ⟨ps,⟨hl,hd⟩,hr⟩
  obtain ⟨p,rfl,hp⟩ := List.map_eq_singleton_iff.mp hl
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hr
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hd
  have h := pathBudget S f p hd
  have h' := hitsBound hd S
  have hlow : lowCount ((pathEdges p).map (pathColor S f)) ≤ 2 :=
    lenSubset (List.Nodup.sublist List.filter_sublist hr) (r := List.range 2)
      fun _ hi => List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
  omega

theorem pathLower (hm : 3 ≤ m) (hn : 2*m ≤ n) :
    max (C m) (L m n+1) ≤ antiRamsey n [2*m] := by
  apply Nat.max_le.mpr
  constructor
  · exact cliqueCLower (m := m) (by omega) hn (by simp) (by simp;omega)
  obtain ⟨S,hs⟩ := getSet (n := n) (m-2) (by omega)
  obtain ⟨f,hf⟩ := outsidePair (S := S) (by omega)
  obtain ⟨he,ha⟩ := pathConstruction hm hn hs hf
  exact he ▸ arWitness ha

-- Two configurations.
/-- A set of 2m − 2 vertices with at most 2m − 6 missing edges. -/
def denseCore (G : Graph n) (m : Nat) :=
  ∃ S, card S = 2*m-2 ∧ missing G S ≤ 2*m-6

theorem incidentChoice (hs : card S + 2 ≤ n) (hi : 1 ≤ card S)
    (hq : chooseTwo (card S)+2 ≤ UsesColors c) :
    ∃ x y z i j, ¬ S x ∧ ¬ S y ∧ S z ∧ hostColor c x y i ∧ hostColor c y z j ∧ i ≠ j ∧
    (i ∉ colors c (induced (complete n) S) ∨ j ∉ colors c (induced (complete n) S)) := by
  apply Classical.byContradiction
  intro hno
  let I := colors c (induced (complete n) S)
  have agree {u v z : Fin n} {i j : Nat} (hu : ¬ S u) (hv : ¬ S v) (hz : S z)
      (h1 : hostColor c u v i) (h2 : hostColor c v z j) (h : i ∉ I ∨ j ∉ I) : i = j :=
    Classical.byContradiction fun hn => hno ⟨u,v,z,i,j,hu,hv,hz,h1,h2,hn,h⟩
  have existsColor {u v : Fin n} (hne : u ≠ v) : ∃ i, hostColor c u v i := by
    obtain ⟨e,he⟩ := pairExists hne
    exact ⟨c e,e,by simp [he],rfl⟩
  have sym {u v : Fin n} {i : Nat} (h : hostColor c u v i) : hostColor c v u i := by
    have he : edgeBetween u v = edgeBetween v u := by
      unfold edgeBetween
      repeat' split
      all_goals first | rfl | omega
    rwa [hostColor,← he]
  obtain ⟨z,hz⟩ := cardPos hi
  obtain ⟨a,ha⟩ := outsidePair hs
  have h1 : ¬ S a.val.1 := ha.1
  have h2 : ¬ S a.val.2 := ha.2
  have h12 : a.val.1 ≠ a.val.2 := by have := a.property; omega
  obtain ⟨k,hk⟩ := existsColor (u := a.val.1) (v := z) (fun he => h1 (he ▸ hz))
  have cross {v w : Fin n} {i : Nat} (hv : ¬ S v) (hw : S w)
      (h : hostColor c v w i) (ho : i ∉ I) : i = k := by
    by_cases he : v = a.val.1
    · subst v
      obtain ⟨j,hj⟩ := existsColor h12.symm
      have hh := agree h2 h1 hw hj h (Or.inr ho)
      subst j
      exact agree h2 h1 hz hj hk (Or.inl ho)
    obtain ⟨j,hj⟩ := existsColor he
    have hh := agree h1 hv hw (sym hj) h (Or.inr ho)
    subst j
    exact agree hv h1 hz hj hk (Or.inl ho)
  have unique (e : Edge n) (ho : c e ∉ I) : c e = k := by
    have hh : hostColor c e.val.1 e.val.2 (c e) := ⟨e,by simp [edgeBetween,e.property],rfl⟩
    by_cases he : S e.val.1
    · have he' : ¬ S e.val.2 := fun h => ho ((memColors _).mpr ⟨e,⟨trivial,he,h⟩,rfl⟩)
      exact cross he' he (sym hh) ho
    by_cases he' : S e.val.2
    · exact cross he he' hh ho
    obtain ⟨j,hj⟩ := existsColor (u := e.val.2) (v := z) (fun he => he' (he ▸ hz))
    have hh' := agree he he' hz hh hj (Or.inl ho)
    subst j
    exact cross he' hz hj ho
  have hl : UsesColors c ≤ (k :: (edges (endsIn S)).map c).length := by
    rw [← paletteSize]
    apply lenSubset (distinctErase _)
    intro i hi
    obtain ⟨e,_,rfl⟩ := (memColors _).mp hi
    by_cases hm : c e ∈ I
    · obtain ⟨f,⟨_,hf⟩,he⟩ := (memColors _).mp hm
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,(memEdges _).mpr hf,he⟩)
    exact List.mem_cons.mpr (Or.inl (unique e hm))
  rw [List.length_cons,List.length_map] at hl
  change UsesColors c ≤ size (endsIn S)+1 at hl
  rw [cliqueCount] at hl
  omega


theorem denseCorePath (hm : 3 ≤ m) (hn : 2*m ≤ n) (hr : rep c G)
    (hq : C m+1 ≤ UsesColors c) (hc : denseCore G m) : HasRainbowCopy c [2*m] := by
  obtain ⟨S,hs,hd⟩ := hc
  obtain ⟨x,y,z,i,j,hx,hy,hz,⟨e,he,rfl⟩,⟨f,hf,rfl⟩,hne,ho⟩ :=
    incidentChoice (S := S) (c := c) (by omega) (by omega) (by rw [hs]; exact hq)
  obtain ⟨R,hR,hE,hF,hsub⟩ := restoreDistinct hr.1 hne
  -- At most one edge of the representative on S can have either reserved color.
  obtain ⟨g,hg⟩ : ∃ g, ∀ a, induced G S a → c a ∈ [c e,c f] → a = g := by
    rcases ho with ho|ho
    · obtain ⟨g,hg,hc⟩ := hr.2 f
      refine ⟨g, ?_⟩
      rintro a ⟨hG,hS⟩ hmem
      rcases List.mem_cons.mp hmem with h'|h'
      · exact False.elim (ho ((memColors _).mpr ⟨a,⟨trivial,hS⟩,h'⟩))
      exact repInject hr.1 hG hg ((List.mem_singleton.mp h').trans hc.symm)
    obtain ⟨g,hg,hc⟩ := hr.2 e
    refine ⟨g, ?_⟩
    rintro a ⟨hG,hS⟩ hmem
    rcases List.mem_cons.mp hmem with h'|h'
    · exact repInject hr.1 hG hg (h'.trans hc.symm)
    exact False.elim (ho ((memColors _).mpr ⟨a,⟨trivial,hS⟩,List.mem_singleton.mp h'⟩))
  let H := discard c G [c e,c f]
  have hle : countIn G S ≤ countIn H S + 1 := by
    apply lenSubset (edgeListNodup (induced G S)) (r := g :: edges (induced H S))
    intro a ha
    have hA := (memEdges a).mp ha
    by_cases h : c a ∈ [c e,c f]
    · exact List.mem_cons.mpr (Or.inl (hg a hA h))
    exact List.mem_cons_of_mem _ ((memEdges _).mpr ⟨⟨hA.1,h⟩,hA.2⟩)
  have md : missing H S ≤ card S-3 := by
    unfold missing at hd ⊢
    omega
  obtain ⟨P,hp,hl⟩ := denseHamilton (G := H) (S := S) (by omega) md
  have hmem : z ∈ P := by
    apply Classical.byContradiction
    intro h
    have hh := cardStrict hp.2.2.1 hz h
    rw [cardList hp.2.1,hl] at hh
    omega
  have hc : cycleOn R (allV n) P :=
    ⟨hp.1,hp.2.1,fun _ _ => trivial,fun a ha => hsub a (hp.2.2.2 a ha)⟩
  have hx' : x ∉ P := fun h => hx (hp.2.2.1 _ h)
  have hy' : y ∉ P := fun h => hy (hp.2.2.1 _ h)
  have h := attachTwice hc hx' hy' hmem ⟨e,he,hE⟩ ⟨f,hf,hF⟩
  rw [show P.length+2 = 2*m by omega] at h
  exact repCopy hR (copyPath h)

theorem bipartPeel (G : Graph n) {k : Nat} (ha : apart X Y)
    (hn : card X * card Y ≤ size (bipart G X Y) + k) (hl : k < card X) :
    ∃ x, X x ∧ ∀ y, Y y → adj G x y := by
  induction k generalizing X with
  | zero =>
    obtain ⟨x,hx⟩ := cardPos (S := X) hl
    have hs := bipartLoseOne G ha hx
    have he := removeOneCard hx
    rw [← he,Nat.succ_mul] at hn
    refine ⟨x,hx,?_⟩
    intro y hy
    apply Classical.byContradiction
    intro hh
    have hlt := cardStrict (S := fun z => Y z ∧ adj G x z) (fun _ h => h.1) hy (fun h => hh h.2)
    have hum : size (bipart G (without X x) Y) ≤ card (without X x)*card Y := by
      exact bipartMax G (fun _ h => ha _ h.1)
    omega
  | succ k ih =>
    obtain ⟨x,hx⟩ := cardPos (S := X) (by omega)
    by_cases hf : ∀ y, Y y → adj G x y
    · exact ⟨x,hx,hf⟩
    obtain ⟨y,hy⟩ := Classical.not_forall.mp hf
    have hy' : Y y := Classical.byContradiction (fun h => hy (fun h' => False.elim (h h')))
    have hlt := cardStrict (S := fun z => Y z ∧ adj G x z) (fun _ h => h.1) hy'
      (fun h => hy (fun _ => h.2))
    have hs := bipartLoseOne G ha hx
    have he := removeOneCard hx
    rw [← he,Nat.succ_mul] at hn
    obtain ⟨z,hz,hf⟩ := ih (X := without X x) (fun _ h => ha _ h.1) (by omega) (by omega)
    exact ⟨z,hz.1,hf⟩

theorem balancedAdj (hx : X x) (hy : Y y) (h : adj G x y) :
    adj (bipart G X Y) x y := by
  obtain ⟨e,he,hg⟩ := h
  refine ⟨e,he,hg,?_⟩
  rcases pairVertices he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2,hx,hy]

theorem balancedOpenAt (ha : apart X Y) (hy : Y y)
    (hp : hasCycle (bipart G X Y) (unionV X Y) (card X + card Y)) :
    ∃ P a, pathOn (bipart G X Y) (unionV X Y) P ∧ P.length = card X + card Y ∧
      P.head? = some y ∧ P.getLast? = some a ∧ X a := by
  obtain ⟨P,hP,hl⟩ := hp
  have hin : y ∈ P := by
    apply Classical.byContradiction
    intro h
    have hle : (y::P).length ≤ (vertices X ++ vertices Y).length := by
      apply lenSubset (List.nodup_cons.mpr ⟨h,hP.2.1⟩)
      intro v hv
      rw [List.mem_append,vertexMem,vertexMem]
      rcases List.mem_cons.mp hv with rfl|hv
      · exact Or.inr hy
      exact hP.2.2.1 v hv
    rw [List.length_cons,List.length_append,hl] at hle
    change card X+card Y+1 ≤ card X+card Y at hle
    omega
  have hC : cycleOn (cycleGraph P) (allV n) P :=
    ⟨hP.1,hP.2.1,fun _ _ => trivial,fun _ h => h⟩
  obtain ⟨Q,hq,hperm,hhead⟩ := cycleStart hC hin
  obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hhead
  have hlen := hperm.length_eq
  have h3 := hP.1
  rw [List.length_cons] at hlen
  obtain ⟨z,zs,rfl⟩ := List.exists_cons_of_length_pos (l := r) (by omega)
  obtain ⟨e,he,hg⟩ := indexAdj (i := 0) (x := y) (y := z) hq.2.2.2 hq.2.1 rfl rfl
  have ho : cycleOn (bipart G X Y) (allV n) P :=
    ⟨hP.1,hP.2.1,fun _ _ => trivial,hP.2.2.2⟩
  obtain ⟨R,a,b,hr,hpr,h1,h2,he'⟩ := openAtEdge ho hg
  have hrs : pathOn (bipart G X Y) (unionV X Y) R :=
    ⟨hr.1,hr.2.1,fun _ h => hP.2.2.1 _ (hpr.mem_iff.mpr h),hr.2.2.2⟩
  have hh : (a = y ∧ X b) ∨ (b = y ∧ X a) := by
    have h1 := pairVertices he
    have h2 := pairVertices he'
    have h3 := (hP.2.2.2 e hg).2
    have h4 : ¬ X y := fun h => ha y h hy
    grind
  rcases hh with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨R,b,hrs,hpr.length_eq.symm.trans hl,h1,h2,h⟩
  exact ⟨R.reverse,a,pathReverse hrs,by rw [List.length_reverse,← hpr.length_eq,hl],
    by rw [List.head?_reverse,h2],by rw [List.getLast?_reverse,h1],h⟩

theorem balancedExtend {a b : Fin n} {P : WalkList n} (ha : apart X Y)
    (hx : X x) (hy : Y y) (hb : without Y y b) (hxb : adj G x b)
    (hfull : ∀ u, X u → adj G y u) (ha' : X a)
    (hp : pathOn (bipart G (without X x) (without Y y)) (unionV (without X x) (without Y y)) P)
    (hh : P.head? = some b) (hl : P.getLast? = some a)
    (hs : 1 ≤ P.length) :
    cycleOn (bipart G X Y) (unionV X Y) (y::x::P) := by
  have hq : pathOn (bipart G X Y) (unionV X Y) P := by
    refine ⟨hp.1,hp.2.1,?_,?_⟩
    · intro v hv
      exact (hp.2.2.1 v hv).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    intro e he
    obtain ⟨hg,h⟩ := hp.2.2.2 e he
    exact ⟨hg,h.elim (fun hh => Or.inl ⟨hh.1.1,hh.2.1⟩) (fun hh => Or.inr ⟨hh.1.1,hh.2.1⟩)⟩
  have nx : x ∉ P := fun h => (hp.2.2.1 x h).elim (fun h => h.2 rfl) (fun h => ha _ hx h.1)
  have ny : y ∉ P := fun h => (hp.2.2.1 y h).elim (fun h => ha _ h.1 hy) (fun h => h.2 rfl)
  have nxy : y ∉ x::P := fun h => (List.mem_cons.mp h).elim
    (fun he => ha _ hx (he ▸ hy)) ny
  have hp1 := pathPrepend hq hh (balancedAdj hx hb.1 hxb) (Or.inl hx) nx
  have hp2 := pathPrepend hp1 rfl (adjSym (balancedAdj hx hy (adjSym (hfull x hx)))) (Or.inr hy) nxy
  refine ⟨by simp;omega,hp2.2.1,hp2.2.2.1,?_⟩
  have he : (y::x::P).getLast? = some a := by
    rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_cons_of_ne_nil hp.1,hl]
  exact linkJoin (P := y::x::P) (Q := [y]) hp2.2.2.2 (pathSingleton _ hy).2.2.2 he rfl
    (balancedAdj ha' hy (adjSym (hfull a ha')))

theorem balancedDegree {t : Nat} (ht : 2 ≤ t) (ha : apart X Y)
    (hc : card X = t) (hd : card Y = t) (hx : X x)
    (he : t*t ≤ size (bipart G X Y) + (t-2)) :
    2 ≤ card (n := n) (fun y => Y y ∧ adj G x y) := by
  have hl := bipartLoseOne G ha hx
  have hh := bipartMax G (X := without X x) (Y := Y) (fun _ h => ha _ h.1)
  have hr := removeOneCard hx
  rw [hd] at hh
  rw [show t*t = card (without X x)*t+t by
    rw [← Nat.succ_mul,show (card (without X x)).succ = t by omega]] at he
  omega

/-- The bipartite edge estimate or complete cross adjacency between X and Y. -/
def balancedDense (G : Graph n) (X Y : VSet n) (t : Nat) :=
  t*t ≤ size (bipart G X Y)+(t-2) ∨ ∀ a b, X a → Y b → adj G a b

theorem balancedReduce {t : Nat} (ht : 1 ≤ t) (ha : apart X Y)
    (hc : card X = t+1) (hd : card Y = t+1) (he : balancedDense G X Y (t+1)) :
    ∃ x y b, X x ∧ Y y ∧ (∀ z, X z → adj G y z) ∧ without Y y b ∧ adj G x b ∧
      balancedDense G (without X x) (without Y y) t := by
  by_cases hall : ∀ a b, X a → Y b → adj G a b
  · obtain ⟨x,hx⟩ := cardPos (S := X) (by omega)
    obtain ⟨y,hy⟩ := cardPos (S := Y) (by omega)
    have hr := removeOneCard hy
    obtain ⟨b,hb⟩ := cardPos (S := without Y y) (by omega)
    exact ⟨x,y,b,hx,hy,fun z hz => adjSym (hall z y hz hy),hb,hall x b hx hb.1,
      Or.inr (fun a b ha hb => hall a b ha.1 hb.1)⟩
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hall
  obtain ⟨z,hz⟩ := Classical.not_forall.mp hx
  have hX : X x := Classical.byContradiction (fun h => hz (fun h' => False.elim (h h')))
  have hY : Y z := Classical.byContradiction (fun h => hz (fun _ h' => False.elim (h h')))
  have hn : ¬adj G x z := fun h => hz (fun _ _ => h)
  have hs := he.resolve_right hall
  have flip (A B : VSet n) : bipart G A B = bipart G B A := by
    funext e
    simp [bipart,Or.comm]
  have hd' : card Y * card X ≤ size (bipart G Y X) + (t+1-2) := by
    rw [flip Y X,hc,hd]
    exact hs
  obtain ⟨y,hy,hfull⟩ := bipartPeel G (X := Y) (Y := X) (fun _ h h' => ha _ h' h) hd' (by omega)
  have hdeg := balancedDegree (by omega) ha hc hd hX hs
  have hb : ∃ b, without Y y b ∧ adj G x b := by
    apply Classical.byContradiction
    intro hh
    have hle : card (n := n) (fun v => Y v ∧ adj G x v) ≤ 1 :=
      lenSubset (distinctVertices _) (r := [y]) (by
        intro v hv
        have h := vertexMem.mp hv
        apply List.mem_singleton.mpr
        exact Classical.byContradiction (fun hne => hh ⟨v,⟨h.1,hne⟩,h.2⟩))
    omega
  obtain ⟨b,hb,hxb⟩ := hb
  refine ⟨x,y,b,hX,hy,hfull,hb,hxb,Or.inl ?_⟩
  have hl := bipartLoseOne G ha hX
  have hm := cardStrict (S := fun u => Y u ∧ adj G x u) (fun _ h => h.1) hY (fun h => hn h.2)
  have hu := bipartLoseOne G (Y := without X x) (fun _ h h' => ha _ h'.1 h) hy
  rw [flip Y (without X x),flip (without Y y) (without X x)] at hu
  have hu' := cardMono (S := fun v => without X x v ∧ adj G y v)
    (T := without X x) (fun _ h => h.1)
  have hr := removeOneCard hX
  rw [Nat.succ_mul,Nat.mul_succ] at hs
  omega

theorem balancedUnit (ha : apart X Y) (hc : card X = 1) (hd : card Y = 1)
    (he : balancedDense G X Y 1) (hy : Y y) :
    ∃ P a, pathOn (bipart G X Y) (unionV X Y) P ∧ P.length = card X + card Y ∧
      P.head? = some y ∧ P.getLast? = some a ∧ X a := by
  have hex : ∃ a, X a ∧ adj G a y := by
    rcases he with hs|hs
    · obtain ⟨a,ha,hf⟩ := bipartPeel (X := X) (Y := Y) (k := 0) G ha
        (by rw [hc,hd];exact hs) (by omega)
      exact ⟨a,ha,hf y hy⟩
    obtain ⟨a,hx⟩ := cardPos (S := X) (by omega)
    exact ⟨a,hx,hs _ _ hx hy⟩
  obtain ⟨a,hx,h⟩ := hex
  have hp : pathOn (bipart G X Y) (unionV X Y) [a] := pathSingleton _ (Or.inl hx)
  exact ⟨[y,a],a,pathPrepend hp rfl (adjSym (balancedAdj hx hy h)) (Or.inr hy)
    (by simp [Ne.symm (adjNe h)]),by simp [hc,hd],rfl,rfl,hx⟩

theorem balancedConstruct {t : Nat} (ht : 2 ≤ t) (ha : apart X Y)
    (hc : card X = t) (hd : card Y = t) (he : balancedDense G X Y t) :
    hasCycle (bipart G X Y) (unionV X Y) (2*t) := by
  induction t generalizing X Y with
  | zero => omega
  | succ t ih =>
    obtain ⟨x,y,b,hx,hy,hf,hb,hxb,hD⟩ := balancedReduce (by omega) ha hc hd he
    let U := without X x
    let V := without Y y
    have hU : card U = t := by unfold U;have := removeOneCard hx;omega
    have hV : card V = t := by unfold V;have := removeOneCard hy;omega
    have huv : apart U V := fun _ h h' => ha _ h.1 h'.1
    have hP : ∃ P a, pathOn (bipart G U V) (unionV U V) P ∧ P.length = card U + card V ∧
        P.head? = some b ∧ P.getLast? = some a ∧ U a := by
      by_cases h : 2 ≤ t
      · apply balancedOpenAt huv hb
        rw [hU,hV,← Nat.two_mul]
        exact ih h huv hU hV hD
      have heq : t = 1 := by omega
      rw [heq] at hD
      exact balancedUnit huv (by omega) (by omega) hD hb
    obtain ⟨P,a,hP,hl,h1,h2,hA⟩ := hP
    exact ⟨_,balancedExtend ha hx hy hb hxb hf hA.1 hP h1 h2 (by omega),
      by simp only [List.length_cons];omega⟩

theorem balancedCycle {t : Nat} (ht : 2 ≤ t) (ha : apart X Y)
    (hx : card X = t) (hy : card Y = t) (hd : t*t ≤ size (bipart G X Y) + (t-2)) :
    hasCycle (bipart G X Y) (unionV X Y) (2*t) :=
  balancedConstruct ht ha hx hy (Or.inl hd)

theorem bipartOpen {P : WalkList n} (hr : rep c G)
    (hp : cycleOn (bipart G X Y) (unionV X Y) P) (e : Edge n) :
    ∃ Q x, pathOn (swapIn c G e) (allV n) Q ∧ P.Perm Q ∧ Q.head? = some x ∧ X x := by
  obtain ⟨f,hf,hc⟩ := hr.2 e
  have ho : cycleOn (cycleGraph P) (allV n) P := ⟨hp.1,hp.2.1,fun _ _ => trivial,fun _ h => h⟩
  have hex : ∃ g, cycleGraph P g ∧ (cycleGraph P f → f = g) := by
    by_cases h : cycleGraph P f
    · exact ⟨f,h,fun _ => rfl⟩
    obtain ⟨hq,hend⟩ := openCycle ho
    obtain ⟨g,_,hg⟩ := hend _ _ (List.head?_eq_some_head hq.1) (List.getLast?_eq_some_getLast hq.1)
    exact ⟨g,hg,fun hh => False.elim (h hh)⟩
  obtain ⟨g,hg,hfg⟩ := hex
  obtain ⟨Q,a,b,hq,hperm,h1,h2,hm⟩ := openAtEdge ho hg
  have hv : pathOn (swapIn c G e) (allV n) Q := by
    refine ⟨hq.1,hq.2.1,hq.2.2.1,?_⟩
    intro k hk
    have hh := hq.2.2.2 k hk
    have ht := (hp.2.2.2 k hh).1
    refine Or.inr ⟨ht,?_⟩
    intro h
    have he := repInject hr.1 ht hf (h.trans hc.symm)
    have he' : k = g := he.trans (hfg (he ▸ hh))
    exact endNotAdjacent hq.2.1 (by rw [← hperm.length_eq];exact hp.1) h1 h2 hm (he' ▸ hk)
  have hx : X a ∨ X b := by
    have ht := (hp.2.2.2 g hg).2
    have hv := pairVertices hm
    grind
  rcases hx with h|h
  · exact ⟨Q,a,hv,hperm,h1,h⟩
  exact ⟨Q.reverse,b,pathReverse hv,hperm.trans (List.reverse_perm Q).symm,
    by rw [List.head?_reverse,h2],h⟩

theorem bipartExtend {P : WalkList n} {u v : Fin n}
    (hr : rep c G) (hu : u ∉ P) (hv : v ∉ P) (h : u ≠ v)
    (h1 : ∀ x, X x → adj G u x) (h2 : ∀ x, X x → adj G v x)
    (hp : cycleOn (bipart G X Y) (unionV X Y) P) :
    HasRainbowCopy c [P.length+2] := by
  obtain ⟨e,he⟩ := pairExists h
  have hm : e ∈ edgeBetween u v := by simp [he]
  obtain ⟨Q,x,hq,hperm,hh,hx⟩ := bipartOpen hr hp e
  have huv : adj (swapIn c G e) u v := ⟨e,hm,Or.inl rfl⟩
  have huq : u ∉ Q := fun h => hu (hperm.mem_iff.mpr h)
  have hvq : v ∉ Q := fun h => hv (hperm.mem_iff.mpr h)
  have ext (a b : Fin n) (ha : a ∉ Q) (hb : b ∉ Q)
      (hab : adj (swapIn c G e) a b) (hbx : adj (swapIn c G e) b x) :
      HasRainbowCopy c [P.length+2] := by
    have hp1 := pathPrepend hq hh hbx trivial hb
    have hn : a ∉ b::Q := fun h => (List.mem_cons.mp h).elim (adjNe hab) ha
    exact repCopy (exchange hr e) (copyPath ⟨_,pathPrepend hp1 rfl hab trivial hn,
      by simp [hperm.length_eq]⟩)
  obtain ⟨f,hf,hg⟩ := h1 x hx
  obtain ⟨g,hg',hg''⟩ := h2 x hx
  by_cases hc : c f = c e
  · have ht : c g ≠ c e := by
      intro heq
      have hh := repInject hr.1 hg hg'' (hc.trans heq.symm)
      have ha := pairVertices hf
      have hb := pairVertices hg'
      grind
    exact ext u v huq hvq huv ⟨g,hg',Or.inr ⟨hg'',ht⟩⟩
  exact ext v u hvq huq (adjSym huv) ⟨f,hf,Or.inr ⟨hg,hc⟩⟩

theorem preserveBipart (G : Graph n) {k : Nat} (ha : apart X Y) (hx : X x)
    (he : card X * card Y ≤ size (bipart G X Y) + k) :
    card (without X x) * card Y ≤ size (bipart G (without X x) Y) + k := by
  have hs := bipartLoseOne G ha hx
  have hu := cardMono (S := fun z => Y z ∧ adj G x z) (T := Y) (fun _ h => h.1)
  rw [← removeOneCard hx,Nat.succ_mul] at he
  omega

theorem nearBipartitePath (hm : 3 ≤ m) (hr : rep c G)
    (hb : nearBipartite G (allV n) (m-1) (m+1) (m-3)) :
    HasRainbowCopy c [2*m] := by
  obtain ⟨A,B,_,_,ha,hA,hB,he⟩ := hb
  have flip (X Y : VSet n) : bipart G X Y = bipart G Y X := by
    funext e
    simp [bipart,Or.comm]
  have hab : apart B A := fun _ hh h => ha _ h hh
  rw [flip A B,Nat.mul_comm] at he
  have hs : card B * card A ≤ size (bipart G B A) + (m-3) := by rw [hB,hA];exact he
  obtain ⟨u,hu,hu'⟩ := bipartPeel G hab hs (by omega)
  have hbu := removeOneCard hu
  have h1 := preserveBipart G hab hu hs
  have hba : apart (without B u) A := fun _ h => hab _ h.1
  obtain ⟨v,hv,hv'⟩ := bipartPeel G hba h1 (by omega)
  have hbv := removeOneCard hv
  have h2 := preserveBipart G hba hv h1
  let D := without (without B u) v
  have hd : card D = m-1 := by unfold D;omega
  have had : apart A D := fun _ h h' => ha _ h h'.1.1
  change card D * card A ≤ size (bipart G D A) + (m-3) at h2
  rw [flip D A,hA,hd] at h2
  obtain ⟨P,hp,hl⟩ := balancedCycle (G := G) (by omega) had hA hd
    (by rw [Nat.sub_sub];exact h2)
  have huP : u ∉ P := fun h => (hp.2.2.1 u h).elim (hab u hu) (fun g => g.1.2 rfl)
  have hvP : v ∉ P := fun h => (hp.2.2.1 v h).elim (hab v hv.1) (fun g => g.2 rfl)
  have h := bipartExtend hr huP hvP (Ne.symm hv.2) hu' hv' hp
  rw [show P.length+2=2*m by omega] at h
  exact h

-- Internal graphs in a minimizing partition.
/-- A part with a longest internal path across a partition with few crossing colors. -/
structure PathPart (c : Coloring n) (m : Nat) (T : Parts n) (G : Graph n)
    (S : VSet n) (p : Nat) : Prop where
  trial : initialTrial c m
  internal : internalRep c T G
  few : crossCount c T + 2 ≤ T.length
  part : S ∈ T
  path : hasPath G S p
  longest : ∀ B ∈ T, ∀ Q, pathOn G B Q → Q.length ≤ p

variable {T : Parts n} {p : Nat}

theorem pathPartSplit {U V : VSet n} (hr : internalRep c T G) (hs : S ∈ T)
    (ha : apart S V) (hu : ∀ x, U x ↔ S x ∨ V x) :
    countIn G U = countIn G S + countIn G V := by
  apply splitSize
  · intro e
    constructor
    · rintro ⟨he,hx,hy⟩
      have hi := (hr.2.2.2.1 _ he).1
      unfold crossing at hi
      obtain ⟨A,hA,h1,h2⟩ := Classical.byContradiction hi
      by_cases h : A = S
      · subst A;exact Or.inl ⟨he,h1,h2⟩
      have hd := hr.1.2.2.2 A hA S hs h
      exact Or.inr ⟨he,((hu _).mp hx).resolve_left (hd _ h1),
        ((hu _).mp hy).resolve_left (hd _ h2)⟩
    rintro (⟨he,hx,hy⟩|⟨he,hx,hy⟩)
    · exact ⟨he,(hu _).mpr (.inl hx),(hu _).mpr (.inl hy)⟩
    exact ⟨he,(hu _).mpr (.inr hx),(hu _).mpr (.inr hy)⟩
  exact fun e h h' => ha _ h.2.1 h'.2.1

theorem pathPartitionSum (hr : internalRep c T G) {A : Parts n} {U : VSet n} {d : Nat}
    (hd : A.Nodup) (ha : ∀ B ∈ A, B ∈ T) (hu : ∀ x, U x ↔ ∃ B ∈ A, B x)
    (hb : ∀ B ∈ A, 2*(countIn G B + 1) ≤ d * card B) :
    2*(countIn G U + A.length) ≤ d * card U := by
  induction A generalizing U with
  | nil =>
    have he : edges (induced G U) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e h
      obtain ⟨_,hm,_⟩ := (hu _).mp ((memEdges e).mp h).2.1
      contradiction
    simp [countIn,size,he]
  | cons S A ih =>
    let V : VSet n := fun x => ∃ D ∈ A, D x
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hd
    have hs := ha S (by simp)
    have hA : ∀ D ∈ A, D ∈ T := fun D hD => ha D (List.mem_cons_of_mem _ hD)
    have hdis : apart S V := by
      rintro x hx ⟨D,hD,hx'⟩
      exact hr.1.2.2.2 S hs D (hA D hD) (by intro he;subst D;contradiction) _ hx hx'
    have hv : ∀ x, U x ↔ S x ∨ V x := by intro x;simp [hu,V]
    have hc : card U = card S + card V := by
      change (vertices U).length = (vertices S).length + (vertices V).length
      rw [← List.length_append]
      refine lenAgree (distinctVertices _) (List.nodup_append.mpr
        ⟨distinctVertices _,distinctVertices _,?_⟩) (by intro x;simp [hv])
      rintro i hi j hj rfl
      exact hdis i (vertexMem.mp hi) (vertexMem.mp hj)
    have h1 := ih (U := V) hnd hA (fun _ => Iff.rfl)
      (fun B h => hb B (List.mem_cons_of_mem _ h))
    have h2 := hb S (by simp)
    rw [hc,Nat.mul_add d,pathPartSplit hr hs hdis hv,List.length_cons]
    omega

theorem pathPartCount (hp : PathPart c m T G S p) :
    UsesColors c = countIn G S + countIn G (outside S) + crossCount c T := by
  have he := pathPartSplit (U := allV n) (V := outside S) hp.internal hp.part
    (fun _ h h' => h' h) (by intro x;exact iff_of_true trivial (Classical.em _))
  rw [countAllEdges] at he
  rw [← he,internalCount hp.internal]

theorem pathOutsideSum (hp : PathPart c m T G S p) {d : Nat}
    (hb : ∀ B ∈ T, B ≠ S → 2*(countIn G B + 1) ≤ d * card B) :
    2*(countIn G (outside S) + crossCount c T + 1) ≤ d * (n - card S) := by
  have ht := hp.internal.1
  have hU : ∀ x, outside S x ↔ ∃ B ∈ T.erase S, B x := by
    intro x
    constructor
    · intro hx
      obtain ⟨B,hs,hx'⟩ := ht.2.2.1 x
      exact ⟨B,ht.1.mem_erase_iff.mpr ⟨by intro h;subst B;exact hx hx',hs⟩,hx'⟩
    rintro ⟨B,hs,hx⟩
    obtain ⟨hne,h⟩ := ht.1.mem_erase_iff.mp hs
    exact ht.2.2.2 B h S hp.part hne _ hx
  have hl := pathPartitionSum hp.internal (ht.1.erase S) (fun _ h => List.mem_of_mem_erase h)
    hU (d := d) (fun B h => hb B (List.mem_of_mem_erase h) (ht.1.mem_erase_iff.mp h).1)
  rw [List.length_erase_of_mem hp.part,show card (outside S) = n-card S by
    have := cardOutside S;omega] at hl
  have hf := hp.few
  omega

theorem pathPartEG {B : VSet n} {d : Nat} (hd : 2 ≤ d) (hc : connected G B)
    (hl : ∀ Q, pathOn G B Q → Q.length ≤ d) :
    2*(countIn G B + 1) ≤ d * card B := by
  obtain ⟨x,hx⟩ := hc.1
  obtain ⟨P,hp⟩ := getLongest G hx
  have he := egPath hp
  have hw := Nat.mul_le_mul_right (card B) (hl P hp.1)
  by_cases h : 2 ≤ card B
  · omega
  have h1 : 0 < card B := List.length_pos_of_mem (vertexMem.mpr hx)
  have ht : P.length ≤ card B := by
    rw [← cardList hp.1.2.1]
    exact cardMono hp.1.2.2.1
  rw [show card B = 1 by omega,Nat.mul_one] at he ⊢
  omega

theorem pathPartLower (hp : PathPart c m T G S p) : m ≤ p := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨hm,hn,hq,_⟩ := hp.trial.1
  have hsum := pathPartitionSum hp.internal (U := allV n) (d := m-1)
    hp.internal.1.1 (fun _ h => h)
    (fun x => iff_of_true trivial (hp.internal.1.2.2.1 x)) (by
      intro B hB
      exact pathPartEG (by omega) (hp.internal.2.2.1 _ hB)
        (fun Q hQ => Nat.le_trans (hp.longest B hB Q hQ) (by omega)))
  rw [countAllEdges,cardAll] at hsum
  have hq' : L m n + 2 ≤ UsesColors c := by rw [hq];exact Nat.le_max_right _ _
  have hc := internalCount hp.internal
  have hf := hp.few
  have hlo : 2*(L m n+4) ≤ (m-1)*n := by omega
  have he := linearIdentity (by omega) hn
  have hd := twiceChoose (m-1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 3+k-1 = k+2 by omega] at hd he hlo
  rw [show 3+k-2 = k+1 by omega] at he
  have hmul := Nat.mul_le_mul_left k hn
  grind

theorem pathPartJoin (hp : PathPart c m T G S p)
    {B : VSet n} {Q : WalkList n} (hB : B ∈ T) (hneq : B ≠ S) (hQ : pathOn G B Q) :
    p + Q.length < 2*m := by
  obtain ⟨P,hP,hp'⟩ := hp.path
  let a := P.getLast hP.1
  let b := Q.head hQ.1
  have ha : S a := hP.2.2.1 _ (List.getLast_mem hP.1)
  have hb : B b := hQ.2.2.1 _ (List.head_mem hQ.1)
  have ht := hp.internal.1
  have hdis := ht.2.2.2 S hp.part B hB hneq.symm
  obtain ⟨e,he⟩ := pairExists (x := a) (y := b) (fun h => hdis a ha (h.symm ▸ hb))
  have hm : e ∈ edgeBetween a b := by simp [he]
  have hc : crossing T e := by
    rintro ⟨A,hA,h1,h2⟩
    have hax : A a ∧ A b := by
      have := pairVertices hm
      grind
    by_cases h : A = S
    · subst A
      exact hdis b hax.2 hb
    exact ht.2.2.2 A hA S hp.part h a hax.1 ha
  obtain ⟨R,hr,hg⟩ := extendRainbow hp.internal.2.1
  have hi : subgraph G (swapIn c R e) := by
    intro f hf
    refine Or.inr ⟨hg f hf,?_⟩
    intro heq
    exact (hp.internal.2.2.2.1 f hf).2 ((memColors _).mpr ⟨e,hc,heq.symm⟩)
  have hpath : pathOn (swapIn c R e) (allV n) (P++Q) := by
    refine ⟨by simp [hP.1],List.nodup_append.mpr ⟨hP.2.1,hQ.2.1,?_⟩,fun _ _ => trivial,?_⟩
    · rintro i hi j hj rfl
      exact hdis i (hP.2.2.1 i hi) (hQ.2.2.1 i hj)
    exact linkJoin (fun f h => hi f (hP.2.2.2 _ h)) (fun f h => hi f (hQ.2.2.2 _ h))
      (List.getLast?_eq_some_getLast hP.1) (List.head?_eq_some_head hQ.1) ⟨e,hm,Or.inl rfl⟩
  apply Nat.lt_of_not_ge
  intro h
  have hm' := hp.trial.1.1
  exact hp.trial.1.2.2.2 (repCopy (exchange hr e) (copyPath
    (pathLengthDown hpath (by omega) (by rw [List.length_append,hp'];exact h))))

theorem pathPartRange (hp : PathPart c m T G S p) :
    m ≤ p ∧ p ≤ 2*m-2 ∧
    ∀ B ∈ T, B ≠ S → ∀ Q, pathOn G B Q → Q.length ≤ 2*m-1-p := by
  refine ⟨pathPartLower hp,?_,?_⟩
  · have hf := hp.few
    obtain ⟨B,hB⟩ := List.exists_mem_of_length_pos (l := T.erase S)
      (by rw [List.length_erase_of_mem hp.part];omega)
    obtain ⟨hneq,hB⟩ := hp.internal.1.1.mem_erase_iff.mp hB
    obtain ⟨b,hb⟩ := hp.internal.1.2.1 _ hB
    have h := pathPartJoin hp hB hneq (pathSingleton G hb)
    simp only [List.length_singleton] at h
    omega
  intro B hB hneq Q hQ
  have := pathPartJoin hp hB hneq hQ
  omega

theorem pathFullLinear {b : Nat} (hm : 3 ≤ m) (hn : 2*m ≤ n)
    (hb : 2*m-1 ≤ b) (hle : b ≤ n) :
    h b (2*m-2) ((2*m-2-1)/2) + (n-b) ≤ L m n := by
  have hi := linearIdentity (by omega) hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 3+k ≤ b by omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hle
  have hv := twiceChoose (k+3)
  have hw := twiceChoose (k+2)
  unfold h
  rw [show (2*(3+k)-2-1)/2=k+1 by omega,show 2*(3+k)-2-(k+1)=k+3 by omega,
    show b+(k+1)-(2*(3+k)-2)=j by omega,show n-b=r by omega]
  rw [show 3+k-1=k+2 by omega,show 3+k-2=k+1 by omega] at hi
  have hid : chooseTwo (k+3)+(k+1)*j+(k+1)*r = L (3+k) n := by
    rw [hr,hj] at hi
    grind
  rw [Nat.succ_mul k r] at hid
  omega

theorem fullPathPart (hp : PathPart c m T G S p) (he : p = 2*m-2) :
    (card S = p → denseCore G m) ∧
    (p < card S → UsesColors c ≤ max (C m) (L m n)) := by
  obtain ⟨hm,hn,hq,_⟩ := hp.trial.1
  have hhigh : n ≤ 4*m-6 := by
    have ht := hp.trial.2
    unfold pathStart pairStart at ht
    split at ht <;> omega
  have hlo := (pathPartRange hp).2.2
  have hos := pathOutsideSum hp (d := 2) (by
    intro B hB hne
    apply pathPartEG (by decide) (hp.internal.2.2.1 _ hB)
    intro Q hQ
    have := hlo B hB hne Q hQ
    omega)
  have hall := pathPartCount hp
  constructor
  · intro h
    refine ⟨S,h.trans he,?_⟩
    unfold missing
    rw [h,he]
    unfold pathColors C at hq
    omega
  intro hsp
  have hle := cardLe S
  have hconn := hp.internal.2.2.1 _ hp.part
  have hb := connectedPathBound hconn (p := p) (by omega) (by omega)
    (by
      rintro ⟨Q,hQ,hL⟩
      have := hp.longest S hp.part Q hQ
      omega)
  rw [he] at hb
  have h1 : h (card S) (2*m-2) 1 + (n-card S) ≤ C m + 1 := by
    unfold h C
    rw [show 2*m-2-1=2*m-3 by omega,show 2*m-2=2*m-3+1 by omega,nextChoose]
    omega
  have h2 := pathFullLinear hm hn (b := card S) (by omega) hle
  omega

/-- The induced graph on S has a center adjacent to all other vertices and independent leaves. -/
def star (G : Graph n) (S : VSet n) :=
  ∃ v, S v ∧ (∀ x, S x → x ≠ v → adj G x v) ∧ independent G (without S v)

theorem starFourPath {a b x y : Fin n} (ha : S a) (hb : S b) (hx : S x) (hy : S y)
    (hab : adj G a b) (hbx : adj G b x) (hxy : adj G x y)
    (hax : a ≠ x) (hay : a ≠ y) (hby : b ≠ y) : hasPath G S 4 := by
  have hu := pathPrepend (pathSingleton G hy) rfl hxy hx (by simp [adjNe hxy])
  have hv := pathPrepend hu rfl hbx hb (by simp [adjNe hbx,hby])
  exact ⟨_,pathPrepend hv rfl hab ha (by simp [adjNe hab,hax,hay]),rfl⟩

theorem starEdgeCount (hs : star G S) : countIn G S = card S-1 := by
  obtain ⟨v,hv,ha,hi⟩ := hs
  have he : induced G S = fun e => incident e v ∧ without S v (other v e) := by
    funext e
    apply propext
    constructor
    · rintro ⟨hg,h⟩
      have hn := e.property
      have hinc : incident e v := by
        apply Classical.byContradiction
        intro h'
        apply hi e _ hg
        unfold incident at h'
        unfold endsIn at h
        unfold endsIn without
        grind
      refine ⟨hinc,?_⟩
      unfold other without
      unfold incident at hinc
      unfold endsIn at h
      split <;> grind
    rintro ⟨hinc,hu⟩
    have h := adjSym (ha _ hu.1 hu.2)
    refine ⟨edgeOfAdj h e (by simp [onEdges,recover hinc]),?_⟩
    have hn := e.property
    unfold endsIn
    unfold incident at hinc
    unfold without other at hu
    grind
  rw [countIn,he,starCount v _ (by simp [without])]
  have := removeOneCard hv
  omega

theorem longestThreeStar (hg : connected G S) (hs : 3 < card S)
    (hp : hasPath G S 3) (hn : ¬ hasPath G S 4) :
    star G S ∧ countIn G S = card S-1 := by
  obtain ⟨P,hp',hl⟩ := hp
  obtain ⟨a,v,b,rfl⟩ : ∃ a v b, P = [a,v,b] := by
    match P with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl
    | [a,v,b] => exact ⟨_,_,_,rfl⟩
  have ha := hp'.2.2.1 a (by simp [verts])
  have hv := hp'.2.2.1 v (by simp [verts])
  have hb := hp'.2.2.1 b (by simp [verts])
  have hab : a ≠ b := by have := hp'.2.1;simp at this;grind
  have hav := indexAdj (P := [a,v,b]) (i := 0) (x := a) (y := v) (G := G) hp'.2.2.2 hp'.2.1 rfl rfl
  have hvb := indexAdj (P := [a,v,b]) (i := 1) (x := v) (y := b) (G := G) hp'.2.2.2 hp'.2.1 rfl rfl
  have hsub : inside S (fun x => x = v ∨ adj G x v) := by
    apply propagate (T := fun x => x = v ∨ adj G x v) hg hv (Or.inl rfl)
    intro x y hx hsx hsy hxy
    rcases hx with rfl|h
    · exact Or.inr (adjSym hxy)
    by_cases h1 : v = y
    · exact Or.inl h1.symm
    by_cases h2 : a = y
    · exact Or.inr (h2 ▸ hav)
    by_cases h3 : b = y
    · exact Or.inr (h3 ▸ adjSym hvb)
    apply False.elim
    apply hn
    by_cases h4 : a = x
    · exact starFourPath hb hv hsx hsy (adjSym hvb) (adjSym h) hxy (by grind) h3 h1
    exact starFourPath ha hv hsx hsy hav (adjSym h) hxy h4 h2 h1
  have hull (x : Fin n) (hx : S x) (hnx : x ≠ v) := (hsub x hx).resolve_left hnx
  suffices h : star G S from ⟨h,starEdgeCount h⟩
  refine ⟨v,hv,hull,?_⟩
  rintro e ⟨⟨hx,hxv⟩,⟨hy,hyv⟩⟩ he
  have hh : ∃ z, S z ∧ z ≠ v ∧ z ≠ e.val.1 ∧ z ≠ e.val.2 := by
    apply Classical.byContradiction
    intro h
    have hle : card S ≤ 3 := lenSubset (distinctVertices S) (r := [v,e.val.1,e.val.2])
      (fun i hi => by have := vertexMem.mp hi;grind)
    omega
  obtain ⟨z,hz,hzv,hzx,hzy⟩ := hh
  exact hn (starFourPath hz hv hx hy (hull z hz hzv) (adjSym (hull _ hx hxv))
    (edgeAdj he) hzx hzy hyv.symm)

theorem shorterCliqueEstimate {b : Nat} (hm : 3 ≤ m) (hn : n ≤ pathStart m)
    (hb : b ≤ n) (hp : p ≤ b) (hpm : m ≤ p) (hl : p < 2*m-2) :
    2*(chooseTwo p + (b-p)) + (2*m-2-p+1)*(n-b) ≤ 2*C m + 2 := by
  let j := 2*m-2-p
  have h1 : 1 ≤ j := by unfold j;omega
  have h2 : j ≤ m-2 := by unfold j;omega
  have ht : 2*(n-p) ≤ m+3+2*j := by
    unfold pathStart pairStart at hn
    unfold j
    split at hn <;> omega
  have hb' := Nat.mul_le_mul_right (b-p) (show 2 ≤ j+1 by omega)
  have hs : (j+1)*(n-b)+(j+1)*(b-p) = (j+1)*(n-p) := by
    rw [← Nat.mul_add,show n-b+(b-p) = n-p by omega]
  have hu := Nat.mul_le_mul_left (j+1) ht
  rw [Nat.mul_left_comm (j+1) 2] at hu
  have hpos : 0 ≤ ((j : Int)-1)*(7*(m : Int)-19-4*j) := by
    by_cases h : j = 1
    · simp [h]
    exact Int.mul_nonneg (by omega) (by omega)
  have twice (k : Nat) : 2*(chooseTwo k : Int) = (k : Int)*k-k := by
    have hh := twiceChoose k
    rw [← Int.natCast_mul]
    omega
  have hgap : 4*(C m : Int)+4 - (4*(chooseTwo p : Int)+
      (((j+1)*(m+3+2*j) : Nat) : Int)) =
      6*(m : Int)-14 + ((j : Int)-1)*(7*(m : Int)-19-4*j) := by
    unfold C j
    simp only [Int.natCast_add,Int.natCast_mul]
    rw [show (4 : Int) = 2*2 by decide,Int.mul_assoc 2 2,Int.mul_add,twice,
      Int.mul_assoc 2 2,twice,Int.natCast_sub (show p ≤ 2*m-2 by omega),
      Int.natCast_sub (show 2 ≤ 2*m by omega),Int.natCast_mul]
    grind
  change 2*(chooseTwo p + (b-p)) + (j+1)*(n-b) ≤ 2*C m + 2
  omega

theorem shorterLinearEstimate {b : Nat} (hm : 3 ≤ m) (hn : 2*m ≤ n)
    (hb : b ≤ n) (hp : p ≤ b) (hpm : m ≤ p) (hl : p < 2*m-2) :
    2*h b p ((p-1)/2) + (2*m-2-p+1)*(n-b) ≤ 2*L m n := by
  let z := (p-1)/2
  have hh := hLinearIdentity (b := b) (k := p) (z := z) hp (by unfold z;omega)
  have ht := hLinearMono (b := b) (z := z) (w := m-2) (by unfold z;omega) (by omega)
  rw [show m-2+1 = m-1 by omega] at ht
  have hc : chooseTwo (p-2*z) ≤ 1 := by
    have : p-2*z = 1 ∨ p-2*z = 2 := by unfold z;omega
    rcases this with h|h <;> rw [h] <;> decide
  have ho := Nat.mul_le_mul_right (n-b) (show 2*m-2-p+1 ≤ 2*(m-2) by omega)
  rw [Nat.mul_assoc] at ho
  have ha : (m-2)*b+(m-2)*(n-b) = (m-2)*n := by
    rw [← Nat.mul_add,show b+(n-b) = n by omega]
  have hli := linearIdentity (by omega) hn
  change 2*h b p z + _ ≤ 2*L m n
  omega

theorem shorterPathPart (hp : PathPart c m T G S p) (hm : m ≤ p) (hl : p < 2*m-2) :
    2*(countIn G (outside S) + crossCount c T + 1) ≤ (2*m-2-p+1)*(n-card S) ∧
    UsesColors c ≤ max (C m) (L m n) := by
  have ht := hp.trial.1.1
  have hn := hp.trial.1.2.1
  have hparts := (pathPartRange hp).2.2
  have hout : 2*(countIn G (outside S)+crossCount c T+1) ≤ (2*m-2-p+1)*(n-card S) := by
    apply pathOutsideSum hp
    intro B hb hne
    apply pathPartEG (by omega) (hp.internal.2.2.1 _ hb)
    intro Q hQ
    have := hparts B hb hne Q hQ
    omega
  refine ⟨hout,?_⟩
  have hq := pathPartCount hp
  have hs : p ≤ card S := by
    obtain ⟨Q,hQ,rfl⟩ := hp.path
    rw [← cardList hQ.2.1]
    exact cardMono hQ.2.2.1
  have h1 := shorterCliqueEstimate ht hp.trial.2 (cardLe S) hs hm hl
  have h2 := shorterLinearEstimate ht hn (cardLe S) hs hm hl
  by_cases he : p = card S
  · have he' : countIn G S ≤ chooseTwo (card S) := by
      rw [← cliqueCount S]
      exact lenSubset (edgeListNodup _) (r := edges (endsIn S))
        fun e h => (memEdges e).mpr ((memEdges e).mp h).2
    rw [← he] at he'
    omega
  have hn' : ¬ hasPath G S (p+1) := by
    rintro ⟨Q,hQ,hlen⟩
    have := hp.longest S hp.part Q hQ;omega
  have hc := hp.internal.2.2.1 S hp.part
  by_cases h3 : p = 3
  · subst p
    have hstar := (longestThreeStar hc (by omega) hp.path hn').2
    rw [show chooseTwo 3 = 3 by decide] at h1
    omega
  have hconn := connectedPathBound hc (by omega) (by omega) hn'
  have hcl : h (card S) p 1 ≤ chooseTwo p + (card S-p) := by
    have hs' := nextChoose (p-1)
    rw [show p-1+1 = p by omega] at hs'
    unfold h
    rw [Nat.one_mul]
    omega
  omega

theorem sizeMono {H : Graph n} (hs : subgraph G H) : size G ≤ size H :=
  lenSubset (edgeListNodup G) (r := edges H) fun e he => (memEdges e).mpr (hs e ((memEdges e).mp he))

theorem pathConnected (ht : initialTrial c m) : connectedRep c := by
  apply Classical.byContradiction
  intro h
  have ⟨⟨hm,hn,hq,hf⟩,_⟩ := ht
  obtain ⟨T,R,hr,_,hc,_⟩ := badPartition (by omega) h
  have hex : ∃ k S, S ∈ T ∧ hasPath R S k := by
    obtain ⟨S,hs,hx⟩ := hr.1.2.2.1 ⟨0,by omega⟩
    exact ⟨1,S,hs,[_],pathSingleton R hx,rfl⟩
  obtain ⟨p,⟨S,hs,hp⟩,hmax⟩ := attain (fun k => ∃ S, S ∈ T ∧ hasPath R S k) n hex (by
    rintro _ ⟨_,_,q,hq,rfl⟩;rw [← cardList hq.2.1];exact cardLe _)
  have hpart : PathPart c m T R S p :=
    ⟨ht,hr,hc,hs,hp,fun B hB q hq => hmax _ ⟨B,hB,q,hq,rfl⟩⟩
  obtain ⟨hl,hu,_⟩ := pathPartRange hpart
  unfold pathColors at hq
  by_cases he : p = 2*m-2
  · obtain ⟨h1,h2⟩ := fullPathPart hpart he
    have hle : p ≤ card S := by
      obtain ⟨q,hq,rfl⟩ := hp
      rw [← cardList hq.2.1];exact cardMono hq.2.2.1
    by_cases ha : card S = p
    · obtain ⟨X,hX,hd⟩ := h1 ha
      obtain ⟨H,hH,hsub⟩ := extendRainbow hr.2.1
      have h' : countIn R X ≤ countIn H X :=
        sizeMono fun e h => ⟨hsub e h.1,h.2⟩
      apply hf
      apply denseCorePath hm hn hH (by omega)
      exact ⟨X,hX,by unfold missing at *;omega⟩
    have := h2 (by omega)
    omega
  have := (shorterPathPart hpart hl (by omega)).2
  omega

-- Exceptional case m = 3, n = 6 in Appendix A.
/-- A graph without a spanning path in which adding any missing edge creates one. -/
def pathMaximal (G : Graph n) :=
  ¬ hasPath G (allV n) n ∧
    ∀ e, ¬ G e → hasPath (fun f => G f ∨ f = e) (allV n) n

theorem sixCountPair {R : Graph 6} {B : VSet 6} (he : size R = 8) (hb : card B = 4)
    (hl : ∀ v, B v → deg R v ≤ 2) {x y : Fin 6} (hx : B x) (hy : B y) (h : y ≠ x) :
    3 + countIn R B ≤ deg R x + deg R y := by
  have hs := sixCountStep (R := R) hx
  have ht := sixCountStep (R := R) (B := without B x) (x := y) ⟨hy,h⟩
  have hi := sixCount (R := R) (B := without (without B x) y) (k := 2)
    (fun v hv => hl v hv.1.1)
  have hj := removeOneCard hx
  have hk := removeOneCard (X := without B x) (x := y) ⟨hy,h⟩
  have hu := sixCliqueCap R (outside B)
  rw [show card (outside B) = 2 by have := cardOutside B; omega] at hu
  have : chooseTwo 2 = 1 := by decide
  omega

theorem sixBoth {R : Graph 6} {B : VSet 6} (hb : card B = 4)
    {x : Fin 6} (hd : 2 ≤ deg R x) (hu : ∀ y, B y → ¬adj R x y) :
    ∀ a, outside B a → adj R x a := by
  intro a ha
  apply Classical.byContradiction
  intro h
  have hh := cardStrict (S := neighbors R x) (T := outside B)
    (fun y hy hyb => hu y hyb hy) ha h
  have := cardOutside B
  unfold deg at hd
  omega

theorem sixHead {R : Graph 6} {B : VSet 6} (he : size R = 8) (hb : card B = 4)
    (hl : ∀ v, B v → deg R v ≤ 2) (hi : countIn R B ≤ 1) :
    ∃ x y, B x ∧ B y ∧ y ≠ x ∧
      (∀ z, B z → z ≠ x → z ≠ y → ∀ a, outside B a → adj R z a) ∧
      ((adj R x y ∧ ∃ a, outside B a ∧ adj R y a) ∨ ∀ a, outside B a → adj R y a) := by
  by_cases h : countIn R B = 1
  · obtain ⟨e,heq⟩ := List.length_eq_one_iff.mp (show (edges (induced R B)).length = 1 from h)
    have hm : induced R B e := (memEdges _).1 (by simp [heq])
    let x := e.val.1
    let y := e.val.2
    have hx : B x := hm.2.1
    have hy : B y := hm.2.2
    have hxy : adj R x y := edgeAdj hm.1
    have hn := (adjNe hxy).symm
    have hun : ∀ z, B z → ∀ u, B u → adj R z u → (z = x ∧ u = y) ∨ (z = y ∧ u = x) := by
      rintro z hz u hu ⟨f,hf,hg⟩
      have hv := pairVertices hf
      have : f ∈ edges (induced R B) := (memEdges _).2 ⟨hg, by unfold endsIn; grind⟩
      simp [heq] at this
      unfold x y
      grind
    refine ⟨x,y,hx,hy,hn,?_, Or.inl ⟨hxy,?_⟩⟩
    · intro z hz hz1 hz2
      apply sixBoth hb
      · have := sixCountPair he hb hl hx hz hz1
        have := hl x hx
        omega
      · intro u hu hg
        have := hun z hz u hu hg
        grind
    · have hd : 2 ≤ deg R y := by
        have := sixCountPair he hb hl hx hy hn
        have := hl x hx
        omega
      have hm' := removeOneCard (X := neighbors R y) (x := x) (adjSym hxy)
      unfold deg at hd
      obtain ⟨u,hu,hux⟩ := cardPos (S := without (neighbors R y) x) (by omega)
      exact ⟨u,fun hb' => by have := hun y hy u hb' hu; grind,hu⟩
  · have hz : countIn R B = 0 := by omega
    have ha : ∀ x, B x → 2 ≤ deg R x → ∀ a, outside B a → adj R x a := by
      intro x hx hd
      apply sixBoth hb hd
      rintro u hu ⟨f,hf,hg⟩
      have hv := pairVertices hf
      have hm : f ∈ edges (induced R B) := (memEdges _).2 ⟨hg,by unfold endsIn; grind⟩
      have hl' := List.length_pos_of_mem hm
      change 0 < countIn R B at hl'
      omega
    have hx : ∃ x, B x ∧ ∀ y, B y → y ≠ x → 2 ≤ deg R y := by
      by_cases hp : ∃ x, B x ∧ deg R x < 2
      · obtain ⟨x,hx,hd⟩ := hp
        refine ⟨x,hx,fun y hy hn => ?_⟩
        have := sixCountPair he hb hl hx hy hn
        omega
      · obtain ⟨x,hx⟩ := cardPos (S := B) (by omega)
        exact ⟨x,hx,fun y hy _ => Nat.le_of_not_lt (fun hd => hp ⟨y,hy,hd⟩)⟩
    obtain ⟨x,hx,hd⟩ := hx
    obtain ⟨y,hy,hn⟩ := cardPos (S := without B x) (by have := removeOneCard hx; omega)
    exact ⟨x,y,hx,hy,hn,fun z hz hz' _ => ha z hz (hd z hz hz'),Or.inr (ha y hy (hd y hy hn))⟩

theorem sixTail {d : Coloring 6} {R : Graph 6} (hr : rep d R) {B : VSet 6}
    {x y z w a b : Fin 6} (hx : B x) (hy : B y) (hz : B z) (hw : B w)
    (ha : outside B a) (hb : outside B b) (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) (hba : b ≠ a)
    (hxy : adj R x y) (hya : adj R y a) (hza : adj R z a)
    (hzb : adj R z b) (hwb : adj R w b) :
    HasRainbowCopy d [6] := by
  unfold outside at ha hb
  apply repCopy hr
  apply copyPath (S := allV 6)
  refine ⟨[x,y,a,z,b,w],?_,rfl⟩
  have hp := pathSingleton R (S := allV 6) (x := w) trivial
  have hq := pathPrepend hp rfl (adjSym hwb) trivial (by simp; grind)
  have ht := pathPrepend hq rfl hzb trivial (by simp; grind)
  have hu := pathPrepend ht rfl (adjSym hza) trivial (by simp; grind)
  have hv := pathPrepend hu rfl hya trivial (by simp; grind)
  exact pathPrepend hv rfl hxy trivial (by simp; grind)

theorem sixSwap {d : Coloring n} {R : Graph n} (hr : rep d R) {B : VSet n}
    (e : Edge n) {x y a b : Fin n} (hx : B x) (hy : B y) (ha : outside B a)
    (hb : outside B b) (hxa : adj R x a) (hyb : adj R y b) (hne : x ≠ y ∨ a ≠ b) :
    adj (swapIn d R e) x a ∨ adj (swapIn d R e) y b := by
  obtain ⟨f,hf,hg⟩ := hxa
  obtain ⟨p,hp,hq⟩ := hyb
  by_cases h : d f ≠ d e
  · exact Or.inl ⟨f,hf,Or.inr ⟨hg,h⟩⟩
  refine Or.inr ⟨p,hp,Or.inr ⟨hq,fun h' => ?_⟩⟩
  have he := repInject hr.1 hg hq ((Classical.not_not.mp h).trans h'.symm)
  have h1 := pairVertices hf
  have h2 := pairVertices hp
  unfold outside at ha hb
  grind

theorem sixLowFour {d : Coloring 6} {R : Graph 6} (hr : rep d R) (he : size R = 8)
    {B : VSet 6} (hb : card B = 4) (hl : ∀ v, B v → deg R v ≤ 2) (hi : countIn R B ≤ 1) :
    HasRainbowCopy d [6] := by
  obtain ⟨x,y,hx,hy,hyx,hfull,hcases⟩ := sixHead he hb hl hi
  have hc : card (outside B) = 2 := by have := cardOutside B; omega
  have hrem : ∀ a, outside B a → ∃ b, outside B b ∧ b ≠ a := by
    intro a ha
    exact cardPos (S := without (outside B) a) (by have := removeOneCard ha; omega)
  have h1 := removeOneCard hx
  have h2 := removeOneCard (X := without B x) (x := y) ⟨hy,hyx⟩
  obtain ⟨z,hz⟩ := cardPos (S := without (without B x) y) (by omega)
  obtain ⟨w,hw⟩ := cardPos (S := without (without (without B x) y) z)
    (by have := removeOneCard hz; omega)
  obtain ⟨⟨hz,hzx⟩,hzy⟩ := hz
  obtain ⟨⟨⟨hw,hwx⟩,hwy⟩,hwz⟩ := hw
  have hz' := hfull z hz hzx hzy
  have hw' := hfull w hw hwx hwy
  rcases hcases with ⟨hxy,a,ha,hya⟩ | hy'
  · obtain ⟨b,hb,hba⟩ := hrem a ha
    exact sixTail hr hx hy hz hw ha hb hyx hzx hzy hwx hwy hwz hba
      hxy hya (hz' a ha) (hz' b hb) (hw' b hb)
  obtain ⟨a,ha⟩ := cardPos (S := outside B) (by omega)
  obtain ⟨b,hb,hba⟩ := hrem a ha
  obtain ⟨e,he⟩ := pairExists hyx.symm
  let G := swapIn d R e
  have hxy : adj G x y := ⟨e,by simp [he],Or.inl rfl⟩
  have hrep := exchange hr e
  have fo : ∀ u v, outside B u → outside B v → v ≠ u →
      adj G y u → adj G z v → adj G w v → HasRainbowCopy d [6] := by
    intro u v hu hv hvu hyu hzv hwv
    rcases sixSwap hr e hz hw hu hu (hz' u hu) (hw' u hu) (Or.inl hwz.symm) with hzu|hwu
    · exact sixTail hrep hx hy hz hw hu hv hyx hzx hzy hwx hwy hwz hvu hxy hyu hzu hzv hwv
    · exact sixTail hrep hx hy hw hz hu hv hyx hwx hwy hzx hzy hwz.symm hvu hxy hyu hwu hwv hzv
  by_cases h : adj G y a ∧ adj G z b ∧ adj G w b
  · exact fo a b ha hb hba h.1 h.2.1 h.2.2
  have hg : ∀ u, B u → (∀ c, outside B c → adj R u c) → u ≠ y → adj G u a := by
    intro u hu hf huy
    have h1' := sixSwap hr e hu hy ha ha (hf a ha) (hy' a ha) (Or.inl huy)
    have h2' := sixSwap hr e hu hz ha hb (hf a ha) (hz' b hb) (Or.inr hba.symm)
    have h3' := sixSwap hr e hu hw ha hb (hf a ha) (hw' b hb) (Or.inr hba.symm)
    apply Classical.byContradiction
    intro hn
    exact h ⟨h1'.resolve_left hn,h2'.resolve_left hn,h3'.resolve_left hn⟩
  have hyb : adj G y b := by
    have h1' := sixSwap hr e hy hy hb ha (hy' b hb) (hy' a ha) (Or.inr hba)
    have h2' := sixSwap hr e hy hz hb hb (hy' b hb) (hz' b hb) (Or.inl hzy.symm)
    have h3' := sixSwap hr e hy hw hb hb (hy' b hb) (hw' b hb) (Or.inl hwy.symm)
    apply Classical.byContradiction
    intro hn
    exact h ⟨h1'.resolve_left hn,h2'.resolve_left hn,h3'.resolve_left hn⟩
  exact fo b a hb ha hba.symm hyb (hg z hz hz' hzy) (hg w hw hw' hwy)

-- Stability and equality.
/-- Vertices of degree one in the restriction to S. -/
def leaves (G : Graph n) (S : VSet n) : VSet n := fun v => S v ∧ degreeIn G S v = 1

theorem coneSize (G : Graph n) : size (cone G) = size G + n := by
  let I : Graph (n+1) := fun e => cone G e ∧ ¬ incident e (Fin.last n)
  let J : Graph (n+1) := fun e => incident e (Fin.last n)
  have hj : size J = n := by
    let S : VSet (n+1) := fun x => x ≠ Fin.last n
    have hs : card S = n := by
      have ho : card (outside S) = 1 :=
        lenAgree (distinctVertices _) (r := [Fin.last n]) (by simp)
          (by intro x;simp [outside,S])
      have := cardOutside S
      omega
    have he : J = (fun e => incident e (Fin.last n) ∧ S (other (Fin.last n) e)) := by
      funext e
      apply propext
      refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
      have hlt := e.property
      unfold S other
      split <;> omega
    rw [he,starCount _ S (by simp [S]),hs]
  have hi : size I = size G := by
    unfold size
    rw [← List.length_map (f := coneEdge) (as := edges G)]
    refine lenAgree (edgeListNodup _) (mappedDistinct (edgeListNodup _) ?_) ?_
    · intro x _ y _ h
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.castSucc_inj.mp (congrArg (fun e : Edge (n+1) => e.val.1) h)
      · exact Fin.castSucc_inj.mp (congrArg (fun e : Edge (n+1) => e.val.2) h)
    intro e
    rw [memEdges,List.mem_map]
    constructor
    · rintro ⟨hc,hn⟩
      obtain ⟨x,hx⟩ := conePullVertex (x := e.val.1) (fun h => hn (Or.inl h.symm))
      obtain ⟨y,hy⟩ := conePullVertex (x := e.val.2) (fun h => hn (Or.inr h.symm))
      let f : Edge n := ⟨(x,y),by
        have h := e.property
        rw [← hx,← hy] at h
        exact h⟩
      have hf : coneEdge f = e := Subtype.ext (Prod.ext hx hy)
      exact ⟨f,(memEdges _).mpr ((coneOldEdge f).mp (hf.symm ▸ hc)),hf⟩
    rintro ⟨f,hf,rfl⟩
    exact ⟨(coneOldEdge f).mpr ((memEdges _).mp hf),fun hi =>
      hi.elim (fun h => coneNotLast f.val.1 h.symm) (fun h => coneNotLast f.val.2 h.symm)⟩
  rw [splitSize (cone G) I J _ (fun _ h => h.2),hi,hj]
  intro e
  by_cases h : incident e (Fin.last n)
  · exact ⟨fun _ => Or.inr h,fun _ => Or.inl h⟩
  exact ⟨fun he => Or.inl ⟨he,h⟩,fun he => (he.resolve_right h).1⟩

theorem coneDropLast (hg : connected G (allV n)) :
    connected (cone G) (without (allV (n+1)) (Fin.last n)) := by
  obtain ⟨a,_⟩ := hg.1
  refine ⟨⟨a.castSucc,trivial,coneNotLast a⟩,?_⟩
  intro x y hx hy
  obtain ⟨u,rfl⟩ := conePullVertex hx.2
  obtain ⟨v,rfl⟩ := conePullVertex hy.2
  obtain ⟨p,hp,h1,h2⟩ := hg.2 u v trivial trivial
  refine ⟨p.map Fin.castSucc,⟨by simp [hp.1],mappedDistinct hp.2.1
    (fun _ _ _ _ he => Fin.castSucc_inj.mp he),?_,?_⟩,
    by simp [h1],by simp [h2]⟩
  · intro z hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨trivial,coneNotLast w⟩
  intro e he
  unfold pathGraph onEdges at he
  rw [coneEdgePath] at he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact (coneOldEdge f).mpr (hp.2.2.2 _ hf)

theorem coneShortPath (hm : 4 ≤ m) (hp : ¬hasPath G (allV n) (2*m))
    {p : WalkList (n+1)} (hd : p.Nodup) (hl : linked (cone G) p)
    (hx : Fin.last n ∉ p) : p.length < 2*m := by
  obtain ⟨q,rfl⟩ := conePullWalk hx
  rw [List.length_map]
  apply Nat.lt_of_not_ge
  intro h
  apply hp
  apply pathLengthDown _ (by omega) h
  refine ⟨by intro he; simp [he] at h;omega,?_,fun _ _ => trivial,?_⟩
  · simpa [List.Nodup,List.pairwise_map,Ne,Fin.castSucc_inj] using hd
  intro e he
  apply (coneOldEdge e).mp
  apply hl
  unfold pathGraph onEdges
  rw [coneEdgePath]
  exact List.mem_map.mpr ⟨e,he,rfl⟩

theorem coneBound (hg : connected G (allV n)) (hn : 2*m ≤ n) (hm : 4 ≤ m)
    (hp : ¬ hasPath G (allV n) (2*m)) :
    twoConnected (cone G) (allV (n+1)) ∧ circBelow (cone G) (allV (n+1)) (2*m+1) ∧
      size (cone G) = size G+n := by
  refine ⟨⟨by rw [cardAll];omega,coneConnectedLast G trivial,?_⟩,?_,coneSize G⟩
  · intro x _
    by_cases h : Fin.last n = x
    · subst x
      exact coneDropLast hg
    exact coneConnectedLast G ⟨trivial,h⟩
  intro p h
  by_cases hx : Fin.last n ∈ p
  · obtain ⟨q,hq,he,h1⟩ := cycleStart h hx
    obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp h1
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hq.2.1
    have hl := (linkSplit (P := [Fin.last n]) (Q := r) hq.2.2.2).2
    have := coneShortPath hm hp hd hl hn
    rw [he.length_eq,List.length_cons]
    omega
  have := coneShortPath hm hp h.2.1 (openCycle h).1.2.2.2 hx
  omega

theorem bipartDeleteOne (G : Graph n) (ha : apart X Y) (hx : X x) :
    size (bipart G X Y) ≤ size (bipart G (without X x) Y) + card Y := by
  let J : Graph n := fun e => bipart G X Y e ∧ incident e x
  have hj : subgraph J (fun e => incident e x ∧ Y (other x e)) := by
    intro e h
    refine ⟨h.2,?_⟩
    have hy := ha _ hx
    have he := h.1.2
    have hi := h.2
    unfold incident at hi
    unfold other
    split <;> grind
  have hs := sizeMono hj
  rw [starCount x Y (ha _ hx)] at hs
  have hd : ∀ e, bipart G (without X x) Y e → ¬incident e x := by
    intro e h
    have hy := ha _ hx
    unfold bipart without at h
    unfold incident
    grind
  rw [splitSize (bipart G X Y) (bipart G (without X x) Y) J _
    (fun e h hh => hd e h hh.2)]
  · exact Nat.add_le_add_left hs _
  intro e
  unfold J bipart without incident
  grind

theorem sixConeAdj (G : Graph n) (x : Fin n) : adj (cone G) x.castSucc (Fin.last n) := by
  obtain ⟨e,he⟩ := pairExists (coneNotLast x)
  have hm : e ∈ edgeBetween x.castSucc (Fin.last n) := by simp [he]
  exact ⟨e,hm,Or.inl (pairEnds hm).2.1⟩

theorem sixConeLink {G : Graph n} {p : WalkList n} (h : linked G p) :
    linked (cone G) (p.map Fin.castSucc) := by
  intro e he
  unfold pathGraph onEdges at he
  rw [coneEdgePath] at he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact (coneOldEdge f).mpr (h _ hf)

theorem sixConeDegree (G : Graph n) (x : Fin n) :
    deg G x + 1 ≤ deg (cone G) x.castSucc := by
  let L := (vertices (neighbors G x)).map Fin.castSucc
  have hd : (Fin.last n :: L).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,mappedDistinct (distinctVertices _) (fun _ _ _ _ h => Fin.castSucc_inj.mp h)⟩
    intro h
    obtain ⟨u,_,hu⟩ := List.mem_map.mp h
    exact coneNotLast u hu
  have hs : (Fin.last n :: L).length ≤ deg (cone G) x.castSucc := by
    apply lenSubset hd (r := vertices (neighbors (cone G) x.castSucc))
    intro v hv
    apply vertexMem.mpr
    rcases List.mem_cons.mp hv with rfl|hv
    · exact sixConeAdj G x
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨e,he,hg⟩ := vertexMem.mp hu
    obtain ⟨f,hf⟩ := pairExists (show x.castSucc ≠ u.castSucc by
      exact fun h => adjNe (G := G) ⟨e,he,hg⟩ (Fin.castSucc_inj.mp h))
    have hm : f ∈ edgeBetween x.castSucc u.castSucc := by simp [hf]
    refine ⟨f,hm,Or.inr ?_⟩
    rcases pairVertices hm with h|h
    · exact ⟨x,u,h.1,h.2,e,he,hg⟩
    · exact ⟨u,x,h.1,h.2,adjSym ⟨e,he,hg⟩⟩
  simpa [L,deg,card,vertices] using hs

theorem sixConeNo {G : Graph n} (hn : 0 < n) (hp : ¬hasPath G (allV n) n)
    {x y : Fin (n+1)} {P : WalkList (n+1)} (hd : P.Nodup) (he : linked (cone G) P)
    (hl : P.length = n+1) (hx : P.head? = some x) (hy : P.getLast? = some y)
    (hm : Fin.last n ∈ P) : deg (cone G) x + deg (cone G) y < n+1 := by
  apply Nat.lt_of_not_ge
  intro hs
  have hc : component (cone G) (allV (n+1)) (allV (n+1)) :=
    ⟨fun _ h => h,coneConnectedLast G trivial,fun _ _ _ _ _ => trivial⟩
  have hh : longest (cone G) (allV (n+1)) P := by
    refine ⟨⟨by intro h; simp [h] at hm,hd,fun _ _ => trivial,he⟩,?_⟩
    intro q hq
    rw [hl,← cardList hq.2.1]
    exact cardLe _
  obtain ⟨Q,i,j,hq,heq,hi,hj,ha⟩ := closeLongest hc hh hx hy (by omega)
  obtain ⟨T,ht,het,hfirst⟩ := longestRotate hq hi hj ha (heq.mem_iff.mp hm)
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hfirst
  obtain ⟨htn,htd⟩ := List.nodup_cons.mp ht.1.2.1
  have htl := (linkSplit (P := [Fin.last n]) (Q := t) ht.1.2.2.2).2
  have htlen : t.length = n := by
    rw [heq.length_eq,het.length_eq,List.length_cons] at hl
    omega
  obtain ⟨q,rfl⟩ := conePullWalk htn
  rw [List.length_map] at htlen
  apply hp
  refine ⟨q,⟨by intro h; simp [h] at htlen; omega,?_,fun _ _ => trivial,?_⟩,htlen⟩
  · simpa [List.Nodup,List.pairwise_map,Ne,Fin.castSucc_inj] using htd
  intro e eh
  apply (coneOldEdge e).mp
  apply htl
  unfold pathGraph onEdges
  rw [coneEdgePath]
  exact List.mem_map.mpr ⟨e,eh,rfl⟩

theorem sixConeCombine {G : Graph n} {x y : Fin n} {U V : WalkList n} (hn : 0 < n)
    (hp : ¬hasPath G (allV n) n) (hd : (U ++ V).Nodup) (hl : (U ++ V).length = n)
    (hx : U.getLast? = some x) (hy : V.head? = some y) (hu : linked G U) (hv : linked G V) :
    deg G x + deg G y + 2 < n+1 := by
  let A := U.reverse.map Fin.castSucc
  let B := V.reverse.map Fin.castSucc
  have hnd := List.nodup_append.mp hd
  have h1 : linked (cone G) A := sixConeLink (linkReverse hu hnd.1)
  have h2 : linked (cone G) B := sixConeLink (linkReverse hv hnd.2.1)
  have h3 : linked (cone G) [Fin.last n] :=
    (pathSingleton (cone G) (S := allV (n+1)) (x := Fin.last n) trivial).2.2.2
  obtain ⟨u,hu'⟩ : ∃ u, U.head? = some u := by
    cases U with
    | nil => simp at hx
    | cons u _ => exact ⟨u,rfl⟩
  obtain ⟨v,hv'⟩ : ∃ v, V.getLast? = some v := by
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hy
    exact ⟨_,List.getLast?_eq_some_getLast (by simp)⟩
  have hb : linked (cone G) (Fin.last n :: B) :=
    linkJoin h3 h2 rfl (by simp [List.head?_reverse,hv']) (adjSym (sixConeAdj G v))
  have he := linkJoin h1 hb (by simp [A,List.getLast?_reverse,hu']) rfl (sixConeAdj G u)
  let P := A ++ Fin.last n :: B
  have hp' : P.Nodup := by
    have ha : A.Nodup := mappedDistinct ((List.reverse_perm U).nodup_iff.mpr hnd.1)
      (fun _ _ _ _ h => Fin.castSucc_inj.mp h)
    have hb' : B.Nodup := mappedDistinct ((List.reverse_perm V).nodup_iff.mpr hnd.2.1)
      (fun _ _ _ _ h => Fin.castSucc_inj.mp h)
    refine List.nodup_append.mpr ⟨ha,List.nodup_cons.mpr ⟨?_,hb'⟩,?_⟩
    · intro h
      obtain ⟨i,_,hi⟩ := List.mem_map.mp h
      exact coneNotLast i hi
    · intro i hi j hj
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      rcases List.mem_cons.mp hj with rfl|hj
      · exact coneNotLast a
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      exact fun h => hnd.2.2 a (List.mem_reverse.mp ha) b (List.mem_reverse.mp hb) (Fin.castSucc_inj.mp h)
  have hx' : P.head? = some x.castSucc := by simp [P,A,List.head?_append,List.head?_reverse,hx]
  have hy' : P.getLast? = some y.castSucc := by
    rw [show P = (A ++ [Fin.last n]) ++ B by simp [P], List.getLast?_append]
    simp [B,List.getLast?_reverse,hy]
  have hl' : P.length = n+1 := by simp [P,A,B]; simp at hl; omega
  have hh := sixConeNo hn hp hp' he hl' hx' hy' (by simp [P])
  have := sixConeDegree G x
  have := sixConeDegree G y
  omega

theorem sixNonedge {G : Graph 6} (hh : pathMaximal G)
    {x y : Fin 6} (hne : x ≠ y) (hna : ¬adj G x y) : deg G x + deg G y ≤ 4 := by
  obtain ⟨e,he⟩ := pairExists hne
  have hm : e ∈ edgeBetween x y := by simp [he]
  obtain ⟨P,hp,hl⟩ := hh.2 e (fun h => hna ⟨e,hm,h⟩)
  have hmem : e ∈ pathEdges P := by
    apply Classical.byContradiction
    intro hn
    apply hh.1
    exact ⟨P,⟨hp.1,hp.2.1,hp.2.2.1, fun f hf => (hp.2.2.2 f hf).resolve_right
      (by rintro rfl; exact hn hf)⟩,hl⟩
  obtain ⟨i,u,v,hu,hv,hpair⟩ := edgeIndex hmem
  obtain ⟨U,V,rfl,h1,h2⟩ := indexSplit hu hv
  have hd := List.nodup_append.mp hp.2.1
  have hlink := linkSplit (P := U) (Q := V) hp.2.2.2
  have ha : linked G U := by
    intro f hf
    apply (hlink.1 f hf).resolve_right
    rintro rfl
    exact hd.2.2 v (pathEnds hf _ (pairEnds hpair).2.1) v (List.mem_of_head? h2) rfl
  have hb : linked G V := by
    intro f hf
    apply (hlink.2 f hf).resolve_right
    rintro rfl
    exact hd.2.2 u (List.mem_of_getLast? h1) u (pathEnds hf _ (pairEnds hpair).1) rfl
  have hs := sixConeCombine (by decide) hh.1 hp.2.1 hl h1 h2 ha hb
  have hxy := pairVertices hm
  have huv := pairVertices hpair
  have : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by grind
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem sixClosure {R H : Graph 6} (hc : connected R (allV 6)) (he : size R = 8)
    (hr : subgraph R H) (hh : pathMaximal H) :
    denseCore R 3 ∨ ∃ B, card B = 4 ∧ (∀ v, B v → deg R v ≤ 2) ∧ countIn R B ≤ 1 := by
  have hmono : ∀ x, deg R x ≤ deg H x := by
    intro x
    apply cardMono
    rintro v ⟨f,hf,hg⟩
    exact ⟨f,hf,hr f hg⟩
  by_cases h : ∃ x y, x ≠ y ∧ ¬adj H x y ∧ 3 ≤ deg H x
  · left
    obtain ⟨x,y,hxy,hna,hd⟩ := h
    have hy : 1 ≤ deg H y := by
      have hu : ∃ z, adj R y z := by
        apply Classical.byContradiction
        intro hn
        have hp := propagate (T := fun z => z = y) (x := y) hc trivial rfl
          (by rintro i j rfl _ _ hij; exact (hn ⟨j,hij⟩).elim)
        exact hxy (hp x trivial)
      obtain ⟨z,hz⟩ := hu
      have hm := removeOneCard (X := neighbors R y) (x := z) hz
      have hh' := hmono y
      unfold deg at *
      omega
    have hb := sixNonedge hh hxy hna
    let L := without (outside (neighbors H x)) x
    have hl : card L = 2 := by
      have h1 := cardOutside (neighbors H x)
      have h2 := removeOneCard (X := outside (neighbors H x)) (x := x)
        (fun ha => adjNe ha rfl)
      unfold L
      unfold deg at *
      omega
    have hu : ∀ v, L v → deg R v ≤ 1 := by
      intro v hv
      have hh' := sixNonedge hh hv.2.symm hv.1
      have := hmono v
      omega
    have hs := sixCount hu
    have ht : card (outside L) = 4 := by have := cardOutside L; omega
    refine ⟨outside L,ht,?_⟩
    unfold missing
    rw [ht,show chooseTwo 4 = 6 by decide]
    omega
  right
  have hk : ∃ e, ¬ H e := by
    apply Classical.byContradiction
    intro hn
    apply hh.1
    refine ⟨List.finRange 6,⟨?_,List.nodup_finRange _,fun _ _ => trivial,?_⟩,List.length_finRange⟩
    · intro heq
      have := List.length_finRange (n := 6)
      simp [heq] at this
    · intro e _
      exact Classical.byContradiction (fun hne => hn ⟨e,hne⟩)
  obtain ⟨e,hne⟩ := hk
  let x := e.val.1
  let y := e.val.2
  have hxy : x ≠ y := by have := e.property; unfold x y; omega
  have hna : ¬ adj H x y := by
    intro ha
    apply hne
    apply edgeOfAdj ha
    unfold onEdges x y edgeBetween
    rw [dite_eq_left e.property]
    exact List.mem_singleton.mpr rfl
  have hdx : deg H x ≤ 2 := Nat.le_of_not_lt (fun hd => h ⟨x,y,hxy,hna,hd⟩)
  let D := outside (neighbors H x)
  have hd : 4 ≤ card D := by
    have := cardOutside (neighbors H x)
    unfold D
    unfold deg at hdx
    omega
  let B := verts ((vertices D).take 4)
  have hb : card B = 4 := by
    unfold B
    rw [cardList ((distinctVertices D).sublist (List.take_sublist 4 _)),List.length_take]
    exact Nat.min_eq_left hd
  have hl : ∀ v, B v → deg R v ≤ 2 := by
    intro v hv
    have hv' : D v := vertexMem.mp (List.mem_of_mem_take hv)
    apply Nat.le_trans (hmono v)
    by_cases hvx : v = x
    · exact hvx.symm ▸ hdx
    exact Nat.le_of_not_lt (fun hh' => h ⟨v,x,hvx,fun hv => hv' (adjSym hv),hh'⟩)
  refine ⟨B,hb,hl,?_⟩
  have hs := sixCount hl
  have hc' := sixCliqueCap R (outside B)
  rw [show card (outside B) = 2 by have := cardOutside B; omega,show chooseTwo 2 = 1 by decide] at hc'
  omega



theorem pathSix : antiRamsey 6 [6] ≤ 7 := by
  apply (threshold _ _ _).mpr
  intro d h
  apply Classical.byContradiction
  intro hn
  have ht : initialTrial d 3 := ⟨⟨by decide,by decide,h,hn⟩,by decide⟩
  obtain ⟨R,hr,hc⟩ := pathConnected ht
  have he : size R = 8 := (repSize hr).trans h
  have hp : ¬ hasPath R (allV 6) 6 := fun h => hn (repCopy hr (copyPath h))
  obtain ⟨q,⟨H,hs,hf,rfl⟩,hmax⟩ := attain
    (fun k => ∃ H, subgraph R H ∧ ¬ hasPath H (allV 6) 6 ∧ size H = k)
    (size (complete 6)) ⟨_,R,fun _ h => h,hp,rfl⟩ (by
      rintro _ ⟨H,_,_,rfl⟩;exact sizeMono (fun _ _ => trivial))
  have hh : pathMaximal H := by
    refine ⟨hf,?_⟩
    intro e hne
    apply Classical.byContradiction
    intro hneg
    let J : Graph 6 := fun f => H f ∨ f = e
    have hle := hmax _ ⟨J,fun f hf => Or.inl (hs f hf),hneg,rfl⟩
    have hlt : size H < size J := by
      apply lenSubset (List.nodup_cons.mpr ⟨fun h => hne ((memEdges e).mp h),edgeListNodup H⟩)
        (r := edges J)
      intro f h
      exact (memEdges f).mpr ((List.mem_cons.mp h).elim Or.inr (fun g => Or.inl ((memEdges f).mp g)))
    omega
  rcases sixClosure hc he hs hh with hd|⟨B,hb,hl,hi⟩
  · exact hn (denseCorePath (m := 3) (by decide) (by decide) hr (by rw [h];decide) hd)
  exact hn (sixLowFour hr he hb hl hi)

theorem coneCrossPull {A B : VSet (n+1)} (ha : ¬A (Fin.last n)) (hb : ¬B (Fin.last n)) :
    size (bipart (cone G) A B) ≤
      size (bipart G (fun x => A x.castSucc) (fun y => B y.castSucc)) := by
  unfold size
  rw [← List.length_map (f := coneEdge) (as := edges (bipart G _ _))]
  apply lenSubset (edgeListNodup _)
  intro e he
  have hh := (memEdges e).mp he
  have h1 : e.val.1 ≠ Fin.last n := by
    have hx := hh.2
    grind
  have h2 : e.val.2 ≠ Fin.last n := by
    have hx := hh.2
    grind
  obtain ⟨x,hx⟩ := conePullVertex h1
  obtain ⟨y,hy⟩ := conePullVertex h2
  let f : Edge n := ⟨(x,y),by
    have h := e.property
    rw [← hx,← hy] at h
    exact h⟩
  have hf : coneEdge f = e := Subtype.ext (Prod.ext hx hy)
  rw [← hf] at hh
  exact List.mem_map.mpr ⟨f,(memEdges _).mpr ⟨(coneOldEdge f).mp hh.1,hh.2⟩,hf⟩

theorem coneCrossCard {A : VSet (n+1)} (ha : ¬A (Fin.last n)) :
    card (n := n) (fun x => A x.castSucc) = card A := by
  let T : VSet n := fun x => A x.castSucc
  have hd := mappedDistinct (f := Fin.castSucc) (distinctVertices T)
    (fun _ _ _ _ he => Fin.castSucc_inj.mp he)
  have hl := lenAgree hd (distinctVertices A) (by
    intro x
    induction x using Fin.lastCases with
    | last => simp [ha,coneNotLast]
    | cast i => simp [T,Fin.castSucc_inj])
  rw [List.length_map] at hl
  exact hl

theorem coneCrossDrop {A B : VSet (n+1)} {z : Fin (n+1)}
    (ha : apart A B) (hz : A z) (h1 : ¬without A z (Fin.last n)) (h2 : ¬B (Fin.last n)) :
    ∃ X Y : VSet n, apart X Y ∧ card X+1 = card A ∧ card Y = card B ∧
      size (bipart (cone G) A B) ≤ size (bipart G X Y) + card B := by
  refine ⟨fun x => without A z x.castSucc,fun y => B y.castSucc,fun _ hx => ha _ hx.1,
    ?_,coneCrossCard h2,?_⟩
  · rw [coneCrossCard h1]
    have hd : (z :: vertices (without A z)).Nodup := by
      simp [without,distinctVertices]
    have hl := lenAgree hd (distinctVertices A) (by
      intro x
      simp [without]
      grind)
    exact hl
  exact Nat.le_trans (bipartDeleteOne _ ha hz)
    (Nat.add_le_add_right (coneCrossPull h1 h2) _)

theorem coneBipartite (hm : 4 ≤ m) (hr : rep c G)
    (hb : nearBipartite (cone G) (allV (n+1)) m (m+1) (m-3)) :
    HasRainbowCopy c [2*m] := by
  obtain ⟨A,B,_,_,ha,hA,hB,he⟩ := hb
  by_cases hx : A (Fin.last n)
  · obtain ⟨X,Y,hxy,hX,hY,hs⟩ :=
      coneCrossDrop (G := G) ha hx (fun h => h.2 rfl) (ha _ hx)
    apply nearBipartitePath (by omega) hr
    refine ⟨X,Y,fun _ _ => trivial,fun _ _ => trivial,hxy,by omega,by omega,?_⟩
    rw [show m*(m+1) = (m-1)*(m+1)+(m+1) by
      rw [← Nat.succ_mul,show (m-1).succ = m by omega]] at he
    omega
  have hz : ∃ z, B z ∧ ¬without B z (Fin.last n) := by
    by_cases h : B (Fin.last n)
    · exact ⟨_,h,fun hh => hh.2 rfl⟩
    obtain ⟨z,hz⟩ := cardPos (S := B) (by omega)
    exact ⟨z,hz,fun hh => h hh.1⟩
  obtain ⟨z,hz,ho⟩ := hz
  obtain ⟨X,Y,hxy,hX,hY,hs⟩ := coneCrossDrop (G := G) (A := B) (B := A)
    (fun _ hb ha' => ha _ ha' hb) hz ho hx
  rw [bipartFlip (cone G) B A] at hs
  rw [Nat.mul_succ] at he
  obtain ⟨P,hp,hl⟩ := balancedCycle (G := G) (t := m) (by omega)
    hxy (by omega) (by omega) (by omega)
  have hc : cycleOn G (allV n) P :=
    ⟨hp.1,hp.2.1,fun _ _ => trivial,fun e h => (hp.2.2.2 e h).1⟩
  exact repCopy hr (copyPath ⟨P,(openCycle hc).1,hl⟩)

theorem inducedUniverse (G : Graph n) : induced G (allV n) = G := by
  funext e
  simp [induced,endsIn,allV]

theorem coneStarCore (hm : 4 ≤ m) (hn : 2*m ≤ n)
    (hh : inH (cone G) (allV (n+1)) (2*m+1) 2) :
    ∃ S : VSet n, card S = 2*m-2 ∧ ∃ a, S a ∧
      ∀ e, G e → ¬endsIn S e → incident e a := by
  obtain ⟨A,B,hab,_,ha,hb,hg⟩ := hh
  rw [inducedUniverse] at hg
  have hlast : A (Fin.last n) := by
    obtain ⟨e,he⟩ := outsidePair (S := B) (by omega)
    have hx : ∃ x, ¬B x ∧ x ≠ Fin.last n := by
      by_cases hx : e.val.1 = Fin.last n
      · have h := e.property
        exact ⟨e.val.2,he.2,by omega⟩
      exact ⟨e.val.1,he.1,hx⟩
    obtain ⟨x,ho,hx⟩ := hx
    obtain ⟨f,hf⟩ := pairExists hx
    have h : f ∈ edgeBetween x (Fin.last n) := by simp [hf]
    have hk := hg f (Or.inl (pairEnds h).2.1)
    have ha' : ¬A x := fun h => ho (hab x h)
    unfold kopylovGraph endsIn meets at hk
    rcases pairVertices h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp_all
  let T : VSet n := fun x => A x.castSucc
  let S : VSet n := fun x => B x.castSucc
  have ht : card T = 1 := by have := conePullCard A hlast;change card T+1 = card A at this;omega
  have hs : card S = 2*m-2 := by
    have := conePullCard B (hab _ hlast)
    change card S+1 = card B at this
    omega
  obtain ⟨a,ha⟩ := cardPos (S := T) (by omega)
  have hu (x : Fin n) (hx : T x) : a = x := by
    apply Classical.byContradiction
    intro h
    have hl : 2 ≤ card T := lenSubset (l := [a,x]) (r := vertices T) (by simp [h])
      (by intro v hv; simp at hv; rcases hv with rfl|rfl <;> simp [*])
    omega
  refine ⟨S,hs,a,hab _ ha,?_⟩
  intro e he ho
  let f : Edge (n+1) := ⟨(e.val.1.castSucc,e.val.2.castSucc),e.property⟩
  have hk := hg f (Or.inr ⟨_,_,rfl,rfl,edgeAdj he⟩)
  rcases hk with h|h|h
  · exact False.elim (ho h)
  · exact Or.inl (hu _ h)
  · exact Or.inr (hu _ h)

theorem coneLeaves (hg : connected G (allV n)) (hn : 2 ≤ n)
    {a : Fin n} (ha : S a) (he : ∀ e, G e → ¬endsIn S e → incident e a) :
    card (outside S) ≤ card (leaves G (allV n)) := by
  apply cardMono
  intro x hx
  have hc : ∃ y, adj G x y := by
    apply Classical.byContradiction
    intro h
    have hs := propagate hg (x := x) (T := fun z => z = x) trivial rfl
      (by rintro i j rfl _ _ hi; exact False.elim (h ⟨_,hi⟩))
    have hle : card (allV n) ≤ 1 :=
      lenSubset (distinctVertices _) (r := [x]) fun z _ => List.mem_singleton.mpr (hs z trivial)
    rw [cardAll] at hle
    omega
  have hu (y : Fin n) (hy : adj G x y) : y = a := by
    obtain ⟨e,hm,hg⟩ := hy
    have ho : ¬ endsIn S e := by
      intro hh
      apply hx
      rcases (pairEnds hm).1 with h|h
      · rw [h];exact hh.1
      · rw [h];exact hh.2
    rcases (pairEnds hm).2.2 a (he e hg ho) with h|h
    · exact False.elim (hx (h ▸ ha))
    exact h.symm
  obtain ⟨y,hy⟩ := hc
  refine ⟨trivial,?_⟩
  unfold degreeIn
  rw [inducedUniverse]
  apply lenAgree (distinctVertices (neighbors G x)) (r := [y]) (by simp)
  intro z
  rw [vertexMem,List.mem_singleton]
  exact ⟨fun hz => (hu z hz).trans (hu y hy).symm,fun h => h.symm ▸ hy⟩

theorem coneCoreCount {a : Fin n} (ha : S a)
    (he : ∀ e, G e → ¬endsIn S e → incident e a) :
    size G ≤ countIn G S + card (outside S) := by
  let J : Graph n := fun e => G e ∧ ¬endsIn S e
  have hs : subgraph J (fun e => incident e a ∧ outside S (other a e)) := by
    intro e hj
    have hi := he e hj.1 hj.2
    refine ⟨hi,?_⟩
    intro h
    apply hj.2
    unfold other at h
    split at h
    · rename_i he
      exact ⟨he ▸ ha,h⟩
    rename_i he
    exact ⟨h,(hi.resolve_left he) ▸ ha⟩
  have hl := sizeMono hs
  rw [starCount a (outside S) (fun h => h ha)] at hl
  rw [splitSize G (induced G S) J (by intro e;unfold induced J;grind)
    (fun _ h hj => hj.2 h.2)]
  exact Nat.add_le_add_left hl _

theorem strictStability (ht : initialTrial c m) (hm : 4 ≤ m) (hr : rep c G)
    (hg : connected G (allV n)) (hs : stability (n+1) (2*m+1) < size (cone G)) :
    nearBipartite (cone G) (allV (n+1)) m (m+1) (m-3) ∨
    (n-2*m+2 ≤ card (leaves G (allV n)) ∧ denseCore G m) := by
  obtain ⟨_,hn,hq,hp⟩ := ht.1
  have hc := coneBound hg hn hm (fun h => hp (repCopy hr (copyPath h)))
  have hl : 2*m+1 ≤ card (allV (n+1)) := by rw [cardAll];omega
  have hx : stability (card (allV (n+1))) (2*m+1) < countIn (cone G) (allV (n+1)) := by
    unfold countIn
    rw [inducedUniverse,cardAll]
    exact hs
  have hf := fklvStability hc.1 hl (by omega) (by omega) hc.2.1 hx
  unfold stability at hx
  rw [show (2*m+1-1)/2 = m by omega] at hf hx
  rcases hf with hb|hb
  · right
    obtain ⟨S,hS,a,ha,he⟩ := coneStarCore hm hn hb
    have hsp := cardOutside S
    constructor
    · have := coneLeaves hg (by omega) ha he
      omega
    refine ⟨S,hS,?_⟩
    have hsize := coneCoreCount ha he
    rw [repSize hr,hq] at hsize
    unfold pathColors C at hsize
    have ht' := ht.2
    unfold pathStart pairStart at ht'
    rw [ite_eq_right (show m ≠ 3 by omega)] at ht'
    unfold missing
    rw [hS]
    omega
  left
  exact fklvDense hm hl hb (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hx)

theorem stabilityLinear (hm : 4 ≤ m) (hn : 2*m ≤ n) :
    h (n+1) (2*m+1) (m-1) = L m n+2+n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hl := linearIdentity (by omega) hn
  unfold h
  rw [show 4+k-1=k+3 by omega, show 2*(4+k)+1-(k+3)=k+6 by omega,
      show 2*(4+k)+t+1+(k+3)-(2*(4+k)+1)=k+3+t by omega]
  rw [show 4+k-1=k+3 by omega,show 4+k-2=k+2 by omega] at hl
  have h1 := twiceChoose (k+3)
  have h2 := twiceChoose (k+6)
  grind

theorem stabilityThreshold (hm : 4 ≤ m) (hn : 2*m ≤ n)
    (he : pathColors m n+n ≤ stability (n+1) (2*m+1)) :
    5*m-3 ≤ 2*n ∧ pathColors m n = L m n+2 ∧
      pathColors m n+n = stability (n+1) (2*m+1) := by
  have hd := differenceC (by omega) hn
  have hs : stability (n+1) (2*m+1) =
      max (chooseTwo (2*m-2)+3*(n+4-(2*m+1))) (L m n+2+n) := by
    unfold stability
    rw [show (2*m+1-1)/2 = m by omega,stabilityLinear hm hn]
    unfold h
    rw [show 2*m+1-3=2*m-2 by omega]
  rw [hs] at he ⊢
  unfold pathColors C at *
  by_cases ht : 5*m-3 ≤ 2*n
  · have hh := Nat.mul_le_mul_left (m-4) ht
    rw [show m-2 = m-4+2 by omega, Nat.add_mul,Nat.add_mul] at hd
    omega
  have hh := Nat.mul_lt_mul_of_pos_left (show 2*n < 5*m-3 by omega) (show 0 < m-2 by omega)
  omega

theorem onlyEquality (ht : initialTrial c m) (hm : 4 ≤ m) :
    equalityTrial c m ∧ 2*m < n ∧ UsesColors c+n = stability (n+1) (2*m+1) := by
  obtain ⟨R,hr,hg⟩ := pathConnected ht
  obtain ⟨_,hn,hq,hp⟩ := ht.1
  have hc := coneBound hg hn hm (fun h => hp (repCopy hr (copyPath h)))
  have he : pathColors m n+n ≤ stability (n+1) (2*m+1) := by
    apply Nat.le_of_not_gt
    intro hs
    rcases strictStability ht hm hr hg (by rw [hc.2.2,repSize hr,hq]; exact hs) with hb|⟨_,hd⟩
    · exact hp (coneBipartite hm hr hb)
    exact hp (denseCorePath (by omega) hn hr (by rw [hq];exact Nat.le_max_left _ _) hd)
  obtain ⟨h1,h2,h3⟩ := stabilityThreshold hm hn he
  exact ⟨⟨ht,hm,h1,hq.trans h2⟩,by omega,by rw [hq,h3]⟩

/-- An edge whose endpoints have at most m − 4 common neighbors. -/
def thinEdge (G : Graph n) (m : Nat) (x y : Fin n) := adj G x y ∧ common G x y ≤ m-4

theorem contractOld {u v : Fin n} (hu : u ≠ y) (hv : v ≠ y) (h : adj G u v) :
    adj (contract G x y) u v := by
  obtain ⟨e,he,hg⟩ := h
  exact ⟨e,he,fun h => ((pairEnds he).2.2 y h).elim
    (fun h => hu h.symm) (fun h => hv h.symm),Or.inl hg⟩

theorem contractRedirect {v : Fin n} (hxy : x ≠ y) (hv : v ≠ x) (h : adj G y v) :
    adj (contract G x y) x v := by
  obtain ⟨e,he⟩ := pairExists hv.symm
  have hm : e ∈ edgeBetween x v := by simp [he]
  refine ⟨e,hm,fun h' => ((pairEnds hm).2.2 y h').elim
    (fun h' => hxy h'.symm) (adjNe h),Or.inr ?_⟩
  rcases pairVertices hm with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨h1,h2.symm ▸ h⟩
  · exact Or.inr ⟨h2,h1.symm ▸ adjSym h⟩

theorem contractConnected (hg : connected G (allV n)) (hxy : x ≠ y) :
    connected (contract G x y) (without (allV n) y) := by
  let B := without (allV n) y
  obtain ⟨D,⟨hd,hc,hs⟩,hx⟩ := componentAt (contract G x y) (S := B) (x := x) ⟨trivial,hxy⟩
  have hu := propagate hg (T := fun z => z = y ∨ D z) (x := x) trivial (Or.inr hx) (by
    intro i j hi _ _ h
    by_cases hj : j = y
    · exact Or.inl hj
    right
    rcases hi with rfl|hi
    · by_cases he : j = x
      · exact he.symm ▸ hx
      exact hs _ _ hx ⟨trivial,hj⟩ (contractRedirect hxy he h)
    exact hs _ _ hi ⟨trivial,hj⟩ (contractOld (hd _ hi).2 hj h))
  have he : D = B := by
    funext i
    exact propext ⟨hd i,fun h => (hu i trivial).resolve_left h.2⟩
  rw [he] at hc
  exact hc

theorem inducedContract (G : Graph n) (x y : Fin n) :
    induced (contract G x y) (without (allV n) y) = contract G x y := by
  funext e
  simp only [induced,contract,incident,endsIn,without,allV]
  grind

/-- Neighbors of y acquired by x when contracting the edge xy. -/
def redirected (G : Graph n) (x y : Fin n) : VSet n :=
  fun z => adj G y z ∧ z ≠ x ∧ ¬adj G x z

theorem contractPartition (G : Graph n) (x y : Fin n) (hxy : x ≠ y) :
    ∀ e, contract G x y e ↔ (G e ∧ ¬incident e y) ∨
      (incident e x ∧ redirected G x y (other x e)) := by
  intro e
  by_cases h : x = e.val.1
  · subst x
    have ha := e.property
    have hn : e.val.1 ≠ e.val.2 := by omega
    have hh : G e ↔ adj G e.val.1 e.val.2 := ⟨fun h => edgeAdj h,
      fun h => edgeOfAdj h e (by simp [onEdges,edgeBetween,e.property])⟩
    have ht : adj G y e.val.2 → y ≠ e.val.2 := fun h => adjNe h
    simp only [contract,incident,redirected,other]
    grind
  by_cases h' : x = e.val.2
  · subst x
    have hh : G e ↔ adj G e.val.2 e.val.1 := ⟨fun h => adjSym (edgeAdj h),
      fun h => edgeOfAdj (adjSym h) e (by simp [onEdges,edgeBetween,e.property])⟩
    have ht : adj G y e.val.1 → y ≠ e.val.1 := fun h => adjNe h
    have hs : adj G e.val.1 y ↔ adj G y e.val.1 := ⟨adjSym,adjSym⟩
    simp only [contract,incident,redirected,other,ite_eq_right h]
    grind
  unfold contract incident
  grind

theorem contractCount (he : adj G x y) :
    size G ≤ size (contract G x y) + common G x y + 1 ∧
    card (redirected G x y) + 1 ≤ deg G y := by
  let I : Graph n := fun e => G e ∧ ¬incident e y
  let U : VSet n := fun z => adj G x z ∧ adj G y z
  let T := redirected G x y
  have hn : ¬T x := fun h => h.2.1 rfl
  have hs := splitSize (contract G x y) I (fun e => incident e x ∧ T (other x e))
    (contractPartition G x y (adjNe he)) (by
      rintro e ⟨hg,_⟩ ⟨hx,h⟩
      exact h.2.2 ⟨e,by simp [recover hx],hg⟩)
  rw [starCount _ T hn] at hs
  have hi := splitSize G I (fun e => G e ∧ incident e y) (by intro e;unfold I;grind)
    (fun _ h h' => h.2 h'.2)
  have hv := incidentBound G y
  have hb : deg G y ≤ card T + common G x y + 1 := by
    have hl := lenSubset (distinctVertices (neighbors G y)) (r := x :: vertices T ++ vertices U)
      (by
        intro z hz
        simp only [List.mem_append,List.mem_cons,vertexMem,neighbors,T,redirected,U] at *
        grind)
    rw [List.length_append,List.length_cons] at hl
    exact Nat.le_trans hl (by change card T + 1 + card U ≤ card T + card U + 1;omega)
  constructor
  · change size G ≤ size (contract G x y) + common G x y + 1
    change size (contract G x y) = size I + card T at hs
    omega
  exact lenSubset (List.nodup_cons.mpr ⟨fun h => hn (vertexMem.mp h),distinctVertices T⟩)
    (r := vertices (neighbors G y)) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact vertexMem.mpr (adjSym he)
      exact vertexMem.mpr (vertexMem.mp hz).1)

theorem contractChange (he : adj G x y) (S : VSet n) :
    countIn (contract G x y) S ≤ countIn G S + card (redirected G x y) := by
  let T := redirected G x y
  have hs := lenSubset (edgeListNodup (induced (contract G x y) S))
    (r := edges (induced G S) ++ edges (fun e => incident e x ∧ T (other x e))) (by
      intro e h
      obtain ⟨hg,hS⟩ := (memEdges _).mp h
      rcases (contractPartition G x y (adjNe he) e).mp hg with h|h
      · exact List.mem_append.mpr (.inl ((memEdges _).mpr ⟨h.1,hS⟩))
      exact List.mem_append.mpr (.inr ((memEdges _).mpr h)))
  rw [List.length_append] at hs
  change countIn (contract G x y) S ≤ countIn G S + size (fun e => incident e x ∧ T (other x e)) at hs
  rw [starCount _ _ (fun h => h.2.1 rfl)] at hs
  exact hs

theorem contractOff {P : WalkList n} (hx : x ∉ P)
    (h : linked (contract G x y) P) : linked G P := by
  intro e he
  rcases (h e he).2 with hg | h | h
  · exact hg
  · exact False.elim (hx (pathEnds he x (.inl h.1.symm)))
  · exact False.elim (hx (pathEnds he x (.inr h.1.symm)))

theorem contractTail {P : WalkList n} (h : linked (contract G x y) (x::P))
    (hd : (x::P).Nodup) : ∃ z, (z = x ∨ z = y) ∧ linked G (z::P) := by
  cases P with
  | nil => exact ⟨x,.inl rfl,by simp [linked,subgraph,pathGraph,onEdges,pathEdges]⟩
  | cons v P =>
    have hl := contractOff (List.nodup_cons.mp hd).1 (linkSplit (P := [x]) h).2
    have ht (z : Fin n) (ha : adj G z v) : linked G (z::v::P) :=
      linkJoin (P := [z]) (by simp [linked,subgraph,pathGraph,onEdges,pathEdges]) hl rfl rfl ha
    have ha := indexAdj (i := 0) (x := x) (y := v) h hd rfl rfl
    have hn := adjNe ha
    obtain ⟨e,he,hg⟩ := ha
    rcases hg.2 with hg|hg|hg
    · exact ⟨x,.inl rfl,ht _ ⟨e,he,hg⟩⟩
    · refine ⟨y,.inr rfl,ht _ ?_⟩
      rcases pairVertices he with ⟨_,h2⟩|⟨h1,_⟩
      · exact h2 ▸ hg.2
      exact False.elim (hn (hg.1.symm.trans h1))
    · refine ⟨y,.inr rfl,ht _ ?_⟩
      rcases pairVertices he with ⟨_,h2⟩|⟨h1,_⟩
      · exact False.elim (hn (hg.1.symm.trans h2))
      exact h1 ▸ adjSym hg.2

theorem contractGlue {U V : WalkList n} {z : Fin n}
    (hl : linked G (U++[z])) (hr : linked G (z::V)) (hd : (z::V).Nodup) :
    linked G (U++z::V) := by
  cases V with
  | nil => exact hl
  | cons v V =>
    have ha := indexAdj (i := 0) (x := z) (y := v) hr hd rfl rfl
    have hh := linkJoin hl (linkSplit (P := [z]) hr).2 (by simp) rfl ha
    simpa using hh

theorem contractLift {k : Nat} (hk : 0 < k) (he : adj G x y)
    (hh : hasPath (contract G x y) (without (allV n) y) k) : hasPath G (allV n) k := by
  obtain ⟨P,⟨hne,hd,hs,hp⟩,hl⟩ := hh
  by_cases hx : x ∈ P
  · obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp hx
    have hy : y ∉ U++x::V := fun h => (hs y h).2 rfl
    have hr := (linkSplit hp).2
    have hh : linked (contract G x y) (U++[x]) :=
      (linkSplit (Q := V) (by simpa [linked,List.append_assoc] using hp :
        linked (contract G x y) ((U++[x])++V))).1
    have hu : (U++[x]).Nodup :=
      (List.nodup_append.mp (show ((U++[x])++V).Nodup by simpa using hd)).1
    have hu' : (x::U.reverse).Nodup := by simpa using (List.reverse_perm _).symm.nodup hu
    obtain ⟨z,hz,hzl⟩ := contractTail
      (show linked (contract G x y) (x::U.reverse) by simpa using linkReverse hh hu) hu'
    obtain ⟨w,hw,hwr⟩ := contractTail hr (List.nodup_append.mp hd).2.1
    simp only [List.nodup_append,List.nodup_cons,List.mem_append,List.mem_cons] at hd hy
    have hz' : (z::U.reverse).Nodup := by simp only [List.nodup_cons,List.mem_reverse];grind
    have hw' : (w::V).Nodup := by simp only [List.nodup_cons];grind
    have hzl' : linked G (U++[z]) := by simpa using linkReverse hzl hz'
    by_cases heq : z = w
    · subst z
      exact ⟨U++w::V,⟨by simp,by simp only [List.nodup_append,List.nodup_cons,List.mem_cons];grind,
        fun _ _ => trivial,contractGlue hzl' hwr hw'⟩,by simpa using hl⟩
    have ha : adj G z w := by have hh := adjSym he;grind
    have hs := linkJoin hzl' hwr (by simp) rfl ha
    refine pathLengthDown (P := (U++[z])++w::V) ⟨by simp,?_,fun _ _ => trivial,hs⟩ hk ?_
    · simp only [List.nodup_append,List.nodup_cons,List.mem_append,List.mem_cons,List.not_mem_nil,
        List.nodup_nil]
      grind
    · simp at hl ⊢;omega
  exact ⟨P,⟨hne,hd,fun _ _ => trivial,contractOff hx hp⟩,hl⟩

theorem afterContraction (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (he : thinEdge G m x y) :
    let H := contract G x y
    let B := without (allV n) y
    connected H B ∧ ¬ hasPath H B (2*m) ∧ L m (n-1)+2 < countIn H B ∧
    stability n (2*m+1) < countIn H B + (n-1) := by
  have hm := ht.2.1
  have hn := ht.2.2.1
  have hn' : 2*m ≤ n-1 := by omega
  have hc := (contractCount he.1).1
  have hf := he.2
  rw [repSize hr,ht.2.2.2,linearStep (by omega) (by omega)] at hc
  have hs : L m (n-1)+2 < countIn (contract G x y) (without (allV n) y) := by
    rw [countIn,inducedContract]
    omega
  refine ⟨contractConnected hg (adjNe he.1),fun h => ht.1.1.2.2.2
    (repCopy hr (copyPath (contractLift (by omega) he.1 h))),hs,?_⟩
  have hh := stabilityLinear hm hn'
  rw [show n-1+1 = n by omega] at hh
  unfold stability
  rw [show (2*m+1-1)/2 = m by omega,hh]
  have hd := differenceC (by omega) hn'
  have ht' := Nat.mul_le_mul_left (m-4) (show 5*m-5 ≤ 2*(n-1) by omega)
  rw [show m-2=m-4+2 by omega,Nat.add_mul,Nat.add_mul,
    show 5*m-3=5*m-5+2 by omega,Nat.mul_add,Nat.mul_two] at hd
  unfold C at hd
  unfold h
  rw [show 2*m+1-3=2*m-2 by omega]
  omega

theorem coneAdjCast : adj (cone G) x.castSucc y.castSucc ↔ adj G x y := by
  constructor
  · rintro ⟨e,he,h|⟨u,v,hu,hv,ha⟩⟩
    · exact False.elim (((pairEnds he).2.2 _ h).elim
        (fun h => coneNotLast _ h.symm) (fun h => coneNotLast _ h.symm))
    rcases pairVertices he with ⟨hx,hy⟩|⟨hy,hx⟩
    · rw [Fin.castSucc_inj.mp (hx.symm.trans hu),Fin.castSucc_inj.mp (hy.symm.trans hv)]
      exact ha
    rw [Fin.castSucc_inj.mp (hx.symm.trans hv),Fin.castSucc_inj.mp (hy.symm.trans hu)]
    exact adjSym ha
  intro ha
  obtain ⟨e,he⟩ := pairExists (show x.castSucc ≠ y.castSucc from
    fun h => adjNe ha (Fin.castSucc_inj.mp h))
  have hm : e ∈ edgeBetween x.castSucc y.castSucc := by simp [he]
  refine ⟨e,hm,Or.inr ?_⟩
  rcases pairVertices hm with ⟨hx,hy⟩|⟨hy,hx⟩
  · exact ⟨_,_,hx,hy,ha⟩
  exact ⟨_,_,hy,hx,adjSym ha⟩

theorem coneContractEdge (e : Edge n) :
    contract (cone G) x.castSucc y.castSucc (coneEdge e) ↔ contract G x y e := by
  unfold contract
  rw [coneOldEdge]
  simp [incident,coneEdge,coneAdjCast,Fin.castSucc_inj]

theorem coneContractCount (G : Graph n) (x y : Fin n) :
    size (contract G x y) + (n-1) ≤ size (contract (cone G) x.castSucc y.castSucc) := by
  let H := contract G x y
  let J := contract (cone G) x.castSucc y.castSucc
  obtain ⟨e,he⟩ := pairExists (coneNotLast y)
  have hl := lenSubset (edgeListNodup (cone H)) (r := e :: edges J) (by
    intro f hf
    have h := (memEdges _).mp hf
    by_cases hz : incident f (Fin.last n)
    · by_cases hy : incident f y.castSucc
      · have ht : other y.castSucc f = Fin.last n := by
          have hn := coneNotLast y
          unfold other
          unfold incident at hy hz
          split <;> grind
        have hr := recover hy
        rw [ht,he] at hr
        exact List.mem_cons.mpr (.inl (List.cons.inj hr).1.symm)
      exact List.mem_cons.mpr (.inr ((memEdges _).mpr ⟨hy,.inl (.inl hz)⟩))
    obtain ⟨u,hu⟩ := conePullVertex (fun h' => hz (.inl h'.symm))
    obtain ⟨v,hv⟩ := conePullVertex (fun h' => hz (.inr h'.symm))
    have hlt : u.val < v.val := by
      change u.castSucc.val < v.castSucc.val
      rw [hu,hv];exact f.property
    let g : Edge n := ⟨(u,v),hlt⟩
    have hh : coneEdge g = f := Subtype.ext (Prod.ext hu hv)
    rw [← hh] at h ⊢
    exact List.mem_cons.mpr (.inr ((memEdges _).mpr
      ((coneContractEdge g).mpr ((coneOldEdge g).mp h)))))
  change size (cone H) ≤ size J + 1 at hl
  rw [coneSize] at hl
  change size H + (n-1) ≤ size J
  have := y.isLt
  omega

theorem coneContractConnected {T : VSet (n+1)} (ht : T (Fin.last n))
    (hy : ¬ T y.castSucc) :
    connected (contract (cone G) x.castSucc y.castSucc) T := by
  let J := contract (cone G) x.castSucc y.castSucc
  obtain ⟨B,hb,hx⟩ := componentAt J ht
  have he : T = B := by
    funext v
    apply propext
    refine ⟨fun hv => ?_,hb.1 v⟩
    by_cases h : Fin.last n = v
    · exact h ▸ hx
    obtain ⟨e,he⟩ := pairExists h
    have hm : e ∈ edgeBetween (Fin.last n) v := by simp [he]
    exact hb.2.2 _ _ hx hv (contractOld (coneNotLast y).symm (fun h => hy (h ▸ hv))
      ⟨e,hm,Or.inl (pairEnds hm).1⟩)
  exact he.symm ▸ hb.2.1

theorem coneContractTwo (hg : connected (contract G x y) (without (allV n) y)) (hn : 3 ≤ n) :
    twoConnected (contract (cone G) x.castSucc y.castSucc)
      (without (allV (n+1)) y.castSucc) := by
  have hs := removeOneCard (X := allV (n+1)) (x := y.castSucc) trivial
  rw [cardAll] at hs
  refine ⟨by omega,coneContractConnected ⟨trivial,(coneNotLast y).symm⟩ (fun h => h.2 rfl),?_⟩
  intro z _
  by_cases h : Fin.last n = z
  · subst z
    obtain ⟨a,_,ha⟩ := hg.1
    refine ⟨⟨a.castSucc,⟨trivial,fun h => ha (Fin.castSucc_inj.mp h)⟩,coneNotLast a⟩,?_⟩
    intro i j hi hj
    obtain ⟨u,rfl⟩ := conePullVertex hi.2
    obtain ⟨v,rfl⟩ := conePullVertex hj.2
    obtain ⟨p,hp,h1,h2⟩ := hg.2 u v ⟨trivial,fun h => hi.1.2 (h ▸ rfl)⟩
      ⟨trivial,fun h => hj.1.2 (h ▸ rfl)⟩
    refine ⟨p.map Fin.castSucc,⟨by simp [hp.1],mappedDistinct hp.2.1
      (fun _ _ _ _ he => Fin.castSucc_inj.mp he),?_,?_⟩,
      by simp [h1],by simp [h2]⟩
    · intro w hw
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
      exact ⟨⟨trivial,fun h => (hp.2.2.1 _ hl).2 (Fin.castSucc_inj.mp h)⟩,coneNotLast l⟩
    intro e he
    unfold pathGraph onEdges at he
    rw [coneEdgePath] at he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact (coneContractEdge f).mpr (hp.2.2.2 _ hf)
  exact coneContractConnected ⟨⟨trivial,(coneNotLast y).symm⟩,h⟩ (fun h => h.1.2 rfl)

theorem coneContractCirc (hm : 4 ≤ m)
    (hp : ¬hasPath (contract G x y) (without (allV n) y) (2*m)) :
    circBelow (contract (cone G) x.castSucc y.castSucc)
      (without (allV (n+1)) y.castSucc) (2*m+1) := by
  let J := contract (cone G) x.castSucc y.castSucc
  let B := without (allV (n+1)) y.castSucc
  have short {p : WalkList (n+1)} (hd : p.Nodup) (hl : linked J p)
      (hx : Fin.last n ∉ p) (hs : inside (verts p) B) : p.length < 2*m := by
    obtain ⟨q,rfl⟩ := conePullWalk hx
    rw [List.length_map]
    apply Nat.lt_of_not_ge
    intro h
    apply hp
    apply pathLengthDown _ (by omega) h
    refine ⟨by intro he; simp [he] at h;omega,?_,?_,?_⟩
    · simpa [List.Nodup,List.pairwise_map,Ne,Fin.castSucc_inj] using hd
    · intro w hw
      have h' := hs w.castSucc (List.mem_map.mpr ⟨_,hw,rfl⟩)
      exact ⟨trivial,fun he => h'.2 (he ▸ rfl)⟩
    intro e he
    apply (coneContractEdge e).mp
    apply hl
    unfold pathGraph onEdges
    rw [coneEdgePath]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  intro p h
  have h' : cycleOn J (allV (n+1)) p := ⟨h.1,h.2.1,fun _ _ => trivial,h.2.2.2⟩
  by_cases hx : Fin.last n ∈ p
  · obtain ⟨q,hq,he,h1⟩ := cycleStart h' hx
    obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp h1
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hq.2.1
    have hl := (linkSplit (P := [Fin.last n]) (Q := r) hq.2.2.2).2
    have := short hd hl hn (fun _ hr => h.2.2.1 _ (he.mem_iff.mpr (List.mem_cons.mpr (.inr hr))))
    rw [he.length_eq,List.length_cons]
    omega
  have := short h.2.1 (openCycle h').1.2.2.2 hx h.2.2.1
  omega

theorem contractCore (hm : 4 ≤ m) (hn : 2*m < n)
    (hh : inH (contract (cone G) x.castSucc y.castSucc)
      (without (allV (n+1)) y.castSucc) (2*m+1) 2) :
    ∃ S : VSet n, card S = 2*m-2 ∧ ∃ a, S a ∧
      ∀ e, contract G x y e → ¬endsIn S e → incident e a := by
  obtain ⟨A,B,hab,_,ha,hb,hg⟩ := hh
  rw [inducedContract] at hg
  have hlast : A (Fin.last n) := by
    have hx : ∃ z, ¬B z ∧ z ≠ Fin.last n ∧ z ≠ y.castSucc := by
      apply Classical.byContradiction
      intro h
      have hl : card (allV (n+1)) ≤ card B + 2 := by
        apply lenSubset (distinctVertices _) (r := Fin.last n :: y.castSucc :: vertices B)
        intro z _
        simp only [List.mem_cons,vertexMem]
        grind
      rw [cardAll] at hl
      omega
    obtain ⟨z,ho,hx,hy⟩ := hx
    obtain ⟨f,hf⟩ := pairExists hx
    have h : f ∈ edgeBetween z (Fin.last n) := by simp [hf]
    have hk := hg f ⟨fun hi => ((pairEnds h).2.2 _ hi).elim (fun h => hy h.symm)
      (coneNotLast y),.inl (.inl (pairEnds h).2.1)⟩
    have ha' : ¬A z := fun h => ho (hab z h)
    unfold kopylovGraph endsIn meets at hk
    rcases pairVertices h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp_all
  let T : VSet n := fun x => A x.castSucc
  let S : VSet n := fun x => B x.castSucc
  have ht : card T = 1 := by have := conePullCard A hlast;change card T+1 = card A at this;omega
  have hs : card S = 2*m-2 := by
    have := conePullCard B (hab _ hlast)
    change card S+1 = card B at this
    omega
  obtain ⟨a,ha⟩ := cardPos (S := T) (by omega)
  have hu (x : Fin n) (hx : T x) : a = x := by
    apply Classical.byContradiction
    intro h
    have hl : 2 ≤ card T := lenSubset (l := [a,x]) (r := vertices T) (by simp [h])
      (by intro v hv; simp at hv; rcases hv with rfl|rfl <;> simp [*])
    omega
  refine ⟨S,hs,a,hab _ ha,?_⟩
  intro e he ho
  let f : Edge (n+1) := ⟨(e.val.1.castSucc,e.val.2.castSucc),e.property⟩
  have hk := hg f ((coneContractEdge e).mpr he)
  rcases hk with h|h|h
  · exact False.elim (ho h)
  · exact Or.inl (hu _ h)
  · exact Or.inr (hu _ h)

theorem connectedNeighbor (hg : connected G S) (hn : 2 ≤ card S) (hx : S x) :
    ∃ y, adj G x y := by
  apply Classical.byContradiction
  intro h
  have hs := propagate hg (x := x) (T := fun z => z = x) hx rfl
    (by rintro i j rfl _ _ hi; exact False.elim (h ⟨_,hi⟩))
  have hle : card S ≤ 1 := lenSubset (distinctVertices _) (r := [x])
    fun z hz => List.mem_singleton.mpr (hs z (vertexMem.mp hz))
  omega

theorem contractCoreLeaves (hg : connected (contract G x y) (without (allV n) y))
    (hn : 3 ≤ n) {a : Fin n} (ha : S a)
    (he : ∀ e, contract G x y e → ¬endsIn S e → incident e a) :
    card (outside S) ≤ card (leaves (contract G x y) (without (allV n) y)) + 1 := by
  have hs := removeOneCard (X := allV n) (x := y) trivial
  rw [cardAll] at hs
  apply lenSubset (distinctVertices (outside S))
    (r := y :: vertices (leaves (contract G x y) (without (allV n) y)))
  intro z hz
  have hx := vertexMem.mp hz
  rw [List.mem_cons,vertexMem]
  by_cases hy : z = y
  · exact .inl hy
  right
  have hc := connectedNeighbor hg (by omega) (x := z) ⟨trivial,hy⟩
  have hu (w : Fin n) (hy : adj (contract G x y) z w) : w = a := by
    obtain ⟨e,hm,hg⟩ := hy
    have ho : ¬ endsIn S e := by
      intro hh
      apply hx
      rcases (pairEnds hm).1 with h|h
      · rw [h];exact hh.1
      · rw [h];exact hh.2
    rcases (pairEnds hm).2.2 a (he e hg ho) with h|h
    · exact False.elim (hx (h ▸ ha))
    exact h.symm
  obtain ⟨w,hw⟩ := hc
  refine ⟨⟨trivial,hy⟩,?_⟩
  unfold degreeIn
  rw [inducedContract]
  apply lenAgree (distinctVertices (neighbors (contract G x y) z)) (r := [w]) (by simp)
  intro z
  rw [vertexMem,List.mem_singleton]
  exact ⟨fun hz => (hu z hz).trans (hu w hw).symm,fun h => h.symm ▸ hw⟩

theorem contractLowVertex (he : thinEdge G m x y)
    (hl : 2 ≤ card (leaves (contract G x y) (without (allV n) y))) :
    ∃ v, deg G v ≤ 2 ∧ (m = 4 → deg G v ≤ 1) := by
  let T := leaves (contract G x y) (without (allV n) y)
  have hz : ∃ z, T z ∧ z ≠ x := by
    apply Classical.byContradiction
    intro h
    have hv : card T ≤ 1 := lenSubset (distinctVertices _) (r := [x]) (by
      intro z hz
      apply List.mem_singleton.mpr
      exact Classical.byContradiction (fun h' => h ⟨_,vertexMem.mp hz,h'⟩))
    exact absurd (show 2 ≤ card T from hl) (by omega)
  obtain ⟨z,⟨⟨_,hz⟩,hd⟩,hx⟩ := hz
  unfold degreeIn at hd
  rw [inducedContract] at hd
  let N := neighbors (contract G x y) z
  have h1 : card N = 1 := hd
  have h2 : deg G z ≤ card N + 1 := by
    apply lenSubset (distinctVertices (neighbors G z)) (r := y::vertices N)
    intro v hv
    rw [List.mem_cons,vertexMem]
    by_cases h : v = y
    · exact .inl h
    exact .inr (contractOld hz h (vertexMem.mp hv))
  refine ⟨z,by omega,?_⟩
  intro hm4
  by_cases hy : adj G z y
  · have hn : N x := adjSym (contractRedirect (adjNe he.1) hx (adjSym hy))
    have hx' : ¬ adj G z x := by
      intro h
      have h3 : 1 ≤ common G x y := lenSubset (l := [z])
        (r := vertices (fun v => adj G x v ∧ adj G y v)) (by simp) (by
          intro v hv
          obtain rfl := List.mem_singleton.mp hv
          exact vertexMem.mpr ⟨adjSym h,adjSym hy⟩)
      have := he.2
      omega
    apply lenSubset (distinctVertices (neighbors G z)) (r := [y])
    intro v hv
    apply List.mem_singleton.mpr
    apply Classical.byContradiction
    intro h
    have ha := vertexMem.mp hv
    have hv' : N v := contractOld hz h ha
    have hne : v ≠ x := fun h' => hx' (h' ▸ ha)
    have h3 : 2 ≤ card N := lenSubset (l := [v,x]) (r := vertices N) (by simp [hne]) (by
      intro u hu
      simp at hu
      rcases hu with rfl|rfl <;> simp [*])
    omega
  rw [← h1]
  exact cardMono (S := neighbors G z) (T := N) fun _ ha =>
    contractOld hz (fun h => hy (h ▸ ha)) ha

theorem contractionLeaves (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (he : thinEdge G m x y) :
    n-2*m+1 ≤ card (leaves (contract G x y) (without (allV n) y)) ∧
    ∃ v, deg G v ≤ 2 ∧ (m = 4 → deg G v ≤ 1) := by
  have hm := ht.2.1
  have hn := ht.2.2.1
  obtain ⟨hc,hf,_,hs⟩ := afterContraction ht hr hg he
  let T := without (allV (n+1)) y.castSucc
  let J := contract (cone G) x.castSucc y.castSucc
  have hT : card T = n := by
    have h := removeOneCard (X := allV (n+1)) (x := y.castSucc) trivial
    rw [cardAll] at h
    exact Nat.succ.inj h
  have ht' : 2*m+1 ≤ card T := by omega
  have hi : stability (card T) (2*m+1) < countIn J T := by
    rw [hT]
    unfold countIn J T
    rw [inducedContract]
    rw [countIn,inducedContract] at hs
    exact Nat.lt_of_lt_of_le hs (coneContractCount G x y)
  have h2 := coneContractTwo hc (by omega)
  have h := fklvStability h2 ht' (by omega) (by omega) (coneContractCirc hm hf) hi
  unfold stability at hi
  rw [show (2*m+1-1)/2 = m by omega] at hi h
  rcases h with h|h
  · obtain ⟨S,hS,a,ha,hg'⟩ := contractCore hm (by omega) h
    have h' := contractCoreLeaves hc (by omega) ha hg'
    have := cardOutside S
    exact ⟨by omega,contractLowVertex he (by omega)⟩
  have hb := fklvDense hm ht' h (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hi)
  have h0 := coneBound hg ht.1.1.2.1 hm (fun h => ht.1.1.2.2.2 (repCopy hr (copyPath h)))
  have hh := fklvLift hm trivial trivial (coneAdjCast.mpr he.1) h0.1 h2 h0.2.1 hb
  exact False.elim (ht.1.1.2.2.2 (coneBipartite hm hr hh))

theorem setAsideLeaves {p : WalkList n} (hs : ∀ z ∈ p, deg G z ≤ 1)
    (hx : ∀ e, G e → ¬ incident e x) :
    size G ≤ countIn G (outside (verts (x::p))) + p.length := by
  let R (q : WalkList n) : Graph n := fun e => G e ∧ ∃ v ∈ q, incident e v
  have h (q : WalkList n) (hq : ∀ v ∈ q, deg G v ≤ 1) : size (R q) ≤ q.length := by
    induction q with
    | nil => simp [R,size,edges]
    | cons v q ih =>
      let H : Graph n := fun e => G e ∧ incident e v
      let J : Graph n := fun e => R q e ∧ ¬ incident e v
      have he : size (R (v::q)) = size H + size J := by
        apply splitSize
        · intro e
          simp only [R,H,J,List.mem_cons]
          grind
        intro e he hj
        exact hj.2 he.2
      have h1 : size H ≤ 1 := Nat.le_trans (incidentBound G v) (hq v (by simp))
      have h2 : size J ≤ size (R q) := sizeMono (fun _ a => a.1)
      have := ih (fun w hw => hq w (List.mem_cons_of_mem _ hw))
      rw [he,List.length_cons]
      omega
  have he : size G = countIn G (outside (verts (x::p))) + size (R p) := by
    apply splitSize
    · intro e
      have := hx e
      simp only [R,induced,endsIn,outside,verts,List.mem_cons,incident] at *
      grind
    rintro e he ⟨_,v,hv,h⟩
    rcases h with rfl|rfl
    · exact he.2.1 (List.mem_cons_of_mem _ hv)
    exact he.2.2 (List.mem_cons_of_mem _ hv)
  rw [he]
  exact Nat.add_le_add_left (h p hs) _

theorem secondContraction (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (hl : deg G x ≤ 2) (h4 : m = 4 → deg G x ≤ 1) :
    ∃ v, thinEdge G m v x ∧ ∃ S, ¬ S x ∧ card S = 2*m-2 ∧
      missing (contract G v x) S ≤ n-2*m+1 ∧ missing G S ≤ 2*m-6 := by
  have hm := ht.2.1
  have hn := ht.1.1.2.1
  obtain ⟨v,ha⟩ := connectedNeighbor hg (by rw [cardAll];omega) (x := x) trivial
  have hlt : common G v x < deg G x :=
    cardStrict (S := fun z => adj G v z ∧ adj G x z) (T := neighbors G x)
      (x := v) (fun _ h => h.2) ha (fun h => adjNe h.1 rfl)
  have he : thinEdge G m v x := ⟨adjSym ha,by
    by_cases h : m = 4
    · have := h4 h
      omega
    omega⟩
  have hh := (contractionLeaves ht hr hg he).1
  let H := contract G v x
  let B := without (allV n) x
  let k := n-2*m+1
  let p := (vertices (leaves H B)).take k
  have hd : p.Nodup := (distinctVertices _).sublist (List.take_sublist _ _)
  have hp (z : Fin n) (hz : z ∈ p) : leaves H B z := vertexMem.mp (List.mem_of_mem_take hz)
  have hx : x ∉ p := fun h => (hp x h).1.2 rfl
  have hk : p.length = n-2*m+1 := by
    unfold p
    rw [List.length_take]
    exact Nat.min_eq_left hh
  let S := outside (verts (x::p))
  have hS : card S = 2*m-2 := by
    have hs := cardOutside (verts (x::p))
    rw [cardList (List.nodup_cons.mpr ⟨hx,hd⟩),List.length_cons] at hs
    unfold S
    omega
  refine ⟨v,he,S,fun hs => hs (List.mem_cons.mpr (.inl rfl)),hS,?_⟩
  have hL : size H ≤ countIn H S + p.length := by
    apply setAsideLeaves _ (fun _ h => h.1)
    intro z hz
    have h := (hp z hz).2
    unfold degreeIn H B at h
    rw [inducedContract] at h
    exact Nat.le_of_eq h
  obtain ⟨hc,ht'⟩ := contractCount he.1
  rw [repSize hr,ht.1.1.2.2.1] at hc
  unfold pathColors C at hc
  have hu := contractChange he.1 S
  change size (contract G v x) ≤ countIn (contract G v x) S + p.length at hL
  unfold missing
  rw [hS]
  have hs := ht.1.2
  unfold pathStart pairStart at hs
  rw [ite_eq_right (show m ≠ 3 by omega)] at hs
  constructor
  · omega
  by_cases hm4 : m = 4
  · have := h4 hm4
    omega
  omega

theorem triangleLower (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (he : adj G x y) : m-3 ≤ common G x y := by
  apply Classical.byContradiction
  intro h
  have hm := ht.2.1
  obtain ⟨_,v,hv,h4⟩ := contractionLeaves ht hr hg (x := x) (y := y) ⟨he,by omega⟩
  obtain ⟨_,_,S,_,hs,_,hd⟩ := secondContraction ht hr hg hv h4
  have hq := ht.1.1.2.2.1
  unfold pathColors at hq
  exact ht.1.1.2.2.2 (denseCorePath (by omega) ht.1.1.2.1 hr (by omega) ⟨S,hs,hd⟩)

theorem trianglesNoBridge (hs : ∀ i j, adj G i j → 0 < common G i j) :
    ∀ f, ¬ bridge G f := by
  rintro f ⟨hf,hn⟩
  obtain ⟨z,⟨e,he,hg⟩,hz⟩ := cardPos (S := fun z => adj G f.val.1 z ∧ adj G f.val.2 z)
    (hs _ _ (edgeAdj hf))
  have h1 := adjNe (show adj G f.val.1 z from ⟨e,he,hg⟩)
  have h2 := adjNe hz
  have h3 := adjNe (edgeAdj hf)
  have hne : ¬ incident f z := by unfold incident;grind
  obtain ⟨d,hd,hd'⟩ := adjSym hz
  let H : Graph n := fun g => G g ∧ g ≠ f
  have hp := pathPrepend (pathSingleton H (S := allV n) (x := f.val.2) trivial) rfl
    (y := z) ⟨d,hd,hd',fun eq => hne (eq ▸ (pairEnds hd).1)⟩ trivial (by simp;grind)
  exact hn ⟨_,pathPrepend hp rfl (y := f.val.1)
    ⟨e,he,hg,fun eq => hne (eq ▸ (pairEnds he).2.1)⟩ trivial (by simp [h1,h3]),rfl,rfl⟩

theorem allCommon (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n))
    (hne : x ≠ y) : m-3 ≤ common G x y := by
  obtain ⟨e,he⟩ := pairExists hne
  have hm := ht.2.1
  have hn := trianglesNoBridge (G := G) (fun i j h => by
    have := triangleLower ht hr hg h;omega)
  obtain ⟨S,hs,hx⟩ := componentAt (swapIn c G e) (S := allV n) (x := x) trivial
  have hu := propagate hg (show allV n x from trivial) hx (fun _ _ hi _ _ => closedSwap hr hs hn hi)
  have hS : S = allV n := funext fun i => propext ⟨hs.1 i,hu i⟩
  rw [hS] at hs
  have ha : adj (swapIn c G e) x y := ⟨e,by simp [he],Or.inl rfl⟩
  apply Nat.le_trans (triangleLower ht (exchange hr e) hs.2.1 ha)
  apply cardMono
  intro z h
  have hn1 := adjNe h.1
  have hn2 := adjNe h.2
  have hne' : ¬ incident e z := fun hz => by
    have := (pairEnds (x := x) (y := y) (e := e) (by simp [he])).2.2 _ hz
    grind
  have aux (i : Fin n) : adj (swapIn c G e) i z → adj G i z := by
    rintro ⟨f,hf,rfl|⟨hf',_⟩⟩
    · exact False.elim (hne' (pairEnds hf).2.1)
    exact ⟨f,hf,hf'⟩
  exact ⟨aux x h.1,aux y h.2⟩

end
end Papers.arxiv_2612_35802
