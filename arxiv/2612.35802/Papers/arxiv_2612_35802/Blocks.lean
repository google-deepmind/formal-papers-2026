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

public import Papers.arxiv_2612_35802.Spanning
public import Papers.arxiv_2612_35802.RimTools

@[expose] public section

namespace Papers.arxiv_2612_35802

open Classical
noncomputable section
variable {n m : Nat}

/- §§4 and 4.1. Use twice T_m so half-integral thresholds are exact. -/
/-- Twice the real-valued crossing threshold for the matching bounds. -/
def twiceT (m : Nat) := 5*m-7
/-- First admissible host order at which the matching value is given by the linear bound. -/
def firstLinear (m : Nat) :=
  if K m+1 ≤ L m (2*m) then 2*m else max (2*m+1) ((twiceT m+1)/2)
/-- Strictly nonspanning host orders through the first linear value, for m at least three. -/
def early (m n : Nat) := 3 ≤ m ∧ 2*m < n ∧ n ≤ firstLinear m
/-- An early coloring above the matching bound avoiding a long even path plus a disjoint edge. -/
def earlyAvoid (c : Coloring n) (m : Nat) :=
  early m n ∧ antiRamsey n (matching m) < UsesColors c ∧ avoids c (D m)

variable {c : Coloring n} {G : Graph n} {S B : VSet n} {P Q : WalkList n}

theorem matchComparison (hm : 3 ≤ m) (hn : 2*m ≤ n) :
    (L m n ≤ K m ↔ 2*n ≤ twiceT m) ∧ (K m ≤ L m n ↔ twiceT m ≤ 2*n) := by
  have h := differenceK (by omega) hn
  unfold twiceT
  have h3 := Nat.mul_lt_mul_of_pos_left (n := 5*m-7) (m := 2*n) (k := m-2)
  have h4 := Nat.mul_lt_mul_of_pos_left (n := 2*n) (m := 5*m-7) (k := m-2)
  constructor
  · constructor
    · intro hl
      apply Classical.byContradiction; intro hf
      have := h3 (by omega) (by omega);omega
    intro ht;have := Nat.mul_le_mul_left (m-2) ht;omega
  constructor
  · intro hl
    apply Classical.byContradiction; intro hf
    have := h4 (by omega) (by omega);omega
  intro ht;have := Nat.mul_le_mul_left (m-2) ht;omega

theorem matchStart (hm : 3 ≤ m) :
    2*m ≤ firstLinear m ∧ antiRamsey (firstLinear m) (matching m) = L m (firstLinear m) ∧
    ∀ j, 2*m ≤ j → antiRamsey j (matching m) = L m j → firstLinear m ≤ j := by
  unfold firstLinear
  split
  · rename_i h
    rw [matchingSpanning hm]
    exact ⟨Nat.le_refl _,by omega,fun _ h _ => h⟩
  rename_i h
  let k := max (2*m+1) ((twiceT m+1)/2)
  have hn : 2*m < k := by unfold k;omega
  have hd := (matchComparison hm (Nat.le_of_lt hn)).2.mpr (by unfold k;omega)
  refine ⟨by omega,?_,?_⟩
  · change antiRamsey k (matching m) = L m k
    rw [matchingNonspanning hm hn]
    omega
  intro j hj he
  by_cases h' : j = 2*m
  · subst j;rw [matchingSpanning hm] at he;omega
  rw [matchingNonspanning hm (by omega)] at he
  have := (matchComparison hm hj).2.mp (by omega)
  omega

theorem dCrossover (hm : 3 ≤ m) (hn : 2*m < n) :
    (L m n ≤ K m ↔ 2*n ≤ twiceT m) ∧ (2*n ≤ twiceT m → 9 ≤ m) := by
  exact ⟨(matchComparison hm (by omega : 2*m ≤ n)).1,by unfold twiceT;omega⟩

-- Equations (4.1)–(4.2), including (7,15) and (8,17).
theorem hostRange (hs : early m n) :
    7 ≤ m ∧ 4 ≤ n-(2*m-3) ∧ n-(2*m-3) ≤ max 4 (m/2) ∧
      2*max 4 (m/2) ≤ m+1 ∧ 3*n ≤ 8*m-11 := by
  obtain ⟨hm,hn,ht⟩ := hs
  unfold firstLinear at ht
  split at ht
  · omega
  rename_i h
  have h7 : 7 ≤ m := by
    apply Classical.byContradiction
    intro h'
    have : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> exact h (by decide)
  unfold twiceT at ht
  omega

theorem firstHosts : firstLinear 7 = 15 ∧ firstLinear 8 = 17 ∧
    (∀ j, 3 ≤ j → j ≤ 6 → firstLinear j = 2*j) := by
  refine ⟨by decide,by decide,?_⟩
  intro j h h'
  have : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

/-- Scaled difference between the linear and clique terms past the crossing threshold. -/
def excess (m n : Nat) := (m-2)*(2*n-twiceT m)/2

theorem earlyColors (hs : earlyAvoid c m) :
    chooseTwo (2*m-3)+2+excess m n ≤ UsesColors c := by
  obtain ⟨⟨hm,hn,_⟩,hq,_⟩ := hs
  rw [matchingNonspanning hm hn] at hq
  have h := differenceK (m := m) (n := n) (by omega) (by omega)
  unfold K at h hq
  unfold excess twiceT
  rw [Nat.mul_sub]
  omega

-- These two edges come from the host.
/-- Disjoint, differently colored host edges, one outside S and the other crossing S. -/
def disjointChoice (c : Coloring n) (S : VSet n) (e f : Edge n) :=
  endsIn (outside S) e ∧ meets S f ∧ meets (outside S) f ∧
    apart (incident e) (incident f) ∧ c e ≠ c f

theorem outsideAvoidPair (hs : card S+4 ≤ n) (x y : Fin n) :
    ∃ e, endsIn (outside S) e ∧ ¬ incident e x ∧ ¬ incident e y := by
  let T : VSet n := fun v => v = x ∨ v = y ∨ S v
  have ht : card T ≤ card S+2 := by
    exact lenSubset (distinctVertices T) (r := x::y::vertices S) (fun v hv => by
      simp only [List.mem_cons,vertexMem];exact vertexMem.mp hv)
  obtain ⟨e,h⟩ := outsidePair (S := T) (by omega)
  refine ⟨e,?_,?_,?_⟩
  all_goals unfold endsIn outside T at h
  · exact ⟨fun h1 => h.1 (Or.inr (Or.inr h1)),fun h2 => h.2 (Or.inr (Or.inr h2))⟩
  · unfold incident;grind
  · unfold incident;grind

theorem crossingEnds {f : Edge n} (hi : meets S f) (ho : meets (outside S) f) :
    ∃ x y, ¬ S x ∧ S y ∧ f ∈ edgeBetween x y := by
  have h := f.property
  unfold meets outside at ho
  unfold meets at hi
  by_cases hx : S f.val.1
  · exact ⟨f.val.2,f.val.1,ho.resolve_left (by exact fun hn => hn hx),hx,
      by simp [edgeBetween,h,show ¬ f.val.2.val < f.val.1.val by omega]⟩
  exact ⟨f.val.1,f.val.2,hx,hi.resolve_left hx,by simp [edgeBetween,h]⟩

theorem outsideCrossApart {e f : Edge n} {x y : Fin n} (he : endsIn (outside S) e)
    (hx : ¬ incident e x) (hy : S y) (hf : f ∈ edgeBetween x y) :
    apart (incident e) (incident f) := by
  intro z hz h
  rcases (pairEnds hf).2.2 z h with rfl|rfl
  · exact hx hz
  rcases hz with rfl|rfl
  · exact he.1 hy
  exact he.2 hy

theorem crossingOffPair {z : Fin n} (hs : card S+4 ≤ n) (hz : S z)
    (e : Edge n) (he : endsIn (outside S) e) :
    ∃ f, meets S f ∧ meets (outside S) f ∧ apart (incident e) (incident f) := by
  obtain ⟨a,ha,h1,h2⟩ := outsideAvoidPair hs e.val.1 e.val.2
  have hne : a.val.1 ≠ z := fun eq => ha.1 (eq ▸ hz)
  obtain ⟨f,hf⟩ := pairExists hne
  have hf' : f ∈ edgeBetween a.val.1 z := by simp [hf]
  have hx : ¬ incident e a.val.1 := by unfold incident at *;grind
  have ho : ¬ S a.val.1 := ha.1
  have ht := pairVertices hf'
  refine ⟨f,?_,?_,outsideCrossApart he hx hz hf'⟩
  · unfold meets;grind
  unfold meets outside;grind

theorem chooseOutside (hs : early m n) (hq : K m < UsesColors c) (hS : card S = 2*m-3) :
    ∃ e f, disjointChoice c S e f := by
  have ⟨hm,hn,_⟩ := hostRange hs
  have ht : card S+4 ≤ n := by omega
  obtain ⟨z,hz⟩ := cardPos (S := S) (by omega)
  obtain ⟨e,he⟩ := outsidePair (S := S) (by omega)
  obtain ⟨f,hf,hf',_⟩ := crossingOffPair ht hz e he
  apply Classical.byContradiction
  intro h
  have heq : ∀ u v, endsIn (outside S) u → meets S v → meets (outside S) v →
      apart (incident u) (incident v) → c u = c v := by
    intro u v hu hv hv' ha
    exact Classical.byContradiction (fun hne => h ⟨u,v,hu,hv,hv',ha,hne⟩)
  have hc : ∀ g, meets S g → meets (outside S) g → c g = c f := by
    intro g hg hg'
    obtain ⟨x,y,_,hy,hxy⟩ := crossingEnds hf hf'
    obtain ⟨u,v,_,hv,huv⟩ := crossingEnds hg hg'
    obtain ⟨a,ha,hx,hu⟩ := outsideAvoidPair ht x u
    have h1 := heq a f ha hf hf' (outsideCrossApart ha hx hy hxy)
    have h2 := heq a g ha hg hg' (outsideCrossApart ha hu hv huv)
    exact h2.symm.trans h1
  have hu : UsesColors c ≤ size (endsIn S)+1 := by
    have hle := lenSubset (distinctErase ((completeEdges n).map c))
      (r := c f :: (edges (endsIn S)).map c) (by
        intro i hi
        obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
        by_cases hg : endsIn S g
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,(memEdges g).mpr hg,rfl⟩)
        apply List.mem_cons.mpr
        left
        by_cases hi : meets S g
        · exact hc g hi (by unfold endsIn at hg;unfold meets outside;grind)
        have ho : endsIn (outside S) g := by unfold meets at hi;unfold endsIn outside;grind
        obtain ⟨a,ha,ha',hd⟩ := crossingOffPair ht hz g ho
        exact (heq g a ho ha ha' hd).trans (hc a ha ha'))
    rw [List.length_cons,List.length_map] at hle
    exact hle
  rw [cliqueCount,hS] at hu
  unfold K at hq
  omega

theorem denseDegreeSum {x y : Fin n} (hx : S x) (hy : S y) (hne : x ≠ y)
    (hs : 3 ≤ card S) (hm : missing G S ≤ card S-3) :
    card S ≤ degreeIn G S x + degreeIn G S y := by
  let T := without (without S x) y
  have h1 : card (without S x) < card S :=
    cardStrict (fun _ h => h.1) hx (fun h => h.2 rfl)
  have h2 : card T < card (without S x) :=
    cardStrict (fun _ h => h.1) (x := y) ⟨hy,hne.symm⟩ (fun h => h.2 rfl)
  have h3 : card T ≤ card S-2 := by omega
  have h4 : chooseTwo (card T) ≤ chooseTwo (card S-2) :=
    Nat.div_le_div_right (Nat.mul_le_mul h3 (Nat.sub_le_sub_right h3 1))
  let H := induced G S
  let X : Graph n := fun e => H e ∧ incident e x
  let Y : Graph n := fun e => H e ∧ incident e y
  have hx' : size X ≤ degreeIn G S x := incidentBound H x
  have hy' : size Y ≤ degreeIn G S y := incidentBound H y
  have hc : countIn G S ≤ size X + size Y + chooseTwo (card T) := by
    have h := lenSubset (edgeListNodup H) (r := (edges X ++ edges Y) ++ edges (endsIn T))
      (by
        intro e he
        have hE := (memEdges e).mp he
        simp only [List.mem_append,memEdges]
        by_cases h : incident e x
        · exact Or.inl (Or.inl ⟨hE,h⟩)
        by_cases h' : incident e y
        · exact Or.inl (Or.inr ⟨hE,h'⟩)
        have hT : endsIn S e := hE.2
        unfold incident at h h'
        right
        unfold endsIn T without
        unfold endsIn at hT
        grind)
    rw [List.length_append,List.length_append] at h
    rw [← cliqueCount T]
    exact h
  have he : chooseTwo (card S) = chooseTwo (card S-2)+(card S-2)+(card S-1) := by
    conv => lhs;rw [show card S = (card S-2)+1+1 by omega,nextChoose,nextChoose]
    omega
  unfold missing at hm
  omega

theorem denseHamilton (hs : 3 ≤ card S) (hm : missing G S ≤ card S-3) :
    hasCycle G S (card S) :=
  ore hs (fun _ _ hx hy hne _ => denseDegreeSum hx hy hne hs hm)

theorem restoreDistinct {e f : Edge n} (hr : rainbow c G) (hne : c e ≠ c f) :
    ∃ R, rep c R ∧ R e ∧ R f ∧ subgraph (discard c G [c e,c f]) R := by
  let H : Graph n := fun g => g = e ∨ g = f ∨ discard c G [c e,c f] g
  have hh : rainbow c H := by
    apply rainbowOf
    intro a b ha hb he
    have hi := fun (ga : G a) (gb : G b) => repInject hr ga gb he
    simp only [H,discard,List.mem_cons] at ha hb
    grind
  obtain ⟨R,hR,hs⟩ := extendRainbow hh
  exact ⟨R,hR,hs e (Or.inl rfl),hs f (Or.inr (Or.inl rfl)),
    fun _ h => hs _ (Or.inr (Or.inr h))⟩

theorem openHamilton (hm : 7 ≤ m) (hS : card S = 2*m-3)
    {e f : Edge n} (he : disjointChoice c S e f) (hr : rainbow c G)
    (hd : missing (discard c G [c e,c f]) S ≤ 2*m-6) :
    HasRainbowCopy c (D m) := by
  obtain ⟨ho,hf,hf',ha,hne⟩ := he
  obtain ⟨x,y,hx,hy,hxy⟩ := crossingEnds hf hf'
  obtain ⟨R,hR,hE,hF,hsub⟩ := restoreDistinct hr hne
  obtain ⟨P,hp,hl⟩ := denseHamilton (G := discard c G [c e,c f]) (S := S) (by omega) (by omega)
  have hmem : y ∈ P := by
    apply Classical.byContradiction
    intro h
    have hh := cardStrict hp.2.2.1 hy h
    rw [cardList hp.2.1,hl] at hh
    omega
  have hc : cycleOn R (allV n) P :=
    ⟨hp.1,hp.2.1,fun _ _ => trivial,fun g hg => hsub g (hp.2.2.2 g hg)⟩
  obtain ⟨Q,hq,hperm,hh⟩ := cycleStart hc hmem
  have hi : inside (verts Q) S := fun _ h => hp.2.2.1 _ (hperm.mem_iff.mpr h)
  have hpath := pathPrepend hq hh (y := x) ⟨f,hxy,hF⟩ trivial (fun h => hx (hi _ h))
  have hout : ∀ v, incident e v → v ∉ x::Q := by
    intro v hv h
    rcases List.mem_cons.mp h with rfl|h
    · exact ha _ hv (pairEnds hxy).1
    rcases hv with rfl|rfl
    · exact ho.1 (hi _ h)
    exact ho.2 (hi _ h)
  have hne' : e.val.1 ≠ e.val.2 := by have := e.property;omega
  have hE' : pathEdges [e.val.1,e.val.2] = [e] := by simp [pathEdges,edgeBetween,e.property]
  apply repCopy hR
  refine ⟨[x::Q,[e.val.1,e.val.2]],⟨?_,?_⟩,?_⟩
  · have := hperm.length_eq
    simp [D];omega
  · simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    apply List.nodup_append.mpr
    refine ⟨hpath.2.1,by simp [hne'],?_⟩
    intro v hv w hw heq
    subst w
    simp at hw
    exact hout _ hw hv
  intro g hg
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    hE',List.mem_singleton] at hg
  exact hg.elim (hpath.2.2.2 _) (fun eq => eq ▸ hE)

-- The graph consists of the chosen internal edges only.
/-- A largest part of a partition with few crossing colors and a connected internal
representative on each part. -/
structure LargestPart (c : Coloring n) (G : Graph n) (T : Parts n) (B : VSet n) : Prop where
  internal : internalRep c T G
  many : 2 ≤ T.length
  few : crossCount c T + 1 ≤ T.length
  part : B ∈ T
  largest : ∀ S ∈ T, card S ≤ card B

variable {T : Parts n}

theorem partCliqueBound (G : Graph n) (U : VSet n) :
    countIn G U ≤ chooseTwo (card U) := by
  rw [← cliqueCount]
  exact lenSubset (edgeListNodup (induced G U)) (r := edges (endsIn U))
    (fun e he => (memEdges _).mpr ((memEdges _).mp he).2)

theorem partCardSplit {U V : VSet n} (ha : apart S V)
    (hu : ∀ x, U x ↔ S x ∨ V x) : card U = card S + card V := by
  change (vertices U).length = (vertices S).length + (vertices V).length
  rw [← List.length_append]
  have hd : (vertices S ++ vertices V).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinctVertices _,distinctVertices _,?_⟩
    rintro i hi j hj rfl
    exact ha i (vertexMem.mp hi) (vertexMem.mp hj)
  exact lenAgree (distinctVertices _) hd (by intro x; simp [hu])

theorem partEdgeSplit {U V : VSet n} (hr : internalRep c T G) (hs : S ∈ T)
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

-- Each nonempty part contributes one unit in addition to its internal edges.
-- Merging two nonempty sets increases chooseTwo by the product of their sizes.
theorem partBounds (ht : LargestPart c G T B) {A : Parts n} {U : VSet n}
    (hd : A.Nodup) (ha : ∀ S ∈ A, S ∈ T) (hu : ∀ x, U x ↔ ∃ S ∈ A, S x) :
    A.length ≤ card U ∧ countIn G U + A.length ≤ chooseTwo (card U) + 1 ∧
      2*(countIn G U + A.length) ≤ max 2 (card B) * card U := by
  induction A generalizing U with
  | nil =>
    have he : card U = 0 := by simp [card,hu]
    have hm := partCliqueBound G U
    rw [he] at hm ⊢
    simp [chooseTwo] at hm ⊢
    omega
  | cons S A ih =>
    let V : VSet n := fun x => ∃ D ∈ A, D x
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hd
    have hs := ha S (by simp)
    have hA : ∀ D ∈ A, D ∈ T := fun D hD => ha D (List.mem_cons_of_mem _ hD)
    have hdis : apart S V := by
      rintro x hx ⟨D,hD,hx'⟩
      exact ht.internal.1.2.2.2 S hs D (hA D hD) (by intro he; subst D; contradiction) _ hx hx'
    have hv : ∀ x, U x ↔ S x ∨ V x := by intro x; simp [hu,V]
    obtain ⟨hl,hq,hw⟩ := ih (U := V) hnd hA (fun _ => Iff.rfl)
    have hp : 1 ≤ card S := by
      obtain ⟨x,hx⟩ := ht.internal.1.2.1 S hs
      exact List.length_pos_of_mem (vertexMem.mpr hx)
    have hc := partCliqueBound G S
    have hs2 := twiceChoose (card S)
    have hw' : 2*(countIn G S + 1) ≤ max 2 (card B) * card S := by
      have hm := ht.largest _ hs
      by_cases h : card S = 1
      · rw [h] at hc hs2 ⊢
        omega
      have := Nat.mul_le_mul_right (card S) (show card S ≤ max 2 (card B) by omega)
      omega
    rw [partCardSplit hdis hv,partEdgeSplit ht.internal hs hdis hv,List.length_cons]
    refine ⟨by omega,?_,by rw [Nat.mul_add (max 2 _)]; omega⟩
    by_cases h : card V = 0
    · have := partCliqueBound G V
      rw [h] at this ⊢
      simp [chooseTwo] at this
      simp only [Nat.add_zero]
      omega
    have hsum : chooseTwo (card S + card V) =
        chooseTwo (card S) + chooseTwo (card V) + card S * card V := by
      have := twiceChoose (card S + card V)
      have := twiceChoose (card V)
      grind
    have hpos := Nat.mul_pos hp (show 0 < card V by omega)
    omega

theorem partsCount (ht : LargestPart c G T B) :
    let w := n-card B
    let r := crossCount c T
    let e₂ := countIn G (outside B)
    UsesColors c = countIn G B + e₂ + r ∧ 1 ≤ r ∧ T.length-1 ≤ w ∧
      e₂ + r ≤ chooseTwo w + 1 := by
  have hp := ht.internal.1
  have hU : ∀ x, outside B x ↔ ∃ S ∈ T.erase B, S x := by
    intro x
    constructor
    · intro hx
      obtain ⟨S,hs,hx'⟩ := hp.2.2.1 x
      exact ⟨S,hp.1.mem_erase_iff.mpr ⟨by intro h; subst S; exact hx hx',hs⟩,hx'⟩
    rintro ⟨S,hs,hx⟩
    obtain ⟨hne,h⟩ := hp.1.mem_erase_iff.mp hs
    exact hp.2.2.2 S h B ht.part hne _ hx
  obtain ⟨hl,hq,_⟩ := partBounds ht (hp.1.erase B) (fun _ h => List.mem_of_mem_erase h) hU
  have hw : card (outside B) = n - card B := by have := cardOutside B; omega
  rw [List.length_erase_of_mem ht.part,hw] at hl hq
  have hf := ht.few
  refine ⟨?_,?_,hl,by omega⟩
  · have he := partEdgeSplit (U := allV n) (V := outside B) ht.internal ht.part
      (fun _ h h' => h' h) (by intro x; exact iff_of_true trivial (Classical.em _))
    have hall : countIn G (allV n) = size G := by
      have : induced G (allV n) = G := by funext e; simp [induced,endsIn,allV]
      rw [countIn,this]
    rw [hall] at he
    rw [← he,internalCount ht.internal]
  obtain ⟨x,hx⟩ := hp.2.1 B ht.part
  have hy : vertices (outside B) ≠ [] := by
    intro he
    have hz : card (outside B) = 0 := List.length_eq_zero_iff.mpr he
    have := ht.many
    omega
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hy
  have hout : ¬ B y := vertexMem.mp hy
  obtain ⟨e,he⟩ := pairExists (x := x) (y := y) (by intro h; subst y; contradiction)
  have hcr : crossing T e := by
    rintro ⟨S,hs,h1,h2⟩
    have hh := pairVertices (e := e) (x := x) (y := y) (by simp [he])
    have : S x ∧ S y := by grind
    by_cases h : B = S
    · subst S; exact hout this.2
    exact hp.2.2.2 B ht.part S hs h _ hx this.1
  exact List.length_pos_of_mem ((memColors (c e)).mpr ⟨e,hcr,rfl⟩)

-- After clearing denominators, the gap at 3*n ≤ 4*k+1 (k = 2*m-3)
-- is a nonnegative product plus (k-6)*(k-7)+142.
theorem partQuadratic {k q : Nat} (hk : 11 ≤ k) (hn : 3*n ≤ 4*k+1)
    (hq : chooseTwo k + 2 ≤ q) : 5*(n*n)+18 < 18*q+9*n := by
  have ht : 2*(chooseTwo k : Int) + k = (k : Int)*k := by
    rw [← Int.natCast_mul]
    have := twiceChoose k
    omega
  have hp : 0 ≤ (4*(k : Int)+1-3*n)*(5*(4*(k : Int)+1+3*n)-27) :=
    Int.mul_nonneg (by omega) (by omega)
  have hs : 0 ≤ ((k : Int)-6)*(k-7) := Int.mul_nonneg (by omega) (by omega)
  have hid : 9*(18*((chooseTwo k : Int)+2)+9*n-(5*((n : Int)*n)+18)) =
      (4*(k : Int)+1-3*n)*(5*(4*(k : Int)+1+3*n)-27) + ((k : Int)-6)*(k-7) + 142 := by
    grind
  rw [← Int.natCast_mul] at hid
  omega

theorem partConvex {b w : Nat} (hn : n = b+w) (hw : w ≤ b) (hb : 3*b ≤ 2*n) :
    18*(chooseTwo b + chooseTwo w + 1)+9*n ≤ 5*(n*n)+18 := by
  have hp : 0 ≤ 2*(2*(b : Int)-w)*(2*(w : Int)-b) :=
    Int.mul_nonneg (by omega) (by omega)
  have he : 5*((n : Int)*n)-9*((b : Int)*b+(w : Int)*w) =
      2*(2*(b : Int)-w)*(2*(w : Int)-b) := by
    rw [hn,Int.natCast_add]
    grind
  simp only [← Int.natCast_mul] at he
  have := twiceChoose b
  have := twiceChoose w
  omega

-- If all parts have at most n/2 vertices, the third bound in partBounds
-- gives the stronger estimate 4*(q+1) ≤ n*n.
theorem partSmall {b q : Nat} (hn : 15 ≤ n) (hb : 2*b ≤ n)
    (hq : 2*(q+1) ≤ max 2 b * n) : 18*q+9*n ≤ 5*(n*n)+18 := by
  have hm := Nat.mul_le_mul_right n (show 2*max 2 b ≤ n by omega)
  rw [Nat.mul_assoc] at hm
  have hp : 0 ≤ ((n : Int)-6)*(n-12) := Int.mul_nonneg (by omega) (by omega)
  have he : ((n : Int)-6)*(n-12) = (n : Int)*n-18*n+72 := by grind
  rw [← Int.natCast_mul] at he
  omega

theorem largePart (hs : earlyAvoid c m) (ht : LargestPart c G T B) :
    2*n < 3*card B := by
  obtain ⟨hm,_,_,_,hr⟩ := hostRange hs.1
  have hn := hs.1.2.1
  have hc := cliqueKLower (n := n) (by omega : 2 ≤ m) (by omega) (matchingSum m)
    (by intro k hk; simp [matching] at hk; omega)
  unfold K at hc
  have hq := partQuadratic (q := UsesColors c) (k := 2*m-3) (n := n)
    (by omega) (by omega) (by have := hs.2.1; omega)
  apply Classical.byContradiction
  intro hb
  by_cases h : 2*card B ≤ n
  · obtain ⟨_,_,hsize⟩ := partBounds (U := allV n) ht ht.internal.1.1 (fun _ h => h)
      (fun x => iff_of_true trivial (ht.internal.1.2.2.1 x))
    have he : induced G (allV n) = G := by funext e; simp [induced,endsIn,allV]
    rw [countIn,he,cardAll] at hsize
    have := internalCount ht.internal
    have := ht.few
    have := partSmall (b := card B) (q := UsesColors c) (by omega) h (by omega)
    omega
  obtain ⟨he,_,_,hw⟩ := partsCount ht
  have := cardOutside B
  have := partConvex (n := n) (b := card B) (w := n-card B) (by omega) (by omega) (by omega)
  have := partCliqueBound G B
  omega

theorem connectToPart (ht : LargestPart c G T B) {x y : Fin n} (hx : B x)
    (hy : outside B y) : ∃ R, rep c R ∧ subgraph G R ∧ adj R x y := by
  obtain ⟨e,he⟩ := pairExists (x := x) (y := y) (by intro h; subst y; exact hy hx)
  have hcr : crossing T e := by
    rintro ⟨S,hs,h1,h2⟩
    have hh := pairVertices (e := e) (x := x) (y := y) (by simp [he])
    have hh' : S x ∧ S y := by grind
    by_cases h : B = S
    · subst S; exact hy hh'.2
    exact ht.internal.1.2.2.2 B ht.part S hs h _ hx hh'.1
  have hf (g) (hg : G g) : c g ≠ c e := fun h =>
    (ht.internal.2.2.2.1 g hg).2 ((memColors _).mpr ⟨e,hcr,h.symm⟩)
  have hr : rainbow c (fun g => G g ∨ g = e) := by
    apply rainbowOf
    rintro g f (hg|rfl) (hf'|rfl) h
    · exact repInject ht.internal.2.1 hg hf' h
    · exact False.elim (hf _ hg h)
    · exact False.elim (hf _ hf' h.symm)
    · rfl
  obtain ⟨R,hR,hsub⟩ := extendRainbow hr
  exact ⟨R,hR,fun _ h => hsub _ (Or.inl h),e,by simp [he],hsub _ (Or.inr rfl)⟩

theorem joinParts (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hp : longest G B P) (hu : longest G (outside B) Q) :
    P.length + Q.length ≤ 2*m-1 := by
  have hl := List.getLast?_eq_some_getLast hp.1.1
  have hh := List.head?_eq_some_head hu.1.1
  obtain ⟨R,hr,hsub,ha⟩ := connectToPart ht
    (hp.1.2.2.1 _ (List.mem_of_getLast? hl)) (hu.1.2.2.1 _ (List.mem_of_head? hh))
  have h : pathOn R (allV n) (P++Q) := by
    refine ⟨by simp [hp.1.1],List.nodup_append.mpr ⟨hp.1.2.1,hu.1.2.1,?_⟩,
      fun _ _ => trivial,linkJoin (fun e he => hsub e (hp.1.2.2.2 e he))
        (fun e he => hsub e (hu.1.2.2.2 e he)) hl hh ha⟩
    rintro v hv w hw rfl
    exact hu.1.2.2.1 _ hw (hp.1.2.2.1 _ hv)
  have hm := hs.1.1
  apply Classical.byContradiction
  intro hno
  have hw := pathLengthDown (k := 2*m) h (by omega) (by rw [List.length_append];omega)
  apply hs.2.2
  apply rainbowContain (F := [2*m]) _ (repCopy hr (copyPath hw))
  exact (sandwich (by simp [allEven,D];omega) (m := m) (by simp [D];omega)).2

-- Add one universal vertex, close a Hamilton cycle, and delete the added vertex.
theorem denseHamiltonPath (hs : 2 ≤ card S) (hn : card S < n)
    (hm : missing G S ≤ card S-2) : hasPath G S (card S) := by
  obtain ⟨x,hx⟩ := cardPos (S := outside S) (by have := cardOutside S;omega)
  change ¬ S x at hx
  let U : VSet n := fun v => v = x ∨ S v
  have hU : U = verts (x::vertices S) := by
    funext v;apply propext
    simp [U,verts]
  have hu : card U = card S+1 := by
    rw [hU,cardList (List.nodup_cons.mpr ⟨by simpa using hx,distinctVertices _⟩)]
    rfl
  let J : Graph n := fun e => incident e x ∧ S (other x e)
  let H : Graph n := fun e => induced G S e ∨ J e
  have hcount : countIn H U = countIn G S + card S := by
    rw [← starCount x S hx]
    apply splitSize
    · intro e
      change (induced G S e ∨ J e) ∧ endsIn U e ↔ induced G S e ∨ J e
      refine ⟨And.left,fun h => ⟨h,?_⟩⟩
      rcases h with h|h
      · exact ⟨Or.inr h.2.1,Or.inr h.2.2⟩
      unfold J incident other at h
      unfold endsIn U
      split at h <;> grind
    · intro e he hj
      have h := he.2
      have hi := hj.1
      unfold incident at hi
      unfold endsIn at h
      grind
  have hmiss : missing H U ≤ card U-3 := by
    unfold missing at hm ⊢
    rw [hu,hcount,nextChoose]
    omega
  obtain ⟨W,hw,hwl⟩ := denseHamilton (by omega) hmiss
  have hxw : x ∈ W := by
    apply Classical.byContradiction
    intro hx'
    have h := cardStrict hw.2.2.1 (x := x) (Or.inl rfl) hx'
    rw [cardList hw.2.1,hwl] at h
    omega
  have hw' : cycleOn H (allV n) W := ⟨hw.1,hw.2.1,fun _ _ => trivial,hw.2.2.2⟩
  obtain ⟨R,hr,hperm,hxR⟩ := cycleStart hw' hxw
  obtain ⟨V,rfl⟩ := List.head?_eq_some_iff.mp hxR
  have hl := hperm.length_eq
  rw [hwl,hu,List.length_cons] at hl
  obtain ⟨hxV,hnd⟩ := List.nodup_cons.mp hr.2.1
  refine ⟨V,⟨by intro h;simp [h] at hl;omega,hnd,?_,?_⟩,by omega⟩
  · intro v hv
    have h := hw.2.2.1 v (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hv))
    exact h.resolve_left (fun h' => hxV (h' ▸ hv))
  · have hV := (linkSplit (P := [x]) (Q := V) hr.2.2.2).2
    intro e he
    exact ((hV e he).resolve_right (fun h => hxV (pathEnds he x h.1))).1

theorem partEdgeLower (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    {a : Nat} (ha : a+card B = 2*m-3) :
    chooseTwo (card B) + a*card B + 2 ≤
      countIn G B + countIn G (outside B) + card (outside B) := by
  have hsum : chooseTwo (2*m-3) = chooseTwo a + chooseTwo (card B) + a*card B := by
    rw [← ha]
    have h := twiceChoose (a+card B)
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm (card B) a] at h
    have := twiceChoose a
    have := twiceChoose (card B)
    omega
  obtain ⟨hq,_,hw,_⟩ := partsCount ht
  have hr := ht.few
  have hc := earlyColors hs
  have := cardOutside B
  omega

theorem partPathBound (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hp : longest G B P) (hu : longest G (outside B) Q)
    {a k : Nat} (ha : a+card B = 2*m-3) (hk : k+P.length = card B) :
    (2*a+k)*card B + 4 ≤ (Q.length+1)*card (outside B) := by
  have h := partEdgeLower hs ht ha
  have hp' := egPath hp
  have hu' := egPath hu
  have hc := twiceChoose (card B)
  have he : k*card B + P.length*card B = card B*card B := by rw [← Nat.add_mul,hk]
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  omega

theorem smallPartPaths (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hp : longest G B P) (hu : longest G (outside B) Q) (hb : card B < 2*m-3) :
    2*m ≤ P.length + Q.length := by
  let a := 2*m-3-card B
  let k := card B-P.length
  let w := card (outside B)
  have hl := largePart hs ht
  have hw := cardOutside B
  have hpl := cardMono hp.1.2.2.1
  rw [cardList hp.1.2.1] at hpl
  have ha : a+card B = 2*m-3 := by unfold a;omega
  have hk : k+P.length = card B := by unfold k;omega
  have h := partPathBound hs ht hp hu ha hk
  have h1 : 2*w ≤ card B := by unfold w;omega
  have h2 := Nat.mul_le_mul_left (2*a+k) h1
  rw [← Nat.mul_assoc] at h2
  have h3 := Nat.mul_le_mul_right w (show a+k+3 ≤ (2*a+k)*2 by omega)
  have h4 : (a+k+3)*w < (Q.length+1)*w := by unfold w at *;omega
  have h5 := Nat.lt_of_mul_lt_mul_right h4
  omega

theorem exactPartHamilton (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hb : card B = 2*m-3) : hasPath G B (card B) := by
  obtain ⟨hm,_,hw1,hw2,_⟩ := hostRange hs.1
  have hn := hs.1.2.1
  let w := card (outside B)
  have hw := cardOutside B
  have hw3 : 3*w ≤ card B+1 := by unfold w;omega
  have hw4 : 2*w < card B := by unfold w;omega
  obtain ⟨x,hx⟩ := cardPos (S := B) (by omega)
  obtain ⟨y,hy⟩ := cardPos (S := outside B) (by omega)
  obtain ⟨P,hp⟩ := getLongest G hx
  obtain ⟨Q,hu⟩ := getLongest G hy
  have hjoin := joinParts hs ht hp hu
  have hpl := cardMono hp.1.2.2.1
  rw [cardList hp.1.2.1] at hpl
  let k := card B-P.length
  have hk : k+P.length = card B := by unfold k;omega
  have ha : 0+card B = 2*m-3 := by omega
  have h := partPathBound hs ht hp hu ha hk
  rw [Nat.mul_zero,Nat.zero_add] at h
  have hk' : k ≤ 1 := by
    apply Classical.byContradiction
    intro hneg
    have h1 := Nat.mul_le_mul_left (k-2) (show w ≤ card B by omega)
    rw [Nat.sub_mul k 2 w,Nat.sub_mul k 2 (card B)] at h1
    have h2 := Nat.mul_le_mul_right w (show Q.length+1 ≤ k+3 by omega)
    rw [Nat.add_mul k 3 w] at h2
    have h3 := Nat.mul_le_mul_right (card B) (show 2 ≤ k by omega)
    unfold w at *
    omega
  apply denseHamiltonPath (by omega) (by omega)
  have h1 := partEdgeLower hs ht ha
  rw [Nat.zero_mul] at h1
  have h2 := egPath hu
  have h3 := Nat.mul_le_mul_right w (show Q.length ≤ 3 by omega)
  unfold missing
  unfold w at *
  omega

theorem copyWithSpare (hR : rep c G) (hq : pathOn G (allV n) Q)
    (hl : Q.length = 2*m-2) {e : Edge n} (hf : G e) (he : endsIn (outside (verts Q)) e) :
    HasRainbowCopy c (D m) := by
  have hx : e.val.1 ∉ Q := he.1
  have hy : e.val.2 ∉ Q := he.2
  have hne : e.val.1 ≠ e.val.2 := by have := e.property;omega
  have hE : pathEdges [e.val.1,e.val.2] = [e] := by simp [pathEdges,edgeBetween,e.property]
  apply repCopy hR
  refine ⟨[Q,[e.val.1,e.val.2]],⟨by simp [D,hl],?_⟩,?_⟩
  · simp [List.nodup_append,List.nodup_cons,hq.2.1,hne]
    grind
  intro g hg
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    hE,List.mem_singleton] at hg
  exact hg.elim (hq.2.2.2 _) (fun eq => eq ▸ hf)

theorem discardLoss (hr : rainbow c G) (S : VSet n) (L : List Nat) :
    countIn G S ≤ countIn (discard c G L) S + L.length := by
  have hd : ((edges (induced G S)).map c).Nodup :=
    mappedDistinct (edgeListNodup _) (by
      intro x hx y hy
      exact repInject hr ((memEdges _).mp hx).1 ((memEdges _).mp hy).1)
  have hh := lenSubset hd (r := (edges (induced (discard c G L) S)).map c ++ L) (by
    intro i hi
    obtain ⟨e,hg,rfl⟩ := List.mem_map.mp hi
    obtain ⟨he,hs⟩ := (memEdges _).mp hg
    by_cases hh : c e ∈ L
    · exact List.mem_append.mpr (.inr hh)
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e,(memEdges _).mpr ⟨⟨he,hh⟩,hs⟩,rfl⟩)))
  simpa only [countIn,size,List.length_map,List.length_append] using hh

theorem exactPartFinish (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hb : card B = 2*m-3) (hp : hasPath G B (card B)) :
    HasRainbowCopy c (D m) := by
  obtain ⟨hm,hn,hw,hwm,_⟩ := hostRange hs.1
  by_cases h : countIn G (outside B) = 0
  · obtain ⟨hq,_,hl,_⟩ := partsCount ht
    have hc := earlyColors hs
    obtain ⟨e,f,he⟩ := chooseOutside (c := c) hs.1 (by unfold K;omega) hb
    apply openHamilton hm hb he ht.internal.2.1
    have hd := discardLoss ht.internal.2.1 B [c e,c f]
    have hf := ht.few
    simp only [List.length_cons,List.length_nil] at hd
    unfold missing
    rw [hb] <;> omega
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos
    (l := edges (induced G (outside B))) (Nat.pos_of_ne_zero h)
  obtain ⟨hg,ho⟩ := (memEdges _).mp he
  obtain ⟨f,hf,hx,hy⟩ := outsideAvoidPair (S := B) (by omega) e.val.1 e.val.2
  obtain ⟨P,hp,hl⟩ := hp
  have hh := List.head?_eq_some_head hp.1
  obtain ⟨R,hr,hsub,ha⟩ := connectToPart ht (hp.2.2.1 _ (List.mem_of_head? hh)) hf.1
  have hP : pathOn R (allV n) (f.val.1::P) := by
    refine ⟨by simp,List.nodup_cons.mpr ⟨fun h' => hf.1 (hp.2.2.1 _ h'),hp.2.1⟩,
      fun _ _ => trivial,?_⟩
    exact linkJoin (show linked R [f.val.1] by simp [linked,subgraph,pathGraph,onEdges,pathEdges])
      (fun _ h' => hsub _ (hp.2.2.2 _ h')) rfl hh (adjSym ha)
  refine copyWithSpare hr hP (by simp;omega) (hsub _ hg) ⟨?_,?_⟩
  · intro hv
    exact (List.mem_cons.mp hv).elim (fun heq => hx (.inl heq)) (fun h' => ho.1 (hp.2.2.1 _ h'))
  · intro hv
    exact (List.mem_cons.mp hv).elim (fun heq => hy (.inl heq)) (fun h' => ho.2 (hp.2.2.1 _ h'))

theorem hLinearIdentity {b k z : Nat} (hb : k ≤ b) (hz : 2*z ≤ k) :
    h b k z + chooseTwo (z+1) = z*b + chooseTwo (k-2*z) := by
  have ha := twiceChoose (k-z)
  have hc := twiceChoose (z+1)
  have hd := twiceChoose (k-2*z)
  let r := k-2*z
  let t := b-k
  unfold h
  rw [show k-z = z+r by omega] at ha ⊢
  rw [show b+z-k = t+z by omega,show b = 2*z+r+t by omega]
  change 2*chooseTwo r+r = r*r at hd
  change chooseTwo (z+r)+z*(t+z)+chooseTwo (z+1) = z*(2*z+r+t)+chooseTwo r
  grind

theorem hLinearMono {b z w : Nat} (hz : z ≤ w) (hw : w ≤ b) :
    z*b + chooseTwo (w+1) ≤ w*b + chooseTwo (z+1) := by
  induction w with
  | zero => have : z = 0 := by omega
            subst z
            exact Nat.le_refl _
  | succ w ih =>
    by_cases he : z = w+1
    · subst z; exact Nat.le_refl _
    have := ih (by omega) (by omega)
    rw [nextChoose (w+1),Nat.succ_mul]
    omega

theorem availableOutsideEdge (ht : LargestPart c G T B) (hi : inside (verts P) B)
    (hp : P.length+2 ≤ n) :
    ∃ e, endsIn (outside (verts P)) e ∧ (G e ∨ crossing T e) := by
  have hex : ∃ U ∈ T, U ≠ B := by
    apply Classical.byContradiction
    intro h
    have hu : T.length ≤ 1 :=
      lenSubset ht.internal.1.1 (r := [B]) (fun U hu => List.mem_singleton.mpr
        (Classical.byContradiction (fun he => h ⟨U,hu,he⟩)))
    have := ht.many
    omega
  obtain ⟨V,hV,hVB⟩ := hex
  obtain ⟨x,hx'⟩ := ht.internal.1.2.1 V hV
  have hx : ¬ B x := ht.internal.1.2.2.2 V hV B ht.part hVB x hx'
  have hno : ¬ verts P x := fun h => hx (hi x h)
  have hle : card (verts P) ≤ P.length := by
    exact lenSubset (distinctVertices _) (r := P) fun _ h => vertexMem.mp h
  obtain ⟨f,hf⟩ := outsidePair (S := verts P) (by omega)
  obtain ⟨y,hy,hne⟩ : ∃ y, ¬ verts P y ∧ x ≠ y := by
    by_cases he : x = f.val.1
    · exact ⟨_,hf.2,by have := f.property;omega⟩
    exact ⟨_,hf.1,he⟩
  obtain ⟨e,he⟩ := pairExists hne
  have he' : e ∈ edgeBetween x y := by simp [he]
  have hxy := pairVertices he'
  by_cases hc : crossing T e
  · exact ⟨e,by unfold endsIn outside;grind,Or.inr hc⟩
  obtain ⟨U,hu,hU⟩ := Classical.not_not.mp hc
  have huB : U ≠ B := by
    intro eq
    subst U
    exact hx (by unfold endsIn at hU;grind)
  have hv : inside U (outside (verts P)) :=
    fun _ h h' => ht.internal.1.2.2.2 U hu B ht.part huB _ h (hi _ h')
  obtain ⟨Q,hq,hh,hl⟩ := (ht.internal.2.2.1 U hu).2 e.val.1 e.val.2 hU.1 hU.2
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp hh
  cases L with
  | nil =>
    simp at hl
    have := e.property
    omega
  | cons z t =>
    have ha := indexAdj (G := G) (P := e.val.1::z::t) (i := 0) (x := e.val.1) (y := z)
      hq.2.2.2 hq.2.1 rfl rfl
    obtain ⟨g,hg,hg'⟩ := ha
    have h1 := hv _ hU.1
    have h2 := hv _ (hq.2.2.1 z (by simp [verts]))
    rcases pairVertices hg with ⟨h,h'⟩|⟨h,h'⟩
    · exact ⟨g,by unfold endsIn;rw [h,h'];exact ⟨h1,h2⟩,Or.inl hg'⟩
    exact ⟨g,by unfold endsIn;rw [h,h'];exact ⟨h2,h1⟩,Or.inl hg'⟩

theorem biggerPathFinish (ht : LargestPart c G T B) (hm : 3 ≤ m) (hn : 2*m < n)
    (hp : hasPath G B (2*m-2)) : HasRainbowCopy c (D m) := by
  obtain ⟨Q,hq,hl⟩ := hp
  obtain ⟨e,he,ha⟩ := availableOutsideEdge ht hq.2.2.1 (by omega)
  have hr : rainbow c (fun g => G g ∨ g = e) := by
    rcases ha with h|h
    · exact rainbowOf (fun _ _ hi hj => repInject ht.internal.2.1
        (hi.elim id (fun eq => eq ▸ h)) (hj.elim id (fun eq => eq ▸ h)))
    have hne : ∀ g, G g → c g ≠ c e := fun _ hg eq =>
      (ht.internal.2.2.2.1 _ hg).2 ((memColors _).mpr ⟨e,h,eq.symm⟩)
    apply rainbowOf
    intro i j hi hj heq
    rcases hi with hi|rfl <;> rcases hj with hj|rfl
    · exact repInject ht.internal.2.1 hi hj heq
    · exact False.elim (hne _ hi heq)
    · exact False.elim (hne _ hj heq.symm)
    rfl
  obtain ⟨R,hR,hs⟩ := extendRainbow hr
  exact copyWithSpare hR ⟨hq.1,hq.2.1,fun _ _ => trivial,
    fun _ h => hs _ (Or.inl (hq.2.2.2 _ h))⟩ hl (hs _ (Or.inr rfl)) he

theorem biggerPartRange (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hb : 2*m-2 ≤ card B) (hp : longest G B P) :
    4 ≤ P.length ∧ P.length ≤ 2*m-3 ∧
    2*(countIn G (outside B) + crossCount c T) ≤ (2*m-3-P.length+3)*(n-card B) := by
  have ⟨hm,_,_,_,hn⟩ := hostRange hs.1
  have hn' := hs.1.2.1
  have hu : P.length ≤ 2*m-3 := by
    apply Classical.byContradiction
    intro h
    exact hs.2.2 (biggerPathFinish ht hs.1.1 hn'
      (pathLengthDown hp.1 (by omega) (by omega)))
  have hq := hs.2.1
  have hk := cliqueKLower (n := n) (by omega : 2 ≤ m) (by omega) (matchingSum m)
    (by intro k hk;simp [matching] at hk;omega)
  unfold K at hk
  obtain ⟨he,hr,hT,hw⟩ := partsCount ht
  have hb' := cardLe B
  have h4 : 4 ≤ P.length := by
    apply Classical.byContradiction
    intro h
    have hu' := Nat.mul_le_mul_right (card B) (show P.length ≤ 3 by omega)
    have := egPath hp
    have hle : chooseTwo (n-card B) ≤ chooseTwo m := Nat.div_le_div_right
      (Nat.mul_le_mul (show n-card B ≤ m by omega)
      (Nat.sub_le_sub_right (by omega) _))
    have hge : chooseTwo (m+4) ≤ chooseTwo (2*m-3) := Nat.div_le_div_right
      (Nat.mul_le_mul (show m+4 ≤ 2*m-3 by omega)
      (Nat.sub_le_sub_right (by omega) _))
    rw [nextChoose (m+3),nextChoose (m+2),nextChoose (m+1),nextChoose m] at hge
    omega
  refine ⟨h4,hu,?_⟩
  have hcard := cardOutside B
  have := ht.many
  obtain ⟨x,hx⟩ := cardPos (S := outside B) (by omega)
  obtain ⟨Q,hQ⟩ := getLongest G hx
  have hj := joinParts hs ht hp hQ
  have heg := egPath hQ
  rw [show card (outside B) = n-card B by omega] at heg
  have hmul := Nat.mul_le_mul_right (n-card B) (show Q.length ≤ 2*m-3-P.length+2 by omega)
  have hf := ht.few
  rw [show 2*m-3-P.length+3 = (2*m-3-P.length+2)+1 by omega,Nat.succ_mul (2*m-3-P.length+2)]
  omega

theorem biggerPartCliqueEstimate {b p : Nat} (hs : early m n) (hb : b ≤ n) (hbig : 2*m-2 ≤ b)
    (h4 : 4 ≤ p) (hu : p ≤ 2*m-3) :
    2*h b p 1 + (2*m-3-p+3)*(n-b) ≤ 2*K m := by
  have ⟨hm,_,_,_,hn⟩ := hostRange hs
  have hn' := hs.2.1
  have twice (k : Nat) : 2*(chooseTwo k : Int) = (k : Int)*k-k := by
    have hh := twiceChoose k
    rw [← Int.natCast_mul]
    omega
  let j := ((2*m-3-p : Nat) : Int)
  let w := ((n-b : Nat) : Int)
  let d := (n : Int)-2*m+3
  have h0 : 0 ≤ (j+1)*(2*(m : Int)+p-5-w-2*(d+1)) := by
    unfold j w d
    exact Int.mul_nonneg (by omega) (by omega)
  have h1 : 0 ≤ 2*j*d := Int.mul_nonneg (by unfold j;omega) (by unfold d;omega)
  have he : 2*(K m : Int) - (2*(h b p 1 : Int)+(j+3)*w) =
      (j+1)*(2*(m : Int)+p-5-w-2*(d+1)) + 2*j*d + 2 := by
    unfold j w d K h
    simp only [Int.natCast_add,Int.natCast_mul,Int.mul_add,twice]
    rw [Int.natCast_sub hb,Int.natCast_sub hu,Int.natCast_sub (show 3 ≤ 2*m by omega),
      Int.natCast_sub (show 1 ≤ p by omega),Int.natCast_sub (show p ≤ b+1 by omega)]
    simp only [Int.natCast_add,Int.natCast_mul]
    grind
  have h2 : 2*(h b p 1 : Int)+(j+3)*w ≤ 2*(K m : Int) := by omega
  have he' : (j+3)*w = (((2*m-3-p+3)*(n-b) : Nat) : Int) := by
    unfold j w;rw [Int.natCast_mul,Int.natCast_add];rfl
  rw [he'] at h2
  omega

theorem partLinearBound {b p : Nat} (hs : early m n) (hb : b ≤ n) (hbig : 2*m-2 ≤ b)
    (h4 : 4 ≤ p) (hu : p ≤ 2*m-3) :
    2*h b p ((p-1)/2) + (2*m-3-p+3)*(n-b) + 2 ≤ 2*L m n := by
  have hm := (hostRange hs).1
  let z := (p-1)/2
  have hl := linearIdentity (m := m) (n := n) (by omega) (Nat.le_of_lt hs.2.1)
  have hh := hLinearIdentity (b := b) (k := p) (z := z) (by omega) (by unfold z;omega)
  have hz : z ≤ m-2 := by unfold z;omega
  have hle : h b p z + chooseTwo (m-1) ≤ (m-2)*b := by
    by_cases he : z = m-2
    · have he' : p-2*z = 1 := by unfold z at *;omega
      rw [he',show chooseTwo 1 = 0 by decide,he,show m-2+1 = m-1 by omega] at hh
      rw [he];omega
    have ht := hLinearMono (b := b) (z := z+1) (w := m-2) (by omega) (by omega)
    rw [show m-2+1 = m-1 by omega,Nat.succ_mul,nextChoose (z+1)] at ht
    have hc : chooseTwo (p-2*z) ≤ 1 := by
      have : p-2*z = 1 ∨ p-2*z = 2 := by unfold z;omega
      rcases this with h|h <;> rw [h] <;> decide
    omega
  have ho := Nat.mul_le_mul_right (n-b) (show 2*m-3-p+3 ≤ 2*(m-2) by omega)
  rw [Nat.mul_assoc] at ho
  have ha : (m-2)*b+(m-2)*(n-b) = (m-2)*n := by
    rw [← Nat.mul_add,show b+(n-b) = n by omega]
  change 2*h b p z + _ + 2 ≤ 2*L m n
  omega

theorem biggerPartBounds (hs : earlyAvoid c m) (ht : LargestPart c G T B)
    (hb : 2*m-2 ≤ card B) (hp : longest G B P) :
    UsesColors c ≤ K m ∨ UsesColors c + 1 ≤ L m n := by
  obtain ⟨h4,hu,ho⟩ := biggerPartRange hs ht hb hp
  have hno : ¬ hasPath G B (P.length+1) := by
    rintro ⟨Q,hq,hl⟩
    have := hp.2 _ hq;omega
  have hk := connectedPathBound (ht.internal.2.2.1 B ht.part) h4 (by omega) hno
  have hq : UsesColors c = countIn G B + countIn G (outside B) + crossCount c T :=
    (partsCount ht).1
  have h1 := biggerPartCliqueEstimate hs.1 (cardLe B) hb h4 hu
  have h2 := partLinearBound hs.1 (cardLe B) hb h4 hu
  omega

theorem earlyConnected (hs : earlyAvoid c m) : connectedRep c := by
  apply Classical.byContradiction
  intro h
  have ⟨⟨hm,hn,_⟩,hq,hf⟩ := hs
  obtain ⟨T,R,hr,ht,hc,_⟩ := badPartition (by omega) h
  obtain ⟨X,hx⟩ := List.exists_mem_of_length_pos (l := T) (by omega)
  obtain ⟨k,⟨B,hb,rfl⟩,hmax⟩ := attain (fun k => ∃ S ∈ T, card S = k) n
    ⟨_,X,hx,rfl⟩ (by rintro _ ⟨S,_,rfl⟩;exact cardLe S)
  have hl : LargestPart c R T B :=
    ⟨hr,ht,by omega,hb,fun S h => hmax _ ⟨S,h,rfl⟩⟩
  obtain ⟨v,hv⟩ := hr.1.2.1 B hb
  obtain ⟨P,hp⟩ := getLongest R hv
  by_cases he : card B = 2*m-3
  · exact hf (exactPartFinish hs hl he (exactPartHamilton hs hl he))
  by_cases hsmall : card B < 2*m-3
  · obtain ⟨w,hw⟩ := cardPos (S := outside B) (by have := cardOutside B;omega)
    obtain ⟨Q,hu⟩ := getLongest R hw
    have := joinParts hs hl hp hu
    have := smallPartPaths hs hl hp hu hsmall
    omega
  have := biggerPartBounds hs hl (by omega) hp
  rw [matchingNonspanning hm hn] at hq
  omega

-- A rooted tree is encoded by its root-to-vertex paths.
/-- Root paths with consistent prefixes, with every graph edge joining comparable vertices. -/
def searchTree (G : Graph n) (S : VSet n) (v : Fin n) (paths : Fin n → WalkList n) :=
  S v ∧ paths v = [v] ∧
  (∀ x, S x → pathOn G S (paths x) ∧ (paths x).head? = some v ∧ (paths x).getLast? = some x ∧
    ∀ y ∈ paths x, (paths y).IsPrefix (paths x)) ∧
  ∀ x y, S x → S y → adj G x y → x ∈ paths y ∨ y ∈ paths x

/-- A longest cycle together with a maximal two-connected set containing its vertices. -/
def cycleBlock (G : Graph n) (P : WalkList n) (B : VSet n) :=
  longestCycle G (allV n) P ∧ block G (allV n) B ∧ inside (verts P) B

theorem connectedExtension {A U : VSet n} (hc : connected G A) (hi : inside A U)
    (he : ∀ T, inside A T → (∀ x y, T x → U y → adj G x y → T y) → inside U T) :
    connected G U := by
  obtain ⟨x,hx⟩ := hc.1
  obtain ⟨T,ht,hx'⟩ := componentAt G (hi x hx)
  have hsub : inside A T := propagate hc hx hx' (fun i j h _ h' => ht.2.2 _ _ h (hi j h'))
  have h : T = U := funext fun z => propext ⟨ht.1 _,he T hsub ht.2.2 _⟩
  exact h ▸ ht.2.1

theorem attachmentExists {v : Fin n} {A : VSet n} (hg : connected G A)
    (hs : component G (without A v) S) (hv : A v) :
    ∃ y, S y ∧ adj G v y := by
  apply Classical.byContradiction
  intro h
  obtain ⟨x,hx⟩ := hs.2.1.1
  have hi : inside A S := by
    apply propagate hg (hs.1 x hx).1 hx
    intro i j hi _ hj ha
    exact hs.2.2 i j hi ⟨hj,by rintro rfl;exact h ⟨i,hi,adjSym ha⟩⟩ ha
  exact (hs.1 v (hi v hv)).2 rfl

theorem attachPathCovered {A T : VSet n} {v y : Fin n}
    (ht : ∀ i j, T i → A j → adj G i j → T j) (htv : T v) (ha : adj G v y)
    (hp : pathOn G (allV n) P) (hh : P.head? = some y) (hi : inside (verts P) A) :
    inside (verts P) T := by
  have hy := List.mem_of_head? hh
  exact propagate (pathVertexConnected hp) hy (ht _ _ htv (hi _ hy) ha)
    (fun _ j h _ hj => ht _ _ h (hi _ hj))

theorem blockEar {v w y z : Fin n} (hb : twoConnected G B) (hv : B v) (hw : B w)
    (hne : v ≠ w) (ha : adj G v y) (ha' : adj G w z)
    (hp : pathOn G (allV n) P) (hh : P.head? = some y) (hl : P.getLast? = some z)
    (ho : apart (verts P) B) : twoConnected G (unionV B (verts P)) := by
  have hi : inside B (unionV B (verts P)) := fun _ h => Or.inl h
  have hpr : pathOn G (allV n) P.reverse :=
    ⟨by simpa using hp.1,(List.reverse_perm _).symm.nodup hp.2.1,
      fun _ _ => trivial,linkReverse hp.2.2.2 hp.2.1⟩
  refine ⟨Nat.le_trans hb.1 (cardMono hi),?_,?_⟩
  · apply connectedExtension hb.2.1 hi
    intro T ht hc j hj
    exact hj.elim (ht j) (attachPathCovered hc (ht _ hv) ha hp hh (fun _ h => Or.inr h) j)
  intro u hu
  have hbase : connected G (without B u) := by
    by_cases h : B u
    · exact hb.2.2 _ h
    have he : without B u = B :=
      funext fun i => propext ⟨fun h => h.1,fun h' => ⟨h',fun e => h (e ▸ h')⟩⟩
    rw [he];exact hb.2.1
  let A := without (unionV B (verts P)) u
  have hsub : inside (without B u) A := fun _ h => ⟨Or.inl h.1,h.2⟩
  apply connectedExtension hbase hsub
  intro T ht hc j hj
  rcases hj.1 with hj'|hj'
  · exact ht j ⟨hj',hj.2⟩
  by_cases hut : u ∈ P
  · have hnu := ho u hut
    have htv := ht v ⟨hv,fun e => hnu (e ▸ hv)⟩
    have htw := ht w ⟨hw,fun e => hnu (e ▸ hw)⟩
    obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp hut
    have hd := List.nodup_append.mp hp.2.1
    have hn := (List.nodup_cons.mp hd.2.1).1
    rcases List.mem_append.mp hj' with hjU|hjV
    · have hneU : U ≠ [] := by intro e;simp [e] at hjU
      have hu' : pathOn G (allV n) U :=
        ⟨hneU,hd.1,fun _ _ => trivial,(linkSplit (P := U) (G := G) hp.2.2.2).1⟩
      have h1 := List.head?_eq_some_head hneU
      rw [List.head?_append,h1] at hh
      apply attachPathCovered hc htv ha hu' (h1.trans hh) _ j hjU
      exact fun i h => ⟨Or.inr (List.mem_append.mpr (Or.inl h)),
        hd.2.2 _ h _ (List.mem_cons_self ..)⟩
    have hjv := (List.mem_cons.mp hjV).resolve_left hj.2
    have hnV : V ≠ [] := by intro e;simp [e] at hjv
    have he : (U ++ u::V).reverse = V.reverse ++ u::U.reverse := by simp
    rw [he] at hpr
    have hr : V.reverse ≠ [] := by simpa using hnV
    have hpV : pathOn G (allV n) V.reverse :=
      ⟨hr,(List.nodup_append.mp hpr.2.1).1,fun _ _ => trivial,
        (linkSplit (P := V.reverse) (G := G) hpr.2.2.2).1⟩
    have h1 := List.getLast?_eq_some_getLast hnV
    rw [List.getLast?_append,List.getLast?_cons,h1] at hl
    apply attachPathCovered hc htw ha' hpV (by rw [List.head?_reverse,h1];exact hl)
      _ j (List.mem_reverse.mpr hjv)
    exact fun i h => ⟨Or.inr (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _
      (List.mem_reverse.mp h)))),fun eq => hn (eq ▸ List.mem_reverse.mp h)⟩
  have hpa : inside (verts P) A := fun i h => ⟨Or.inr h,fun e => hut (e ▸ h)⟩
  by_cases hvu : v = u
  · exact attachPathCovered hc (ht _ ⟨hw,by grind⟩) ha' hpr
      (by rw [List.head?_reverse,hl]) (fun i h => hpa i (List.mem_reverse.mp h)) j
      (List.mem_reverse.mpr hj')
  exact attachPathCovered hc (ht _ ⟨hv,hvu⟩) ha hp hh hpa j hj'

theorem blockAttachment (hg : connected G (allV n)) (hb : block G (allV n) B)
    (hs : component G (outside B) S) :
    ∃ v, B v ∧ (∃ y, S y ∧ adj G v y) ∧
      ∀ x y, B x → S y → adj G x y → x = v := by
  have hex : ∃ v, B v ∧ ∃ y, S y ∧ adj G v y := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,hi⟩ := hs.2.1.1
    obtain ⟨x,hx⟩ := hb.2.1.2.1.1
    have hu : inside (allV n) S :=
      propagate hg (x := i) trivial hi (fun i j h' _ _ ha =>
        hs.2.2 _ _ h' (fun hj => h ⟨j,hj,i,h',adjSym ha⟩) ha)
    exact hs.1 _ (hu x trivial) hx
  obtain ⟨v,hv,y,hy,ha⟩ := hex
  refine ⟨v,hv,⟨y,hy,ha⟩,?_⟩
  intro w z hw hz ha'
  apply Classical.byContradiction
  intro hn
  obtain ⟨Q,hq,hh,hl⟩ := hs.2.1.2 _ _ hy hz
  have ht := blockEar hb.2.1 hv hw (Ne.symm hn) ha ha'
    (pathWiden hq (T := allV n) (fun _ _ => trivial)) hh hl
    (fun i h => hs.1 _ (hq.2.2.1 i h))
  exact hs.1 y hy (hb.2.2 _ (fun _ h => Or.inl h) (fun _ _ => trivial) ht y
    (Or.inr (List.mem_of_head? hh)))

theorem commonComponent {A D : VSet n} {x : Fin n} (ha : component G S A)
    (hd : component G S D) (hx : A x) (hx' : D x) : A = D := by
  have h1 := propagate ha.2.1 hx hx' (fun i j h _ hj => hd.2.2 _ _ h (ha.1 j hj))
  have h2 := propagate hd.2.1 hx' hx (fun i j h _ hj => ha.2.2 _ _ h (hd.1 j hj))
  exact funext fun i => propext ⟨h1 i,h2 i⟩

theorem buildSearchTree (G : Graph n) (S : VSet n) (v : Fin n) (hg : connected G S) (hv : S v) :
    ∃ paths, searchTree G S v paths := by
  let T := without S v
  have hex : ∀ x, ∃ C, T x → component G T C ∧ C x := by
    intro x
    by_cases hx : T x
    · obtain ⟨C,hc,hi⟩ := componentAt G hx
      exact ⟨C,fun _ => ⟨hc,hi⟩⟩
    exact ⟨T,fun h => False.elim (hx h)⟩
  obtain ⟨C,hc⟩ := Classical.axiomOfChoice hex
  have htrees : ∀ U, ∃ p : Fin n → WalkList n, component G T U →
      ∃ z, U z ∧ adj G v z ∧ searchTree G U z p := by
    intro U
    by_cases hu : component G T U
    · obtain ⟨z,hz,ha⟩ := attachmentExists hg hu hv
      have hlt : card U < card S := cardStrict
        (fun i h => (hu.1 i h).1) hv (fun h => (hu.1 v h).2 rfl)
      obtain ⟨p,hp⟩ := buildSearchTree G U z hu.2.1 hz
      exact ⟨p,fun _ => ⟨z,hz,ha,hp⟩⟩
    exact ⟨fun _ => [],fun h => False.elim (hu h)⟩
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice htrees
  let paths := fun i => if i = v then [v] else v::p (C i) i
  have hv' : paths v = [v] := by simp [paths]
  have hv'' : ∀ i, v ∈ paths i := by intro i;unfold paths;split <;> simp
  refine ⟨paths,hv,hv',?_,?_⟩
  · intro i hi
    by_cases he : i = v
    · subst i;rw [hv']
      refine ⟨pathSingleton _ hv,rfl,rfl,?_⟩
      intro j hj
      rw [List.mem_singleton] at hj
      subst j;rw [hv'];exact List.prefix_refl _
    have ht : T i := ⟨hi,he⟩
    obtain ⟨hu,hi'⟩ := hc i ht
    obtain ⟨z,hz,ha,hp'⟩ := hp (C i) hu
    obtain ⟨hq,hh,hl,hs⟩ := hp'.2.2.1 i hi'
    have hn : v ∉ p (C i) i := fun h => (hu.1 _ (hq.2.2.1 _ h)).2 rfl
    rw [show paths i = v::p (C i) i by simp [paths,he]]
    refine ⟨pathPrepend (pathWiden hq (fun j h => (hu.1 j h).1)) hh ha hv hn,rfl,?_,?_⟩
    · obtain ⟨t,heq⟩ := List.head?_eq_some_iff.mp hh
      rw [heq,List.getLast?_cons_cons,← heq,hl]
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [hv'];exact ⟨_,rfl⟩
    have hj' := hq.2.2.1 _ hj
    have ht' := hu.1 _ hj'
    obtain ⟨hu',hc'⟩ := hc _ ht'
    have heq := commonComponent hu' hu hc' hj'
    rw [show paths j = v::p (C i) j by simp [paths,ht'.2,heq]]
    obtain ⟨t,h⟩ := hs j hj
    exact ⟨t,by simp [h]⟩
  intro i j hi hj ha
  by_cases he : i = v
  · subst i;exact Or.inl (hv'' _)
  by_cases he' : j = v
  · subst j;exact Or.inr (hv'' _)
  obtain ⟨hu,hi'⟩ := hc i ⟨hi,he⟩
  obtain ⟨hu',hj'⟩ := hc j ⟨hj,he'⟩
  have hji := hu.2.2 _ _ hi' ⟨hj,he'⟩ ha
  have heq := commonComponent hu' hu hj' hji
  obtain ⟨z,_,_,hp'⟩ := hp (C i) hu
  simp only [paths,he,he',heq,↓reduceIte]
  exact (hp'.2.2.2 _ _ hi' hji ha).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
termination_by card S

theorem searchEdgeCount {v : Fin n} {p : Fin n → WalkList n} {k : Nat}
    (ht : searchTree G (fun x => S x ∨ x = v) v p)
    (hl : ∀ x, S x → (p x).length ≤ k+1) :
    countIn G (fun x => S x ∨ x = v) ≤ k*card S := by
  let F := fun x => (p x).flatMap (edgeBetween x)
  have hlen : ∀ x, S x → (F x).length ≤ k := by
    intro x hx
    have hl' := hl x hx
    obtain ⟨U,he⟩ := List.getLast?_eq_some_iff.mp (ht.2.2.1 x (Or.inl hx)).2.2.1
    have hu : (U.flatMap (edgeBetween x)).length ≤ U.length := by
      clear he
      induction U with
      | nil => simp
      | cons y U ih =>
        have h : (edgeBetween x y).length ≤ 1 := by
          unfold edgeBetween
          repeat' split
          all_goals simp
        rw [List.flatMap_cons,List.length_append,List.length_cons]
        omega
    rw [he,List.length_append,List.length_singleton] at hl'
    unfold F
    rw [he,List.flatMap_append]
    rw [show ([x].flatMap (edgeBetween x)) = [] by simp [edgeBetween],List.append_nil]
    omega
  have hs : ∀ L : WalkList n, inside (verts L) S → (L.flatMap F).length ≤ k*L.length := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      intro hi
      have h1 := hlen x (hi _ (List.mem_cons_self ..))
      have h2 := ih fun i h => hi i (List.mem_cons_of_mem _ h)
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  have bound := hs (vertices S) (fun _ h => vertexMem.mp h)
  apply Nat.le_trans _ bound
  apply lenSubset (edgeListNodup (induced G (fun x => S x ∨ x = v)))
  intro e he
  obtain ⟨hg,hx,hy⟩ := (memEdges _).mp he
  have hn : e.val.1 ≠ e.val.2 := by have := e.property;omega
  have hne : ¬ e.val.2.val < e.val.1.val := by have := e.property;omega
  rcases ht.2.2.2 _ _ hx hy (edgeAdj hg) with h|h
  · have hsy : S e.val.2 := hy.resolve_right (fun eq => by
      rw [eq,ht.2.1,List.mem_singleton] at h
      exact hn (h.trans eq.symm))
    exact List.mem_flatMap.mpr ⟨_,vertexMem.mpr hsy,
      List.mem_flatMap.mpr ⟨_,h,by simp [edgeBetween,hne,e.property]⟩⟩
  have hsx : S e.val.1 := hx.resolve_right (fun eq => by
    rw [eq,ht.2.1,List.mem_singleton] at h
    exact hn (eq.trans h.symm))
  exact List.mem_flatMap.mpr ⟨_,vertexMem.mpr hsx,
    List.mem_flatMap.mpr ⟨_,h,by simp [edgeBetween,e.property]⟩⟩

theorem pathToCycle {y : Fin n} (hp : cycleOn G (allV n) P) (hy : y ∈ P)
    (Q : WalkList n) (hq : pathOn G B Q) (hl : Q.getLast? = some y) :
    ∃ R, pathOn G (allV n) R ∧ R.head? = Q.head? ∧ P.length ≤ R.length ∧
      inside (verts R) (unionV (verts P) (verts Q)) := by
  induction Q with
  | nil => simp at hl
  | cons z t ih =>
    by_cases hz : z ∈ P
    · obtain ⟨R,hr,he,hh⟩ := cycleStart hp hz
      exact ⟨R,hr,hh,Nat.le_of_eq he.length_eq,fun _ h => Or.inl (he.mem_iff.mpr h)⟩
    cases t with
    | nil => simp at hl;exact False.elim (hz (hl ▸ hy))
    | cons w t =>
      have ht : pathOn G B (w::t) :=
        ⟨by simp,(List.nodup_cons.mp hq.2.1).2,
          fun _ h => hq.2.2.1 _ (List.mem_cons_of_mem _ h),
          (linkSplit (P := [z]) (G := G) hq.2.2.2).2⟩
      obtain ⟨R,hr,hh,hlen,hs⟩ := ih ht hl
      have ha := indexAdj (P := z::w::t) (G := G) (i := 0) (x := z) (y := w)
        hq.2.2.2 hq.2.1 rfl rfl
      have hn : z ∉ R := fun h => (hs _ h).elim hz (List.nodup_cons.mp hq.2.1).1
      refine ⟨z::R,pathPrepend hr hh ha trivial hn,rfl,by rw [List.length_cons];omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Or.inr (List.mem_cons_self ..)
      exact (hs _ hx).imp_right (List.mem_cons_of_mem _)

theorem rootCyclePath {v : Fin n} (hb : cycleBlock G P B) (hv : B v) :
    ∃ Q, pathOn G B Q ∧ Q.head? = some v ∧ P.length ≤ Q.length := by
  have hlen := hb.1.1.1
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (l := P) (by omega)
  obtain ⟨Q,hq,hh,hl⟩ := hb.2.1.2.1.2.1.2 _ _ hv (hb.2.2 _ hy)
  obtain ⟨R,hr,hR,hs,hi⟩ := pathToCycle hb.1.1 hy Q hq hl
  exact ⟨R,⟨hr.1,hr.2.1,fun x hx => (hi x hx).elim (hb.2.2 _) (hq.2.2.1 _),hr.2.2.2⟩,
    hR.trans hh,hs⟩

theorem outsideDepth (hm : 1 ≤ m) {v x : Fin n} {R : WalkList n} (hb : cycleBlock G P B) (hv : B v)
    (hs : component G (outside B) S) (hx : S x)
    (hr : pathOn G (fun z => S z ∨ z = v) R) (hh : R.head? = some v)
    (hl : R.getLast? = some x) (hf : ¬ hasPath G (allV n) (2*m)) :
    R.length + P.length ≤ 2*m := by
  obtain ⟨Q,hq,hqv,hlen⟩ := rootCyclePath hb hv
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hh
  cases t with
  | nil =>
    simp at hl
    exact False.elim (hs.1 _ hx (hl ▸ hv))
  | cons w t =>
    let U := w::t
    have hd : U.Nodup := (List.nodup_cons.mp hr.2.1).2
    have hu : linked G U := (linkSplit (G := G) (P := [v]) hr.2.2.2).2
    have ha := indexAdj (P := v::w::t) (G := G) (i := 0) (x := v) (y := w)
      hr.2.2.2 hr.2.1 rfl rfl
    have hdis : inside (verts U) S := by
      intro i hi
      exact (hr.2.2.1 i (List.mem_cons_of_mem _ hi)).resolve_right
        (fun eq => (List.nodup_cons.mp hr.2.1).1 (eq ▸ hi))
    have hpath : pathOn G (allV n) (U.reverse ++ Q) := by
      refine ⟨by simp [hq.1],List.nodup_append.mpr ⟨(List.reverse_perm _).symm.nodup hd,hq.2.1,?_⟩,
        fun _ _ => trivial,linkJoin (linkReverse hu hd) hq.2.2.2
          (by rw [List.getLast?_reverse];rfl) hqv (adjSym ha)⟩
      rintro i hi j hj rfl
      exact hs.1 _ (hdis _ (List.mem_reverse.mp hi)) (hq.2.2.1 _ hj)
    apply Classical.byContradiction
    intro h
    apply hf
    apply pathLengthDown hpath (by omega)
    simp only [U,List.length_append,List.length_reverse,List.length_cons] at h ⊢
    omega

theorem outsideSearch (hm : 1 ≤ m) (hg : connected G (allV n)) (hb : cycleBlock G P B)
    (hs : component G (outside B) S) (hf : ¬ hasPath G (allV n) (2*m)) :
    ∃ v paths, B v ∧ searchTree G (fun x => S x ∨ x = v) v paths ∧
      (∀ x, S x → (paths x).length + P.length ≤ 2*m) ∧
      countIn G (fun x => S x ∨ x = v) ≤ (2*m-1-P.length)*card S := by
  obtain ⟨v,hv,⟨y,hy,ha⟩,_⟩ := blockAttachment hg hb.2.1 hs
  let T := fun x => S x ∨ x = v
  have hc : connected G T := by
    apply connectedExtension hs.2.1 (fun _ h => Or.inl h)
    intro U hu hcl i hi
    rcases hi with hi|rfl
    · exact hu i hi
    exact hcl _ _ (hu _ hy) (Or.inr rfl) (adjSym ha)
  obtain ⟨paths,ht⟩ := buildSearchTree G T v hc (Or.inr rfl)
  have hl : ∀ x, S x → (paths x).length + P.length ≤ 2*m := by
    intro x hx
    obtain ⟨hp,hh,he,_⟩ := ht.2.2.1 _ (Or.inl hx)
    exact outsideDepth hm hb hv hs hx hp hh he hf
  exact ⟨v,paths,hv,ht,hl,searchEdgeCount ht (fun x hx => by have := hl x hx;omega)⟩

theorem longCycleGivesD (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G)
    (hp : cycleOn G (allV n) P) (hl : 2*m-2 ≤ P.length) :
    HasRainbowCopy c (D m) := by
  by_cases h : 2*m ≤ P.length
  · have hc := pathLengthDown (openCycle hp).1 (k := 2*m) (by omega) h
    apply rainbowContain (F := [2*m]) _ (repCopy hr (copyPath hc))
    exact (sandwich (by simp [allEven,D];omega) (m := m) (by simp [D];omega)).2
  obtain ⟨e,he⟩ := outsidePair (S := verts P) (by rw [cardList hp.2.1];omega)
  obtain ⟨Q,hq,hperm⟩ := cycleAvoidColor hp hr e
  have hq' : pathOn (swapIn c G e) (verts P) Q :=
    ⟨hq.1,hq.2.1,fun _ hv => hperm.mem_iff.mpr hv,hq.2.2.2⟩
  obtain ⟨T,ht,htl⟩ := pathLengthDown hq' (k := 2*m-2) (by omega)
    (by rw [← hperm.length_eq];exact hl)
  have h1 : e.val.1 ∉ T := fun h' => he.1 (ht.2.2.1 _ h')
  have h2 : e.val.2 ∉ T := fun h' => he.2 (ht.2.2.1 _ h')
  have hne : e.val.1 ≠ e.val.2 := by have := e.property;omega
  have hE : pathEdges [e.val.1,e.val.2] = [e] := by simp [pathEdges,edgeBetween,e.property]
  apply repCopy (exchange hr e)
  refine ⟨[T,[e.val.1,e.val.2]],⟨by simp [D,htl],?_⟩,?_⟩
  · simp [List.nodup_append,List.nodup_cons,ht.2.1,hne]
    grind
  intro f hf
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    hE,List.mem_singleton] at hf
  exact hf.elim (ht.2.2.2 _) Or.inl

theorem countAllEdges (G : Graph n) : countIn G (allV n) = size G := by
  have he : induced G (allV n) = G := by
    apply funext
    intro e
    simp [induced,endsIn,allV]
  rw [countIn,he]

theorem cycleBlockExists (hp : longestCycle G (allV n) P) : ∃ B, cycleBlock G P B := by
  obtain ⟨k,⟨B,hi,hb,rfl⟩,hmax⟩ := attain
    (fun k => ∃ B, inside (verts P) B ∧ twoConnected G B ∧ card B = k) n
    ⟨_,verts P,fun _ h => h,cycleVertexTwoConnected hp.1,rfl⟩ (by
      rintro _ ⟨S,_,_,rfl⟩;exact cardLe S)
  refine ⟨B,hp,⟨fun _ _ => trivial,hb,?_⟩,hi⟩
  intro T hsub _ ht x hx
  apply Classical.byContradiction
  intro hn
  have hu := hmax _ ⟨T,fun v h => hsub v (hi v h),ht,rfl⟩
  exact Nat.not_le_of_gt (cardStrict hsub hx hn) hu

theorem acyclicSizeBound (G : Graph n) (hno : ¬ ∃ P, cycleOn G (allV n) P) : size G ≤ n := by
  let rec aux (d : Nat) (T : VSet n) (hd : card T ≤ d) : countIn G T ≤ card T := by
    by_cases hpos : 0 < card T
    · obtain ⟨v,hv⟩ := cardPos hpos
      obtain ⟨P,hp⟩ := getLongest G hv
      obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil hp.1.1
      have hx := hp.1.2.2.1 x (by simp [verts])
      have hlt : card (without T x) < card T :=
        cardStrict (fun _ h => h.1) hx (fun h => h.2 rfl)
      have hi := aux (d-1) (without T x) (by omega)
      let J : Graph n := fun e => induced G T e ∧ incident e x
      have hu : size J ≤ 1 := Nat.le_trans (incidentBound (induced G T) x)
        (acyclicEndpointBound hp hno)
      have he : countIn G T = countIn G (without T x) + size J := by
        apply splitSize (induced G T) (induced G (without T x)) J
        · intro e;unfold J induced endsIn without incident;grind
        intro e;unfold J induced endsIn without incident;grind
      omega
    have hn : ∀ x, ¬ T x := by
      intro x hx
      have hh : 1 ≤ card T := lenSubset (show [x].Nodup by simp)
        (r := vertices T) (by intro y h;rw [List.mem_singleton] at h;subst y;exact vertexMem.mpr hx)
      omega
    have he : edges (induced G T) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun e h => hn _ ((memEdges _).mp h).2.1)
    simp [countIn,size,he]
  termination_by d
  have := aux n (allV n) (cardLe _)
  rwa [countAllEdges,cardAll] at this

theorem getBlock (hs : earlyAvoid c m) (hr : rep c G) (hg : connected G (allV n)) :
    ∃ P B, cycleBlock G P B := by
  have ⟨hm,_,_,_,hn⟩ := hostRange hs.1
  have hn' := hs.1.2.1
  have hq := hs.2.1
  have hk := cliqueKLower (m := m) (n := n) (by omega) (by omega) (matchingSum m)
    (by intro i hi;simp [(List.mem_replicate.mp hi).2])
  unfold K at hk
  have hgt : n < size G := by
    rw [repSize hr]
    have hh := twiceChoose (2*m-3)
    have hmul := Nat.mul_le_mul_left (2*m-3) (show 5 ≤ 2*m-3 by omega)
    omega
  have hex : ∃ p, cycleOn G (allV n) p := by
    apply Classical.byContradiction
    intro h
    exact Nat.not_le_of_gt hgt (acyclicSizeBound G h)
  obtain ⟨Q,hq'⟩ := hex
  obtain ⟨k,⟨P,hp,rfl⟩,hmax⟩ := attain
    (fun k => ∃ P, cycleOn G (allV n) P ∧ P.length = k) n ⟨_,Q,hq',rfl⟩ (by
      rintro _ ⟨Q,hQ,rfl⟩;rw [← cardList hQ.2.1];exact cardLe _)
  have _ := hg
  exact ⟨P,cycleBlockExists ⟨hp,fun R hR => hmax _ ⟨R,hR,rfl⟩⟩⟩

-- Equation (4.4).
/-- A connected representative and a block containing a longest cycle in the early range. -/
structure EarlyBlock (c : Coloring n) (m : Nat) (G : Graph n) (P : WalkList n)
    (B : VSet n) : Prop where
  avoid : earlyAvoid c m
  repr : rep c G
  conn : connected G (allV n)
  longest : cycleBlock G P B

theorem countTouchingComponents {k : Nat} (G : Graph n) (B : VSet n)
    (hcomp : ∀ S, component G (outside B) S → size (fun e => G e ∧ meets S e) ≤ k * card S) :
    size G ≤ countIn G B + k * (n-card B) := by
  let J := fun (T : VSet n) (e : Edge n) => G e ∧ meets T e
  let rec aux (d : Nat) (T : VSet n) (hd : card T ≤ d) (hi : inside T (outside B))
      (hc : ∀ x y, T x → outside B y → adj G x y → T y) :
      size (J T) ≤ k*card T := by
    by_cases hpos : 0 < card T
    · obtain ⟨x,hx⟩ := cardPos hpos
      obtain ⟨U,hu,hux⟩ := componentAt G (hi x hx)
      have hsub : inside U T :=
        propagate hu.2.1 hux hx (fun i j hit _ hj => hc i j hit (hu.1 j hj))
      let V := diffV T U
      have hv : inside V T := fun _ h => h.1
      have hv' : inside V (outside B) := fun _ h => hi _ h.1
      have hlt : card V < card T := cardStrict hv hx (fun h => h.2 hux)
      have hcl : ∀ i j, V i → outside B j → adj G i j → V j := by
        intro i j hiv hj ha
        exact ⟨hc i j hiv.1 hj ha,fun hj' => hiv.2 (hu.2.2 _ _ hj' (hv' _ hiv) (adjSym ha))⟩
      have hsum := disjointCard (show apart U V from fun _ hu hv => hv.2 hu) hsub hv
      have hle : size (J T) ≤ size (J U) + size (J V) := by
        have h := lenSubset (edgeListNodup (J T)) (r := edges (J U) ++ edges (J V)) (by
          intro e he
          simp only [memEdges,List.mem_append,J,meets,V,diffV] at he ⊢
          grind)
        rw [List.length_append] at h
        exact h
      have h1 : size (J U) ≤ k*card U := hcomp U hu
      have h2 := aux (d-1) V (by omega) hv' hcl
      have h3 := Nat.mul_le_mul_left k hsum
      rw [Nat.mul_add] at h3
      omega
    have hn : ∀ x, ¬ T x := by
      intro x hx
      have hh : 1 ≤ card T := lenSubset (show [x].Nodup by simp)
        (r := vertices T) (by intro y h;rw [List.mem_singleton] at h;subst y;exact vertexMem.mpr hx)
      omega
    have he : edges (J T) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e h
      exact ((memEdges _).mp h).2.elim (hn _) (hn _)
    simp [size,he]
  termination_by d
  have h := aux (card (outside B)) (outside B) (Nat.le_refl _) (fun _ h => h)
    (fun _ _ _ h _ => h)
  have hs : size G = countIn G B + size (J (outside B)) := by
    apply splitSize G (induced G B) (J (outside B))
    · intro e
      unfold induced endsIn J meets outside
      grind
    intro e
    unfold induced endsIn J meets outside
    grind
  rw [show n-card B = card (outside B) by have := cardOutside B;omega]
  omega

theorem outsideComponentBound (hm : 1 ≤ m) (hg : connected G (allV n)) (hb : cycleBlock G P B)
    (hs : component G (outside B) S) (hf : ¬ hasPath G (allV n) (2*m)) :
    size (fun e => G e ∧ meets S e) ≤ (2*m-1-P.length) * card S := by
  obtain ⟨v,paths,hv,ht,_,he⟩ := outsideSearch hm hg hb hs hf
  obtain ⟨w,_,_,hw⟩ := blockAttachment hg hb.2.1 hs
  have hvw : v = w := by
    obtain ⟨x,hx⟩ := hs.2.1.1
    obtain ⟨hp,hh,hl,_⟩ := ht.2.2.1 x (Or.inl hx)
    apply Classical.byContradiction
    intro hn
    have h : x = v := by
      apply pathPropagate hp hh hl (T := fun z => z = v) rfl
      rintro i j rfl _ hj ha
      exact hj.elim (fun h => False.elim (hn (hw _ _ hv h ha))) id
    exact hs.1 _ hx (h ▸ hv)
  subst w
  have aux (x y : Fin n) (hx : S x) (ha : adj G x y) : S y ∨ y = v := by
    by_cases hy : B y
    · exact Or.inr (hw y x hy hx (adjSym ha))
    exact Or.inl (hs.2.2 _ _ hx hy ha)
  apply Nat.le_trans _ he
  have hle := lenSubset (edgeListNodup (fun e => G e ∧ meets S e))
    (r := edges (induced G (fun x => S x ∨ x = v))) (by
      intro e h
      obtain ⟨hg',hh⟩ := (memEdges _).mp h
      apply (memEdges _).mpr
      refine ⟨hg',?_⟩
      rcases hh with h|h
      · exact ⟨Or.inl h,aux _ _ h (edgeAdj hg')⟩
      exact ⟨aux _ _ h (adjSym (edgeAdj hg')),Or.inl h⟩)
  exact hle

theorem longestBlock (hb : EarlyBlock c m G P B) :
    P.length ≤ 2*m-3 ∧ 2*UsesColors c ≤ P.length*(n-1) ∧
    UsesColors c - countIn G B ≤ (2*m-3-P.length+2)*(n-card B) := by
  have hm := hb.avoid.1.1
  have hn := hb.avoid.1.2.1
  have hr := hb.repr
  have hf := hb.avoid.2.2
  have hu : P.length ≤ 2*m-3 := by
    apply Classical.byContradiction
    intro h
    exact hf (longCycleGivesD hm hn hr hb.longest.1.1 (by omega))
  have he := egCycle hb.longest.1
  rw [cardAll,countAllEdges,repSize hr] at he
  refine ⟨hu,he,?_⟩
  have hno : ¬ hasPath G (allV n) (2*m) := by
    intro h
    apply hf
    apply rainbowContain (F := [2*m]) _ (repCopy hr (copyPath h))
    exact (sandwich (by simp [allEven,D];omega) (m := m) (by simp [D];omega)).2
  have ht := countTouchingComponents G B (fun _ hs =>
    outsideComponentBound (by omega) hb.conn hb.longest hs hno)
  rw [repSize hr,show 2*m-1-P.length = 2*m-3-P.length+2 by omega] at ht
  omega

theorem circumferenceLower (hb : EarlyBlock c m G P B) :
    3*(2*m-3) < 4*P.length ∧ 4*(2*m-3-P.length) < 2*m-3 := by
  have hs := hb.avoid.1
  have ⟨hm,_,hu,_,_⟩ := hostRange hs
  have hn := hs.2.1
  have hq := earlyColors hb.avoid
  have hc := (longestBlock hb).2.1
  by_cases he : m = 7
  · have hn' : n = 15 := by omega
    subst m n
    change 55+2+5 ≤ UsesColors c at hq
    change 2*UsesColors c ≤ P.length*14 at hc
    omega
  have h3 : 3*(n-1) ≤ 4*(2*m-4) := by omega
  have h : 3*(2*m-3) < 4*P.length := by
    apply Classical.byContradiction
    intro hle
    have ht := Nat.mul_le_mul_right (n-1) (show 4*P.length ≤ 3*(2*m-3) by omega)
    have ht' := Nat.mul_le_mul_left (2*m-3) h3
    have hh := twiceChoose (2*m-3)
    rw [show 2*m-4 = (2*m-3)-1 by omega,Nat.mul_left_comm (2*m-3) 3,
      Nat.mul_left_comm (2*m-3) 4,Nat.mul_sub (2*m-3) (2*m-3) 1,Nat.mul_one] at ht'
    rw [Nat.mul_assoc,Nat.mul_assoc] at ht
    omega
  omega

-- Scaled integer endpoint estimates avoid rounding.
/-- Signed double of the gap in the block edge estimate. -/
def twiceBlockGap (m n l : Nat) : Int :=
  ((l : Int)+1)*(4*(m : Int)-8-l) - 4*((n : Int)-2*m+4) - 2*(l : Int)*(n-(2 : Int)*m+4+l)

theorem largerBlockGap (hs : early m n) {l : Nat} (hl : 4*l ≤ 2*m-3) :
    0 ≤ twiceBlockGap m n l := by
  have ⟨hm,_,hu,hw,_⟩ := hostRange hs
  have hn := hs.2.1
  let d : Int := (n : Int) - 2*m + 3
  have hd : 2*d ≤ m+1 := by unfold d; omega
  have he : twiceBlockGap m n l = (4*(m : Int)-12-4*d) +
      l*(4*(m : Int)-11-2*d-3*l) := by
    unfold twiceBlockGap d
    grind
  rw [he]
  exact Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))

theorem blockCliqueBound {b p : Nat} (hs : early m n) (hb : b ≤ n)
    (hp : p < b) (hu : p ≤ 2*m-3) (hl : 4*(2*m-3-p) ≤ 2*m-3) :
    h b (p+1) 2 + (2*m-3-p+2)*(n-b) ≤ chooseTwo (2*m-3) := by
  have hm := (hostRange hs).1
  have hg := largerBlockGap hs hl
  have twice (k : Nat) : 2*(chooseTwo k : Int) = (k : Int)*k-k := by
    have hh := twiceChoose k
    rw [← Int.natCast_mul]
    omega
  have hpos : 0 ≤ 2*((2*m-3-p : Nat) : Int)*(b-(p : Int)-1) :=
    Int.mul_nonneg (by omega) (by omega)
  have he : 2*(chooseTwo (2*m-3) : Int) -
      2*((h b (p+1) 2 + (2*m-3-p+2)*(n-b) : Nat) : Int) =
      twiceBlockGap m n (2*m-3-p) + 2*((2*m-3-p : Nat) : Int)*(b-(p : Int)-1) := by
    unfold twiceBlockGap h
    simp only [Int.natCast_add,Int.natCast_mul,Int.mul_add,twice]
    rw [Int.natCast_sub hb,Int.natCast_sub hu,Int.natCast_sub (show 3 ≤ 2*m by omega),
      Int.natCast_sub (show 2 ≤ p+1 by omega),Int.natCast_sub (show p+1 ≤ b+2 by omega)]
    simp only [Int.natCast_add,Int.natCast_mul]
    grind
  omega

theorem blockLinearBound {b p : Nat} (hs : early m n) (hb : b ≤ n)
    (hp : p < b) (hu : p ≤ 2*m-3) (hl : 4*(2*m-3-p) ≤ 2*m-3) :
    h b (p+1) (p/2) + (2*m-3-p+2)*(n-b) ≤ L m n := by
  have hm := (hostRange hs).1
  have hl' := linearIdentity (m := m) (n := n) (by omega) (Nat.le_of_lt hs.2.1)
  have hh := hLinearIdentity (b := b) (k := p+1) (z := p/2) hp (by omega)
  have ht := hLinearMono (b := b) (z := p/2) (w := m-2) (by omega) (by omega)
  rw [show m-2+1 = m-1 by omega] at ht
  have he : chooseTwo (p+1-2*(p/2)) ≤ 1 := by
    have : p+1-2*(p/2) = 1 ∨ p+1-2*(p/2) = 2 := by omega
    rcases this with h|h <;> rw [h] <;> decide
  have ho := Nat.mul_le_mul_right (n-b) (show 2*m-3-p+2 ≤ m-2 by omega)
  have ha : (m-2)*b+(m-2)*(n-b) = (m-2)*n := by
    rw [← Nat.mul_add,show b+(n-b) = n by omega]
  omega

theorem largerBlock (hb : EarlyBlock c m G P B) (hl : P.length < card B) :
    UsesColors c ≤ chooseTwo (2*m-3) ∨ UsesColors c ≤ L m n := by
  have hs := hb.avoid.1
  have hm := (hostRange hs).1
  obtain ⟨hu,_,ho⟩ := longestBlock hb
  have ht := (circumferenceLower hb).2
  have hc : circBelow G B (P.length+1) := by
    intro Q hq
    exact Nat.lt_succ_of_le (hb.longest.1.2 Q
      ⟨hq.1,hq.2.1,fun _ _ => trivial,hq.2.2.2⟩)
  have hk := kopylovCycle (k := P.length+1) hb.longest.2.1.2.1 hl (by omega) hc
  rw [Nat.add_sub_cancel] at hk
  have h1 := blockCliqueBound hs (cardLe B) hl hu (Nat.le_of_lt ht)
  have h2 := blockLinearBound hs (cardLe B) hl hu (Nat.le_of_lt ht)
  omega

/-- Signed double of the excess in the complementary block estimate. -/
def twiceBlockExcess (m n l : Nat) : Int :=
  2*((l : Int)+2)*(n-(2 : Int)*m+3+l) - l*(4*(m : Int)-7-l)

theorem shortBlockEstimate (hb : EarlyBlock c m G P B) (he : card B = P.length)
    (hl : P.length < 2*m-3) :
    2*(UsesColors c - (chooseTwo (2*m-3) : Int)) ≤ twiceBlockExcess m n (2*m-3-P.length) := by
  have hq := (longestBlock hb).2.2
  have hs : countIn G B ≤ chooseTwo (card B) := by
    rw [← cliqueCount B]
    exact lenSubset (edgeListNodup _) (r := edges (endsIn B))
      fun e h => (memEdges e).mpr ((memEdges e).mp h).2
  rw [he] at hs hq
  have twice (k : Nat) : 2*(chooseTwo k : Int) = (k : Int)*k-k := by
    have hh := twiceChoose k
    rw [← Int.natCast_mul]
    omega
  have hm := (hostRange hb.avoid.1).1
  have hn : P.length ≤ n := by rw [← he];exact cardLe _
  have ht : twiceBlockExcess m n (2*m-3-P.length) =
      2*(((2*m-3-P.length+2)*(n-P.length) : Nat) : Int) -
      (2*(chooseTwo (2*m-3) : Int) - 2*(chooseTwo P.length : Int)) := by
    unfold twiceBlockExcess
    rw [twice,twice,Int.natCast_mul,Int.natCast_add,Int.natCast_sub hn,
      Int.natCast_sub (Nat.le_of_lt hl),Int.natCast_sub (show 3 ≤ 2*m by omega),Int.natCast_mul]
    grind
  rw [ht]
  omega

theorem shortBlockGap (hs : early m n) {l : Nat} (h1 : 1 ≤ l) (h2 : 4*l ≤ 2*m-3) :
    twiceBlockExcess m n l < 2*(2 + (excess m n : Int)) := by
  have hm := (hostRange hs).1
  have hn := hs.2.1
  let a : Int := 2*(n : Int) - 5*m + 7
  have he : twiceBlockExcess m n l = ((l : Int)+2)*a + 11 - m +
      ((l : Int)-1)*(3*(l : Int)+13-3*m) := by
    unfold twiceBlockExcess a
    grind
  have hg : ((l : Int)-1)*(3*(l : Int)+13-3*m) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  rw [he]
  by_cases hp : 0 < a
  · have ha : a = ((2*n-twiceT m : Nat) : Int) := by
      unfold a at hp ⊢
      unfold twiceT
      omega
    have hu := Int.mul_le_mul_of_nonneg_right
      (show (l : Int)+2 ≤ ((m-2 : Nat) : Int)-1 by omega) (Int.le_of_lt hp)
    rw [Int.sub_mul,Int.one_mul,ha,← Int.natCast_mul] at hu
    rw [ha]
    unfold excess
    have hb : m = 7 → 2 ≤ a := by unfold a;omega
    omega
  have hl := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ (l : Int)+2 by omega)
    (show a ≤ 0 by omega)
  have h9 : 9 ≤ m := by unfold a at hp;omega
  omega

theorem fullBlock (hb : EarlyBlock c m G P B) (he : card B = P.length)
    (hl : P.length = 2*m-3) :
    missing G B ≤ 2*(n-(2*m-3))-2 ∧ HasRainbowCopy c (D m) := by
  have hs := hb.avoid.1
  have ⟨hm,hw,hu,ht,_⟩ := hostRange hs
  have hq := earlyColors hb.avoid
  have hb' := he.trans hl
  have ho := (longestBlock hb).2.2
  rw [hl,hb',Nat.sub_self,Nat.zero_add] at ho
  have hd : missing G B ≤ 2*(n-(2*m-3))-2 := by
    unfold missing
    rw [hb']
    omega
  refine ⟨hd,?_⟩
  obtain ⟨e,f,hf⟩ := chooseOutside hs (c := c) (by unfold K;omega) hb'
  have hr := hb.repr
  apply openHamilton hm hb' hf hr.1
  obtain ⟨u,hgu,hcu⟩ := hr.2 e
  obtain ⟨v,hgv,hcv⟩ := hr.2 f
  have hle : countIn G B ≤ countIn (discard c G [c e,c f]) B + 2 := by
    apply lenSubset (edgeListNodup (induced G B))
      (r := u::v::edges (induced (discard c G [c e,c f]) B))
    intro g hg
    obtain ⟨hg',hB⟩ := (memEdges g).mp hg
    by_cases h : c g = c e
    · exact List.mem_cons.mpr (Or.inl (repInject hr.1 hg' hgu (h.trans hcu.symm)))
    apply List.mem_cons_of_mem
    by_cases h' : c g = c f
    · exact List.mem_cons.mpr (Or.inl (repInject hr.1 hg' hgv (h'.trans hcv.symm)))
    exact List.mem_cons_of_mem _ ((memEdges g).mpr ⟨⟨hg',by simp [h,h']⟩,hB⟩)
  unfold missing at hd ⊢
  omega

theorem earlyD (hs : early m n) : antiRamsey n (D m) ≤ max (K m) (L m n) := by
  apply arBound.mpr
  intro d hf
  apply Classical.byContradiction
  intro h
  have ht : earlyAvoid d m :=
    ⟨hs,by rw [matchingNonspanning hs.1 hs.2.1];omega,hf⟩
  obtain ⟨R,hr,hg⟩ := earlyConnected ht
  obtain ⟨p,B,hp⟩ := getBlock ht hr hg
  have hb : EarlyBlock d m R p B := ⟨ht,hr,hg,hp⟩
  have hle := cardMono hp.2.2
  rw [cardList hp.1.1.2.1] at hle
  by_cases hl : p.length < card B
  · have := largerBlock hb hl
    unfold K at h
    omega
  have he : card B = p.length := by omega
  by_cases hd : p.length = 2*m-3
  · exact hf (fullBlock hb he hd).2
  have := (longestBlock hb).1
  have h' := (circumferenceLower hb).2
  have := shortBlockEstimate hb he (by omega)
  have := shortBlockGap (l := 2*m-3-p.length) hs (by omega) (by omega)
  have := earlyColors ht
  omega

theorem throughFirst (hm : 3 ≤ m) (hn : 2*m ≤ n) (hb : n ≤ firstLinear m) :
    antiRamsey n (D m) ≤ antiRamsey n (matching m) := by
  by_cases he : n = 2*m
  · subst n;exact spanningD hm
  have ht : 2*m < n := by omega
  rw [matchingNonspanning hm ht]
  exact earlyD ⟨hm,ht,hb⟩

theorem baseD (hm : 3 ≤ m) : antiRamsey (firstLinear m) (D m) = L m (firstLinear m) := by
  obtain ⟨hn,he,_⟩ := matchStart hm
  apply Nat.le_antisymm
  · rw [← he];exact throughFirst hm hn (Nat.le_refl _)
  exact linearLower hm hn (by simp [D];omega) (by simp [allEven,D];omega)

theorem stepD (hm : 3 ≤ m) (hn : firstLinear m < n)
    (ih : antiRamsey (n-1) (D m) ≤ L m (n-1)) : antiRamsey n (D m) ≤ L m n := by
  have hn' : 2*m < n := Nat.lt_of_le_of_lt (matchStart hm).1 hn
  apply arBound.mpr
  intro d hf
  apply Classical.byContradiction
  intro h
  apply hf
  apply forceD hm hn'
  intro G hr
  have := deletionMin hf G hr
  have := linearStep hm hn'
  omega

theorem nonspanningD (hm : 3 ≤ m) (hn : 2*m < n) :
    antiRamsey n (D m) ≤ max (K m) (L m n) := by
  by_cases hb : n ≤ firstLinear m
  · exact earlyD ⟨hm,hn,hb⟩
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  have hl : firstLinear m ≤ n := by omega
  clear hn hb
  induction n with
  | zero => have := (matchStart hm).1;omega
  | succ k ih =>
    by_cases he : k+1 = firstLinear m
    · rw [he,baseD hm]
      exact Nat.le_refl _
    exact stepD hm (by omega) (ih (by omega))

theorem isolatedForest {F : List Nat} (hf : allEven F) (hs : F.sum = 2*m) (h2 : 2 ∈ F)
    (hn : 2*m ≤ n) : antiRamsey n F = antiRamsey n (matching m) := by
  by_cases hm : 3 ≤ m
  case neg => rw [smallIsolated hf hs h2 (by omega)]
  by_cases h : n = 2*m
  · subst n;exact isolatedSpanning hf hs h2
  apply Nat.le_antisymm _ (monotoneAR (sandwich hf hs).1 (by omega))
  apply Nat.le_trans (monotoneAR (reserveEdge hf hs (by omega) h2) (by simp [D];omega))
  rw [matchingNonspanning hm (by omega)]
  exact nonspanningD hm (by omega)

end
end Papers.arxiv_2612_35802
