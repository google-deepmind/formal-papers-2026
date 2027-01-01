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

public import Papers.arxiv_2612_35802.Deletion

@[expose] public section

namespace Papers.arxiv_2612_35802

open Classical
noncomputable section
variable {n m : Nat}

/- §1.1–1.3. Single-component patterns are permitted in auxiliary statements. -/
/-- Every component order is a positive even integer. -/
def allEven (F : List Nat) := ∀ k ∈ F, 2 ≤ k ∧ k % 2 = 0
/-- The vertex-order list of an m-edge matching. -/
def matching (m : Nat) := List.replicate m 2
/-- Two paths on 2a and 2b vertices. -/
def pair (a b : Nat) := [2*a, 2*b]
/-- The pattern consisting of a path on 2m − 2 vertices and a disjoint edge. -/
def D (m : Nat) := [2*m-2, 2]
/-- A realization of the pattern using only edges of G, with extra edges permitted. -/
def copyIn (G : Graph n) (F : List Nat) :=
  ∃ ps, IsCopy F ps ∧ subgraph (onEdges (ps.flatMap pathEdges)) G
/-- Non-induced pattern containment, tested on each realization of F. -/
def contained (H F : List Nat) :=
  ∀ (N : Nat) (ps : List (WalkList N)), IsCopy F ps →
    copyIn (onEdges (ps.flatMap pathEdges)) H
/-- A division of the components into two nonempty groups of orders 2a and 2b. -/
def splitOrders (F : List Nat) (a b : Nat) :=
  ∃ U V, U ≠ [] ∧ V ≠ [] ∧ F.Perm (U ++ V) ∧ U.sum = 2*a ∧ V.sum = 2*b

variable {F H : List Nat} {a b : Nat} {c : Coloring n} {G : Graph n}


theorem pairEnds {e : Edge n} {x y : Fin n} (he : e ∈ edgeBetween x y) :
    incident e x ∧ incident e y ∧ (∀ v, incident e v → v = x ∨ v = y) := by
  unfold edgeBetween at he
  split at he
  · obtain rfl := List.mem_singleton.mp he
    simp [incident]
  split at he
  · obtain rfl := List.mem_singleton.mp he
    simp [incident, or_comm]
  simp at he

theorem pathEnds {p : WalkList n} {e : Edge n} (he : e ∈ pathEdges p) :
    ∀ v, incident e v → v ∈ p := by
  induction p with
  | nil => simp [pathEdges] at he
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathEdges] at he
    | cons y ys =>
      rw [pathEdges] at he
      intro v hv
      rcases List.mem_append.mp he with h|h
      · rcases (pairEnds h).2.2 v hv with rfl|rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih h _ hv)

theorem pathDistinct {p : WalkList n} (hp : p.Nodup) : (pathEdges p).Nodup := by
  induction p with
  | nil => simp [pathEdges]
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathEdges]
    | cons y ys =>
      obtain ⟨hx,ht⟩ := List.nodup_cons.mp hp
      rw [pathEdges,List.nodup_append]
      refine ⟨?_,ih ht,?_⟩
      · unfold edgeBetween
        split
        · simp
        · split <;> simp
      · rintro e he f hf rfl
        exact hx (pathEnds hf _ (pairEnds he).1)

theorem copyDistinct {ps : List (WalkList n)} (hp : ps.flatten.Nodup) :
    (ps.flatMap pathEdges).Nodup := by
  obtain ⟨h1,h2⟩ := List.pairwise_flatten.mp hp
  apply List.pairwise_flatMap.mpr
  refine ⟨fun p h => pathDistinct (h1 p h), List.Pairwise.imp ?_ h2⟩
  rintro p q h e he f hf rfl
  exact h _ (pathEnds he e.val.1 (Or.inl rfl)) _ (pathEnds hf e.val.1 (Or.inl rfl)) rfl

theorem repCopy (hr : rep c G) (hcopy : copyIn G F) : HasRainbowCopy c F := by
  obtain ⟨ps,hp,hs⟩ := hcopy
  exact ⟨ps,hp,mappedDistinct (copyDistinct hp.2)
    fun e he f hf => repInject hr.1 (hs e he) (hs f hf)⟩

theorem rainbowContain (hsub : contained H F) (h : HasRainbowCopy c F) : HasRainbowCopy c H := by
  obtain ⟨ps,hp,hr⟩ := h
  obtain ⟨qs,hq,hs⟩ := hsub _ ps hp
  exact ⟨qs,hq,mappedDistinct (copyDistinct hq.2) fun e he f hf =>
    injectList hr (hs e he) (hs f hf)⟩

theorem monotoneAR (hsub : contained H F) (hn : F.sum ≤ n) :
    antiRamsey n H ≤ antiRamsey n F := by
  let _ := hn
  apply arBound.mpr
  intro d h
  exact arWitness (c := d) (F := F) (fun hf => h (rainbowContain hsub hf))

theorem pathAppend (p q : WalkList n) :
    ∀ e ∈ pathEdges p ++ pathEdges q, e ∈ pathEdges (p ++ q) := by
  induction p with
  | nil => simp [pathEdges]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases q with
      | nil => simp [pathEdges]
      | cons y ys =>
        intro e he
        simp only [pathEdges, List.nil_append] at he
        exact List.mem_append_right _ he
    | cons y ys =>
      intro e he
      rw [pathEdges,List.append_assoc] at he
      rw [List.cons_append,List.cons_append,pathEdges]
      exact List.mem_append.mpr ((List.mem_append.mp he).imp_right (ih e))

theorem cutPath (L : List Nat) (p : WalkList n) (h : p.length = L.sum) :
    ∃ ps : List (WalkList n), ps.map List.length = L ∧ ps.flatten = p ∧
      ∀ e ∈ ps.flatMap pathEdges, e ∈ pathEdges p := by
  induction L generalizing p with
  | nil =>
    simp at h
    exact ⟨[],rfl,h.symm,by simp⟩
  | cons a L ih =>
    rw [List.sum_cons] at h
    obtain ⟨qs,hl,hq,hs⟩ := ih (p.drop a) (by rw [List.length_drop]; omega)
    refine ⟨p.take a :: qs,by simp [hl,List.length_take,h],by simp [hq],?_⟩
    intro e he
    rw [List.flatMap_cons] at he
    have he' := pathAppend (p.take a) (p.drop a) e
      (List.mem_append.mpr ((List.mem_append.mp he).imp_right (hs e)))
    simpa using he'

theorem permPieces {α : Type} {f : α → Nat} (hp : F.Perm H) {ps : List α} (h : ps.map f = F) :
    ∃ qs, qs.map f = H ∧ ps.Perm qs := by
  induction hp generalizing ps with
  | nil =>
    exact ⟨ps,h,.refl _⟩
  | cons x hp ih =>
    obtain ⟨p,ps,rfl,rfl,he⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨qs,hq,hr⟩ := ih he
    exact ⟨p::qs,by simp [hq],.cons _ hr⟩
  | swap x y l =>
    obtain ⟨p,ps,rfl,rfl,he⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨q,qs,rfl,rfl,hq⟩ := List.map_eq_cons_iff.mp he
    exact ⟨q::p::qs,by simp [hq],.swap _ _ _⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨qs,hq,hr⟩ := ih1 h
    obtain ⟨rs,hs,ht⟩ := ih2 hq
    exact ⟨rs,hs,.trans hr ht⟩

theorem permCopy (hp : F.Perm H) (hc : copyIn G F) : copyIn G H := by
  obtain ⟨ps,⟨hl,hd⟩,hs⟩ := hc
  obtain ⟨qs,hq,hr⟩ := permPieces hp hl
  refine ⟨qs,⟨hq,hr.flatten.nodup_iff.mp hd⟩,?_⟩
  intro e he
  obtain ⟨p,hp',he'⟩ := List.mem_flatMap.mp he
  exact hs e (List.mem_flatMap.mpr ⟨p,hr.mem_iff.mpr hp',he'⟩)

theorem cutPair {U V : List Nat} (h : F.Perm (U ++ V)) :
    contained F [U.sum,V.sum] := by
  intro N ps hc
  obtain ⟨p,t,rfl,hl,ht⟩ := List.map_eq_cons_iff.mp hc.1
  obtain ⟨q,rfl,hq⟩ := List.map_eq_singleton_iff.mp ht
  obtain ⟨P,hP,fP,eP⟩ := cutPath U p hl
  obtain ⟨Q,hQ,fQ,eQ⟩ := cutPath V q hq
  apply permCopy h.symm
  refine ⟨P++Q,⟨by simp [hP,hQ],by simpa [fP,fQ] using hc.2⟩,?_⟩
  intro e he
  simp only [onEdges,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.mem_append] at he ⊢
  exact he.imp (eP e) (eQ e)

theorem matchingSum (m : Nat) : (matching m).sum = 2*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (List.replicate (m+1) 2).sum = _
    rw [List.replicate_succ,List.sum_cons]
    change 2 + (matching m).sum = _
    omega

theorem matchingAdd (a b : Nat) : matching (a+b) = matching a ++ matching b := by
  unfold matching
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem perfectPieces (ps : List (WalkList n)) (he : allEven (ps.map List.length))
    (hs : ps.flatten.length = 2*m) :
    ∃ qs : List (WalkList n), qs.map List.length = matching m ∧ qs.flatten = ps.flatten ∧
      ∀ e ∈ qs.flatMap pathEdges, e ∈ ps.flatMap pathEdges := by
  induction ps generalizing m with
  | nil =>
    have hm : m = 0 := by simp at hs; omega
    subst m
    exact ⟨[],rfl,rfl,by simp⟩
  | cons p ps ih =>
    have h := (he p.length (by simp)).2
    rw [List.flatten_cons,List.length_append] at hs
    have ht : allEven (ps.map List.length) := fun k hk => he k (List.mem_cons_of_mem _ hk)
    obtain ⟨qs,hq,hf,heq⟩ := ih (m := m-p.length/2) ht (by omega)
    obtain ⟨rs,hr,hfr,her⟩ := cutPath (matching (p.length/2)) p (by rw [matchingSum];omega)
    refine ⟨rs++qs,?_,by simp [hf,hfr],?_⟩
    · rw [List.map_append,hr,hq,← matchingAdd,show p.length/2+(m-p.length/2)=m by omega]
    intro e he'
    rw [List.flatMap_append] at he'
    rw [List.flatMap_cons]
    exact List.mem_append.mpr ((List.mem_append.mp he').imp (her e) (heq e))

theorem sandwich (he : allEven F) (hs : F.sum = 2*m) :
    contained (matching m) F ∧ contained F [2*m] := by
  constructor
  · intro N ps hp
    obtain ⟨qs,hq,hf,hg⟩ := perfectPieces (m := m) ps (by rw [hp.1];exact he)
      (by rw [List.length_flatten,hp.1,hs])
    exact ⟨qs,⟨hq,by rw [hf];exact hp.2⟩,hg⟩
  · intro N ps hp
    obtain ⟨p,rfl,hp'⟩ := List.map_eq_singleton_iff.mp hp.1
    obtain ⟨qs,hq,hf,hg⟩ := cutPath F p (hp'.trans hs.symm)
    refine ⟨qs,⟨hq,by simpa [hf] using hp.2⟩,?_⟩
    intro e he'
    exact List.mem_flatMap.mpr ⟨p,by simp,hg e he'⟩

theorem sumEven (he : allEven F) : F.sum % 2 = 0 := by
  induction F with
  | nil => rfl
  | cons x xs ih =>
    have hx := (he _ (List.mem_cons_self ..)).2
    have ht := ih fun _ hk => he _ (List.mem_cons_of_mem _ hk)
    rw [List.sum_cons]
    omega

theorem sumLower {k : Nat} (hf : ∀ x ∈ F, k ≤ x) : k*F.length ≤ F.sum := by
  induction F with
  | nil => simp
  | cons x xs ih =>
    have hx := hf _ (List.mem_cons_self ..)
    have ht := ih fun _ hk => hf _ (List.mem_cons_of_mem _ hk)
    rw [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem fourMin (he : allEven F) (h2 : 2 ∉ F) : ∀ k ∈ F, 4 ≤ k := by
  intro k hk
  obtain ⟨ha,hb⟩ := he _ hk
  have : k ≠ 2 := by intro h;exact h2 (h ▸ hk)
  omega

theorem splitExists (hf : IsEvenLinearForest F) (hs : F.sum = 2*m) (h2 : 2 ∉ F) :
    ∃ a b, 2 ≤ a ∧ a ≤ b ∧ a+b = m ∧ splitOrders F a b := by
  have hl := hf.1
  have h4 := fourMin hf.2 h2
  cases F with
  | nil => simp at hl
  | cons x xs =>
    have hx := h4 _ (List.mem_cons_self ..)
    have hx' := (hf.2 _ (List.mem_cons_self ..)).2
    have ht := sumLower (F := xs) (k := 4) fun _ h => h4 _ (List.mem_cons_of_mem _ h)
    rw [List.length_cons] at hl
    rw [List.sum_cons] at hs
    have hne : xs ≠ [] := by intro h; simp [h] at hl
    by_cases h : x ≤ xs.sum
    · exact ⟨x/2,xs.sum/2,by omega,by omega,by omega,[x],xs,by simp,hne,
        .refl _,by simp;omega,by omega⟩
    exact ⟨xs.sum/2,x/2,by omega,by omega,by omega,xs,[x],hne,by simp,
      List.perm_append_comm (l₁ := [x]),by omega,by simp;omega⟩

theorem concatenate (hs : splitOrders F a b) : contained F (pair a b) := by
  obtain ⟨U,V,_,_,hp,hu,hv⟩ := hs
  unfold pair
  rw [← hu,← hv]
  exact cutPair hp

theorem reserveEdge (hf : allEven F) (hs : F.sum = 2*m) (hm : 2 ≤ m) (h2 : 2 ∈ F) :
    contained F (D m) := by
  let _ := hf
  let _ := hm
  obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp h2
  have hp : (U++2::V).Perm ((U++V)++[2]) :=
    List.perm_middle.trans (List.perm_append_comm (l₁ := [2]))
  have h := cutPair (U := U++V) (V := [2]) hp
  have he : (U++V).sum = 2*m-2 := by
    simp only [List.sum_append,List.sum_cons] at hs ⊢
    omega
  rw [he] at h
  exact h

theorem onlyPair {k : Nat} (hk : 0 < k) (hl : 2 ≤ F.length)
    (hf : ∀ x ∈ F, k ≤ x) (hs : F.sum = k+k) : F = [k,k] := by
  match F with
  | [] | [_] => simp at hl
  | x::y::xs =>
    have hx := hf x (by simp)
    have hy := hf y (by simp)
    have ht := sumLower (F := xs) (k := k) fun z h => hf _ (by simp [h])
    simp only [List.sum_cons] at hs
    have hnil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons z zs => rw [List.length_cons,Nat.mul_succ] at ht;omega
    rw [hnil, show x=k by omega, show y=k by omega]

theorem onlyTwoEdges (hf : IsEvenLinearForest F) (hs : F.sum = 4) : F = [2,2] :=
  onlyPair (by decide) hf.1 (fun k h => (hf.2 k h).1) hs

theorem onlyTwoFours (hf : IsEvenLinearForest F) (hs : F.sum = 8) (h2 : 2 ∉ F) :
    F = [4,4] := onlyPair (by decide) hf.1 (fourMin hf.2 h2) hs

end
end Papers.arxiv_2612_35802
