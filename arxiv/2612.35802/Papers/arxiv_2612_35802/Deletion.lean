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

public import Papers.arxiv_2612_35802.Finite

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

variable {F : List Nat} {c : Coloring n} {G : Graph n}

/-- Enumerate the vertices of S in increasing host order. -/
def vertices (S : VSet n) := (List.finRange n).filter fun v => decide (S v)

@[scoped simp] theorem vertexMem {S : VSet n} {v : Fin n} : v ∈ vertices S ↔ S v := by
  simp [vertices]

theorem distinctVertices (S : VSet n) : (vertices S).Nodup :=
  List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)

/-- Colors represented after deleting v from the complete host. -/
def survivors (c : Coloring n) (v : Fin n) :=
  colors c (induced (complete n) (without (allV n) v))

@[scoped simp] theorem memSurvivors {v : Fin n} {i : Nat} :
    i ∈ survivors c v ↔ ∃ e, ¬ incident e v ∧ c e = i := by
  simp only [survivors,memColors,induced,complete,endsIn,without,allV,incident]
  grind

/-- Opposite endpoint of an incident edge, returning the first endpoint if v is absent. -/
def other (v : Fin n) (e : Edge n) := if v = e.val.1 then e.val.2 else e.val.1

theorem recover {v : Fin n} {e : Edge n} (he : incident e v) :
    edgeBetween v (other v e) = [e] := by
  rcases e with ⟨⟨a,b⟩,hab⟩
  change a.val < b.val at hab
  have hn : b ≠ a := by omega
  rcases he with rfl|rfl
  · simp [other, edgeBetween,hab]
  · simp [other, edgeBetween,hn,hab,show ¬ v.val < a.val by omega]

theorem incidentBound (G : Graph n) (v : Fin n) :
    size (fun e => G e ∧ incident e v) ≤ deg G v := by
  let I : Graph n := fun e => G e ∧ incident e v
  have hi : ((edges I).map (other v)).Nodup := by
    apply mappedDistinct (edgeListNodup I)
    intro e he f hf h
    have hx := recover ((memEdges _).mp he).2
    rw [h,recover ((memEdges _).mp hf).2] at hx
    exact (List.cons.inj hx).1.symm
  have hs := lenSubset hi (r := vertices (neighbors G v)) fun x hx => by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hg,hv⟩ := (memEdges _).mp he
    exact vertexMem.mpr ⟨e,by simp [recover hv],hg⟩
  rw [List.length_map] at hs
  exact hs

theorem deletionLoss (hr : rep c G) (v : Fin n) : lose c v ≤ deg G v := by
  let I : Graph n := fun e => G e ∧ incident e v
  have h := lenSubset (distinctErase ((completeEdges n).map c))
    (r := survivors c v ++ (edges I).map c) fun i hi => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
      obtain ⟨f,hg,he⟩ := hr.2 e
      apply List.mem_append.mpr
      by_cases hv : incident f v
      · exact Or.inr (List.mem_map.mpr ⟨f,(memEdges _).mpr ⟨hg,hv⟩,he⟩)
      exact Or.inl (memSurvivors.mpr ⟨f,hv,he⟩)
  rw [List.length_append,List.length_map] at h
  have hi : (edges I).length ≤ deg G v := incidentBound G v
  change UsesColors c ≤ (survivors c v).length + (edges I).length at h
  change UsesColors c - (survivors c v).length ≤ deg G v
  omega

/- Order-preserving relabeling of Kₙ minus v onto Kₙ₋₁. -/
/-- Increasing inclusion of the renumbered host after deleting v. -/
def skip (v : Fin n) (x : Fin (n-1)) : Fin n :=
  ⟨if x.val < v.val then x.val else x.val+1, by split <;> omega⟩

theorem skipLt (v : Fin n) (x y : Fin (n-1)) :
    (skip v x).val < (skip v y).val ↔ x.val < y.val := by
  simp only [skip]
  split <;> split <;> omega

/-- Lift an edge of the renumbered host across a vertex deletion. -/
def skipEdge (v : Fin n) (e : Edge (n-1)) : Edge n :=
  ⟨(skip v e.val.1,skip v e.val.2),(skipLt v _ _).mpr e.property⟩

theorem liftPair (v : Fin n) (x y : Fin (n-1)) :
    edgeBetween (skip v x) (skip v y) = (edgeBetween x y).map (skipEdge v) := by
  unfold edgeBetween
  by_cases h : x.val < y.val
  · simp [h,(skipLt v _ _).mpr h,skipEdge]
  have h' := mt (skipLt v x y).mp h
  by_cases hy : y.val < x.val
  · simp [h,h',hy,(skipLt v _ _).mpr hy,skipEdge]
  simp [h,h',hy,mt (skipLt v y x).mp hy]

theorem liftPath (v : Fin n) (p : WalkList (n-1)) :
    pathEdges (p.map (skip v)) = (pathEdges p).map (skipEdge v) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons,pathEdges,List.map_append,liftPair] at ih ⊢
      rw [ih]

theorem liftAvoidance (hf : avoids c F) (v : Fin n) : avoids (c ∘ skipEdge v) F := by
  rintro ⟨ps,⟨hl,hn⟩,hr⟩
  apply hf
  refine ⟨ps.map (List.map (skip v)),⟨?_,?_⟩,?_⟩
  · simpa [List.map_map,Function.comp_def] using hl
  · rw [← List.map_flatten]
    apply mappedDistinct hn
    intro x _ y _ he
    have h1 := skipLt v x y
    have h2 := skipLt v y x
    rw [he] at h1 h2
    omega
  · rw [← List.map_map,List.map_flatMap] at hr
    rw [List.flatMap_map]
    simpa only [liftPath] using hr

theorem skipOnto {v x : Fin n} (h : x ≠ v) : ∃ y, skip v y = x := by
  by_cases ha : x.val < v.val
  · exact ⟨⟨x.val,by omega⟩,by simp [skip,ha]⟩
  exact ⟨⟨x.val-1,by omega⟩,by apply Fin.ext; simp only [skip]; split <;> omega⟩

theorem survivorBound (c : Coloring n) (v : Fin n) :
    (survivors c v).length ≤ UsesColors (c ∘ skipEdge v) := by
  rw [← paletteSize]
  apply lenSubset (show (survivors c v).Nodup from distinctErase _)
  intro i hi
  obtain ⟨⟨⟨x,y⟩,hlt⟩,hh,he⟩ := memSurvivors.mp hi
  change ¬ (v = x ∨ v = y) at hh
  obtain ⟨x',rfl⟩ := skipOnto (v := v) (x := x) (by grind)
  obtain ⟨y',rfl⟩ := skipOnto (v := v) (x := y) (by grind)
  exact (memColors i).mpr ⟨⟨(x',y'), (skipLt v x' y').mp hlt⟩,trivial,he⟩

theorem deletionBound (hf : avoids c F) (v : Fin n) :
    UsesColors c ≤ antiRamsey (n-1) F + lose c v := by
  have hw := arWitness (liftAvoidance hf v)
  have hs := survivorBound c v
  change UsesColors c ≤ antiRamsey (n-1) F + (UsesColors c - (survivors c v).length)
  omega

theorem minLower {d : Nat} (hd : d ≤ n) (hg : ∀ v, d ≤ deg G v) : d ≤ minDeg G := by
  have aux (l : WalkList n) (a : Nat) (h : d ≤ a) : d ≤ (l.map (deg G)).foldl min a := by
    induction l generalizing a with
    | nil => exact h
    | cons x l ih => exact ih _ (Nat.le_min.mpr ⟨h,hg x⟩)
  exact aux _ _ hd

theorem deletionMin (hf : avoids c F) :
    everyMin c (UsesColors c - antiRamsey (n-1) F) := by
  intro G hr
  have h (v : Fin n) : UsesColors c - antiRamsey (n-1) F ≤ deg G v := by
    have := deletionBound hf v
    have := deletionLoss hr v
    omega
  apply minLower _ h
  cases n with
  | zero => have := colorCap c; omega
  | succ k =>
    apply Nat.le_trans (h ⟨0,by omega⟩)
    unfold deg card
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

end
end Papers.arxiv_2612_35802
