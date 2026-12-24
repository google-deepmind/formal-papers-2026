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

public import Papers.arxiv_2612_35802.PathTools

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

variable {G : Graph n} {S T : VSet n} {x y : Fin n} {c : Coloring n}

theorem minAt (G : Graph n) (x : Fin n) : minDeg G ≤ deg G x := by
  have h (l : List Nat) (a : Nat) : l.foldl min a ≤ a ∧
      (∀ b ∈ l, l.foldl min a ≤ b) := by
    induction l generalizing a with
    | nil => simp
    | cons i t ih =>
      rw [List.foldl_cons]
      have h := ih (min a i)
      refine ⟨by omega,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · omega
      exact h.2 _ hb
  exact (h _ _).2 _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)

theorem adjNe (h : adj G x y) : x ≠ y := by
  rintro rfl
  simp [adj,edgeBetween] at h

theorem edgeAdj {e : Edge n} (he : G e) : adj G e.val.1 e.val.2 :=
  ⟨e,by simp [edgeBetween,e.property],he⟩

theorem pathPropagate {p : WalkList n} (hp : pathOn G S p) (hh : p.head? = some x)
    (hl : p.getLast? = some y) (hx : T x)
    (hs : ∀ i j, T i → S i → S j → adj G i j → T j) : T y := by
  induction p generalizing x with
  | nil => simp at hh
  | cons z t ih =>
    simp at hh
    subst z
    cases t with
    | nil => simp at hl;exact hl ▸ hx
    | cons w t =>
      have hi := hp.2.2.1
      have hq := hp.2.2.2
      unfold subgraph pathGraph onEdges at hq
      rw [pathEdges] at hq
      have hn : x ∉ w::t := (List.nodup_cons.mp hp.2.1).1
      obtain ⟨e,he⟩ := pairExists (x := x) (y := w) (by grind)
      have ha : adj G x w := ⟨e,by simp [he],hq e (by simp [he])⟩
      apply ih (x := w) _ rfl hl (hs _ _ hx (hi _ (by simp [verts])) (hi _ (by simp [verts])) ha)
      exact ⟨by simp,(List.nodup_cons.mp hp.2.1).2,
        fun i h => hi i (List.mem_cons_of_mem _ h),
        fun e h => hq e (List.mem_append.mpr (Or.inr h))⟩

theorem propagate (hc : connected G S) (hsx : S x) (htx : T x)
    (hs : ∀ i j, T i → S i → S j → adj G i j → T j) : inside S T := by
  intro y hy
  obtain ⟨p,h,hx,hy'⟩ := hc.2 _ _ hsx hy
  exact pathPropagate h hx hy' htx hs

theorem closedSwap {B : VSet n} {e : Edge n} (hr : rep c G)
    (hc : component (swapIn c G e) (allV n) B) (hn : ∀ f, ¬ bridge G f)
    (hx : B x) (ha : adj G x y) : B y := by
  obtain ⟨f,hf,hg⟩ := ha
  by_cases he : c f = c e
  · have hh : ∃ p, pathOn (fun g => G g ∧ g ≠ f) (allV n) p ∧
        p.head? = some f.val.1 ∧ p.getLast? = some f.val.2 := by
      exact Classical.byContradiction (fun h => hn _ ⟨hg,h⟩)
    obtain ⟨p,h,h1,h2⟩ := hh
    have hw : ∀ i j, adj (fun g => G g ∧ g ≠ f) i j → adj (swapIn c G e) i j := by
      rintro i j ⟨g,h',hg',hne⟩
      exact ⟨g,h',Or.inr ⟨hg',fun eq => hne (repInject hr.1 hg' hg (eq.trans he.symm))⟩⟩
    rcases pairVertices hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pathPropagate h h1 h2 hx (fun i j hi _ _ a => hc.2.2 _ _ hi trivial (hw i j a))
    exact Classical.byContradiction fun hneg =>
      pathPropagate h h1 h2 (T := outside B) hneg (fun i j hi _ _ a hj =>
        hi (hc.2.2 _ _ hj trivial (adjSym (hw i j a)))) hx
  exact hc.2.2 _ _ hx trivial ⟨f,hf,Or.inr ⟨hg,he⟩⟩

theorem disjointCard (ha : apart S T) {B : VSet n} (hs : inside S B) (ht : inside T B) :
    card S + card T ≤ card B := by
  have h : (vertices S ++ vertices T).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinctVertices _,distinctVertices _,?_⟩
    rintro i hi j hj rfl
    exact ha i (vertexMem.mp hi) (vertexMem.mp hj)
  have h' := lenSubset h (r := vertices B) (by
    intro i hi
    rw [List.mem_append,vertexMem,vertexMem] at hi
    exact vertexMem.mpr (hi.elim (hs _) (ht _)))
  rw [List.length_append] at h'
  exact h'

theorem bridgeSide {f : Edge n} {B : VSet n} (hm : 3 ≤ m) (hd : m-1 ≤ minDeg G)
    (ha : incident f x) (hb : component (fun g => G g ∧ g ≠ f) (allV n) B)
    (hx : B x) : m ≤ card B := by
  have hl : m-1 ≤ card (neighbors G x) := Nat.le_trans hd (minAt G x)
  have hex : ∃ y, adj G x y ∧ ¬ incident f y := by
    apply Classical.byContradiction
    intro hn
    have h : card (neighbors G x) ≤ 1 := by
      rcases ha with ha | ha
      · exact lenSubset (distinctVertices _) (r := [f.val.2]) (fun y hy => by
          have hy' : adj G x y := vertexMem.mp hy
          have := adjNe hy'
          have hi : incident f y := Classical.byContradiction (fun h => hn ⟨y,hy',h⟩)
          unfold incident at hi;grind)
      exact lenSubset (distinctVertices _) (r := [f.val.1]) (fun y hy => by
        have hy' : adj G x y := vertexMem.mp hy
        have := adjNe hy'
        have hi : incident f y := Classical.byContradiction (fun h => hn ⟨y,hy',h⟩)
        unfold incident at hi;grind)
    omega
  obtain ⟨y,⟨e,he,hg⟩,hn⟩ := hex
  have hy := hb.2.2 x y hx trivial ⟨e,he,hg,fun eq => hn (eq ▸ (pairEnds he).2.1)⟩
  have hu : inside (neighbors G y) B := by
    rintro z ⟨g,hg',hgz⟩
    exact hb.2.2 _ _ hy trivial ⟨g,hg',hgz,fun eq => hn (eq ▸ (pairEnds hg').1)⟩
  have hs := cardStrict hu hy (fun h => adjNe h rfl)
  have ht : m-1 ≤ card (neighbors G y) := Nat.le_trans hd (minAt G y)
  omega


end
end Papers.arxiv_2612_35802
