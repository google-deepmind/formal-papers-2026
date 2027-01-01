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

public import Papers.arxiv_2612_35802.Packing

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

variable {S : VSet n} {G : Graph n} {c : Coloring n}

/-- An injective numerical edge label at least two. -/
def edgeCode (e : Edge n) := 2 + n*e.val.1.val + e.val.2.val
/-- Give the edges inside S separate labels and all remaining edges color zero. -/
def cliqueColor (S : VSet n) : Coloring n := fun e => if endsIn S e then edgeCode e else 0
/-- Give the edges meeting S separate labels and all remaining edges color zero. -/
def linearColor (S : VSet n) : Coloring n := fun e => if meets S e then edgeCode e else 0


theorem nextChoose (k : Nat) : chooseTwo (k+1) = chooseTwo k + k := by
  cases k with
  | zero => rfl
  | succ a =>
    unfold chooseTwo
    rw [Nat.succ_sub_one,Nat.succ_sub_one,show (a+1+1)*(a+1)=(a+1)*a+2*(a+1) by grind]
    omega

theorem twiceChoose (k : Nat) : 2*chooseTwo k + k = k*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nextChoose]; grind

theorem splitSize (G H J : Graph n) (hu : ∀ e, G e ↔ H e ∨ J e)
    (hd : ∀ e, H e → ¬ J e) : size G = size H + size J := by
  unfold size
  rw [← List.length_append]
  refine lenAgree (edgeListNodup _) (List.nodup_append.mpr
    ⟨edgeListNodup _,edgeListNodup _,?_⟩) ?_
  · rintro e he _ hf rfl
    exact hd e ((memEdges _).mp he) ((memEdges _).mp hf)
  · intro e
    simp [hu]

theorem pairExists {x y : Fin n} (h : x ≠ y) : ∃ e, edgeBetween x y = [e] := by
  unfold edgeBetween
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  omega

theorem pairVertices {x y : Fin n} {e : Edge n} (h : e ∈ edgeBetween x y) :
    (e.val.1 = x ∧ e.val.2 = y) ∨ (e.val.1 = y ∧ e.val.2 = x) := by
  unfold edgeBetween at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    exact Or.inl ⟨rfl,rfl⟩
  split at h
  · obtain rfl := List.mem_singleton.mp h
    exact Or.inr ⟨rfl,rfl⟩
  simp at h

theorem starCount (x : Fin n) (T : VSet n) (hx : ¬ T x) :
    size (n := n) (fun e => incident e x ∧ T (other x e)) = card T := by
  let I : Graph n := fun e => incident e x ∧ T (other x e)
  have hi : ((edges I).map (other x)).Nodup := by
    apply mappedDistinct (edgeListNodup I)
    intro e he f hf h
    have h' := recover ((memEdges _).mp he).1
    rw [h,recover ((memEdges _).mp hf).1] at h'
    exact (List.cons.inj h').1.symm
  change (edges I).length = (vertices T).length
  rw [← List.length_map (f := other x)]
  apply lenAgree hi (distinctVertices _)
  intro y
  rw [List.mem_map,vertexMem]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact ((memEdges _).mp he).2
  · intro hy
    have hn : x ≠ y := by grind
    obtain ⟨e,he⟩ := pairExists hn
    have hm : e ∈ edgeBetween x y := by simp [he]
    have h : other x e = y := by
      unfold other
      rcases pairVertices hm with h|h <;> simp [h.1,h.2,hn]
    exact ⟨e,(memEdges _).mpr ⟨(pairEnds hm).1,by rw [h];exact hy⟩,h⟩

theorem cliqueCountList (p : WalkList n) (hp : p.Nodup) :
    size (endsIn (verts p)) = chooseTwo p.length := by
  induction p with
  | nil =>
    have h : edges (endsIn (verts ([] : WalkList n))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e
      simp [endsIn,verts]
    unfold size
    rw [h]
    simp [chooseTwo]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hp
    rw [List.length_cons,nextChoose,← ih ht]
    have hs : card (verts xs) = xs.length :=
      lenAgree (distinctVertices _) ht (fun _ => vertexMem)
    rw [← hs,← starCount x (verts xs) hx]
    apply splitSize
    · intro e
      have h := e.property
      have hn : e.val.1 ≠ e.val.2 := by omega
      simp only [endsIn,verts,List.mem_cons,incident,other]
      split <;> grind
    · intro e
      simp only [endsIn,verts,incident,other]
      grind

theorem cliqueCount (S : VSet n) : size (endsIn S) = chooseTwo (card S) := by
  have h : verts (vertices S) = S := funext fun _ => propext vertexMem
  have he := cliqueCountList _ (distinctVertices S)
  rw [h] at he
  exact he

theorem cardList {p : WalkList n} (hp : p.Nodup) : card (verts p) = p.length :=
  lenAgree (distinctVertices _) hp (fun _ => vertexMem)

theorem getSet (k : Nat) (hk : k ≤ n) : ∃ S : VSet n, card S = k := by
  refine ⟨verts ((List.finRange n).take k),?_⟩
  rw [cardList (List.Nodup.sublist (List.take_sublist _ _) (List.nodup_finRange _))]
  simp [Nat.min_eq_left hk]

theorem cardAll (n : Nat) : card (allV n) = n := by
  have h : allV n = verts (List.finRange n) := funext fun v =>
    propext ⟨fun _ => List.mem_finRange v,fun _ => trivial⟩
  rw [h,cardList (List.nodup_finRange n),List.length_finRange]

theorem cardOutside (S : VSet n) : card S + card (outside S) = n := by
  apply Eq.trans _ (cardAll n) -- pass to a partition of the vertex list
  change (vertices S).length + (vertices (outside S)).length = _
  rw [← List.length_append]
  refine lenAgree (List.nodup_append.mpr ⟨distinctVertices _,distinctVertices _,?_⟩)
    (distinctVertices (allV n)) ?_
  · rintro x hx _ hy rfl
    exact vertexMem.mp hy (vertexMem.mp hx)
  intro v
  change _ ↔ v ∈ vertices (allV n)
  simp only [List.mem_append,vertexMem,allV,outside]
  exact iff_of_true (Classical.em _) trivial

theorem completeCount (n : Nat) : size (complete n) = chooseTwo n := by
  have h : complete n = endsIn (allV n) := funext fun _ =>
    propext ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  rw [h,cliqueCount,cardAll]

theorem meetingCount (S : VSet n) :
    size (meets S) + chooseTwo (card S+1) = card S*n := by
  have h := splitSize (complete n) (meets S) (endsIn (outside S))
    (by simp only [complete,meets,endsIn,outside];grind)
    (by simp only [meets,endsIn,outside];grind)
  rw [completeCount,cliqueCount] at h
  have ho := cardOutside S
  have h1 := twiceChoose n
  have h2 := twiceChoose (card S)
  have h3 := twiceChoose (card (outside S))
  have eq : n*n + (card S)*(card S) = (card (outside S))^2 + 2*(card S*n) := by
    have aux (x y z : Nat) (hz : x+y=z) : z*z + x*x = y^2+2*(x*z) := by subst z; grind
    exact aux _ _ _ ho
  rw [Nat.pow_two] at eq
  rw [nextChoose]
  omega

theorem edgeCodeInj {e f : Edge n} (h : edgeCode e = edgeCode f) : e = f := by
  have h1 : n*e.val.1.val + e.val.2.val = n*f.val.1.val + f.val.2.val := by
    unfold edgeCode at h
    omega
  have hn : 0 < n := Nat.zero_lt_of_lt e.val.2.isLt
  have he := congrArg (fun a => a/n) h1
  simp only [Nat.mul_add_div hn,Nat.div_eq_of_lt e.val.2.isLt,Nat.div_eq_of_lt f.val.2.isLt,
    Nat.add_zero] at he
  rw [he] at h1
  exact Subtype.ext (Prod.ext (Fin.ext he) (Fin.ext (Nat.add_left_cancel h1)))

theorem outsidePair (hs : card S + 2 ≤ n) : ∃ e, endsIn (outside S) e := by
  have hl : 2 ≤ (vertices (outside S)).length := by
    change 2 ≤ card (outside S)
    have := cardOutside S
    omega
  have hd := distinctVertices (outside S)
  generalize he : vertices (outside S) = l at hl hd
  match l with
  | [] | [_] => simp at hl
  | x::y::l =>
    have hx : outside S x := vertexMem.mp (by rw [he];simp)
    have hy : outside S y := vertexMem.mp (by rw [he];simp)
    obtain ⟨e,he'⟩ := pairExists (x := x) (y := y) (by simp at hd;grind)
    have hv := pairVertices (e := e) (x := x) (y := y) (by simp [he'])
    exact ⟨e,by unfold endsIn; grind⟩

theorem patternPalette (h : ∀ e, c e = if G e then edgeCode e else 0) (h0 : ∃ e, ¬ G e) :
    UsesColors c = size G + 1 := by
  have hi : ((edges G).map edgeCode).Nodup :=
    mappedDistinct (edgeListNodup G) fun _ _ _ _ => edgeCodeInj
  have hn : (0::(edges G).map edgeCode).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,hi⟩
    intro h'
    obtain ⟨e,_,he⟩ := List.mem_map.mp h'
    unfold edgeCode at he
    omega
  rw [← paletteSize]
  have he : (colors c (complete n)).length = (0::(edges G).map edgeCode).length := by
    apply lenAgree (show (colors c (complete n)).Nodup from distinctErase _) hn
    intro i
    rw [memColors,List.mem_cons,List.mem_map]
    constructor
    · rintro ⟨e,_,rfl⟩
      rw [h]
      split
      · exact Or.inr ⟨e,(memEdges _).mpr (by assumption),rfl⟩
      exact Or.inl rfl
    · rintro (rfl|⟨e,hg,rfl⟩)
      · obtain ⟨e,he⟩ := h0
        exact ⟨e,trivial,by simp [h,he]⟩
      exact ⟨e,trivial,by simp [h,(memEdges _).mp hg]⟩
  simpa [size] using he

theorem cliquePalette (hs : card S+2 ≤ n) : UsesColors (cliqueColor S) = chooseTwo (card S)+1 := by
  obtain ⟨e,he⟩ := outsidePair hs
  rw [patternPalette (c := cliqueColor S) (G := endsIn S) (fun _ => rfl) ⟨e,fun h => he.1 h.1⟩,cliqueCount]

theorem linearPalette (hm : 3 ≤ m) (hn : 2*m ≤ n) (hs : card S = m-2) :
    UsesColors (linearColor S) = L m n := by
  obtain ⟨e,he⟩ := outsidePair (S := S) (by omega)
  rw [patternPalette (c := linearColor S) (G := meets S) (fun _ => rfl) ⟨e,fun h => h.elim he.1 he.2⟩]
  have h := meetingCount S
  rw [hs,show m-2+1=m-1 by omega] at h
  unfold L
  omega

end
end Papers.arxiv_2612_35802
