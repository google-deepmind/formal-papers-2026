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

public import Papers.arxiv_2612_35802.Positions

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

variable {P Q : WalkList n} {x y : Fin n} {G : Graph n} {i : Nat}

theorem pathReverse {S : VSet n} (hp : pathOn G S P) : pathOn G S P.reverse :=
  ⟨by simpa using hp.1,(List.reverse_perm _).symm.nodup hp.2.1,
    fun _ h => hp.2.2.1 _ (List.mem_reverse.mp h),linkReverse hp.2.2.2 hp.2.1⟩

theorem joinBound (hp : pathOn G (allV n) P) (hq : pathOn G (allV n) Q)
    (hdis : apart (verts P) (verts Q)) (hx : endpoint P x) (hy : Q.head? = some y)
    (ha : adj G x y) (hm : 0 < m) (hno : ¬ hasPath G (allV n) m) :
    P.length + Q.length < m := by
  have aux (T : WalkList n) (ht : pathOn G (allV n) T) (he : T.Perm P)
      (hl : T.getLast? = some x) : P.length + Q.length < m := by
    have hpq : pathOn G (allV n) (T ++ Q) := by
      refine ⟨by simp [ht.1],List.nodup_append.mpr ⟨ht.2.1,hq.2.1,?_⟩,
        fun _ _ => trivial,linkJoin ht.2.2.2 hq.2.2.2 hl hy ha⟩
      rintro i hi j hj rfl
      exact hdis i (he.mem_iff.mp hi) hj
    apply Classical.byContradiction
    intro h
    exact hno (pathLengthDown hpq hm (by rw [List.length_append,he.length_eq];omega))
  rcases hx with h|h
  · exact aux _ (pathReverse hp) (List.reverse_perm _) (by rw [List.getLast?_reverse,h])
  exact aux P hp (.refl _) h

theorem positionBounds (hm : 3 ≤ m) (hp : pathOn G (allV n) P) (hl : P.length = 2*m-1)
    (hq : pathOn G (outside (verts P)) Q) (hx : endpoint Q x) (hy : P[i]? = some y)
    (ha : adj G x y) (hno : ¬ hasPath G (allV n) (2*m)) :
    Q.length ≤ i ∧ i + Q.length < P.length := by
  have hi := (List.getElem?_eq_some_iff.mp hy).choose
  have huv (j : Nat) := linkSplit (G := G) (P := P.take j) (Q := P.drop j)
    (by rw [List.take_append_drop];exact hp.2.2.2)
  have ht : pathOn G (allV n) (P.take (i+1)) :=
    ⟨by intro he;have := congrArg List.length he;rw [List.length_take,List.length_nil] at this;omega,
     hp.2.1.sublist (List.take_sublist _ _),fun _ _ => trivial,(huv _).1⟩
  have hd : pathOn G (allV n) (P.drop i) :=
    ⟨by intro he;have := congrArg List.length he;rw [List.length_drop,List.length_nil] at this;omega,
     hp.2.1.sublist (List.drop_sublist _ _),fun _ _ => trivial,(huv _).2⟩
  have he : (P.take (i+1)).reverse.head? = some y := by
    rw [List.head?_reverse,List.getLast?_eq_getElem?,List.length_take,
      Nat.min_eq_left (by omega),Nat.add_sub_cancel,List.getElem?_take_of_lt (by omega)]
    exact hy
  have ht' := pathWiden hq (T := allV n) (fun _ _ => trivial)
  have h1 := joinBound ht' (pathReverse ht)
    (fun _ h h' => hq.2.2.1 _ h (List.mem_of_mem_take (List.mem_reverse.mp h')))
    hx he ha (by omega) hno
  have h2 := joinBound ht' hd
    (fun _ h h' => hq.2.2.1 _ h ((List.drop_sublist _ _).subset h'))
    hx (by rw [List.head?_drop,hy]) ha (by omega) hno
  rw [List.length_reverse,List.length_take] at h1
  rw [List.length_drop] at h2
  omega

theorem spacedSentinel {A : VSet n} (h : spaced A P) (hx : ¬ A x) :
    2*hits A P ≤ P.length+1 ∧ (2*hits A P = P.length+1 →
      ∀ i v, P[i]? = some v → (A v ↔ i%2 = 0)) := by
  have hs : spaced A (P ++ [x]) := by
    intro i a b ha hb
    by_cases hi : i+1 < P.length
    · rw [List.getElem?_append_left (by omega)] at ha hb
      exact h i a b ha hb
    rw [List.getElem?_append_right (by omega)] at hb
    have hle := (List.getElem?_eq_some_iff.mp hb).choose
    rw [List.length_singleton] at hle
    rw [show i+1-P.length = 0 by omega,List.getElem?_cons_zero] at hb
    exact fun _ => (Option.some.inj hb) ▸ hx
  have hl := spacedBound hs (by simp [hx])
  have he : hits A (P ++ [x]) = hits A P := by simp [hits,hx]
  rw [he,List.length_append,List.length_singleton] at hl
  exact ⟨hl.1,fun e i v hv => hl.2 e i v (by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).choose,hv])⟩

/-- The middle segment obtained by trimming r positions from each end of P. -/
def middleList (P : WalkList n) (r : Nat) :=
  (P.drop r).take (P.length - 2*r)

theorem inMiddle {r j : Nat} :
    (middleList P r)[j]? = some y ↔ j < P.length-2*r ∧ P[r+j]? = some y := by
  unfold middleList
  rw [List.getElem?_take,List.getElem?_drop]
  split <;> simp_all <;> omega

theorem middleSpaced {r : Nat} {A : VSet n} (h : spaced A P) : spaced A (middleList P r) := by
  intro i a b h1 h2
  exact h (r+i) a b (inMiddle.mp h1).2 (by rw [Nat.add_assoc];exact (inMiddle.mp h2).2)

theorem neighborShape (hm : 3 ≤ m) (hp : pathOn G (allV n) P) (hl : P.length = 2*m-1)
    (hq : pathOn G (outside (verts P)) Q) (hx : endpoint Q x) (hr : Q.length ≤ m-1)
    (hd : m-1 ≤ minDeg G) (hno : ¬ hasPath G (allV n) (2*m))
    (hs : ∀ y, y ∉ P → adj G x y → y ∈ Q) :
    deg G x = m-1 ∧ neighbors G x = unionV (without (verts Q) x) (alternate P Q.length) := by
  have hxm : x ∈ Q := hx.elim List.mem_of_head? List.mem_of_getLast?
  have hxp : x ∉ P := hq.2.2.1 _ hxm
  have hsp := noInsertion hp hxp (by rw [show P.length+1=2*m by omega];exact hno)
  let M := middleList P Q.length
  let A := neighbors G x
  let W := Q.erase x ++ M.filter (fun y => decide (A y))
  have hM : M.length = P.length-2*Q.length := by
    unfold M middleList
    rw [List.length_take,List.length_drop];omega
  have hw : W.length = Q.length-1 + hits A M := by
    unfold W hits
    simp only [List.length_append,List.length_erase,hxm,↓reduceIte]
  have hu : 2*hits A M ≤ M.length+1 ∧ (2*hits A M = M.length+1 →
      ∀ i v, M[i]? = some v → (A v ↔ i%2 = 0)) :=
    spacedSentinel (middleSpaced hsp) (x := x) (fun h => adjNe h rfl)
  have hsub (v : Fin n) (hv : A v) : v ∈ W := by
    apply List.mem_append.mpr
    by_cases h : v ∈ P
    · obtain ⟨i,hi⟩ := List.getElem?_of_mem h
      obtain ⟨h1,h2⟩ := positionBounds hm hp hl hq hx hi hv hno
      exact Or.inr (List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr
        ⟨i-Q.length,inMiddle.mpr ⟨by omega,by rw [Nat.add_sub_of_le h1,hi]⟩⟩,decide_eq_true hv⟩)
    exact Or.inl ((List.mem_erase_of_ne (adjNe hv).symm).mpr (hs _ h hv))
  have hle : card A ≤ W.length :=
    lenSubset (distinctVertices A) fun v h => hsub _ (vertexMem.mp h)
  have hge : m-1 ≤ card A := Nat.le_trans hd (minAt G x)
  have hlen := List.length_pos_of_mem hxm
  have hq' := hu.2 (by omega)
  have heq : card A = m-1 := by omega
  have hw' (v : Fin n) (hv : v ∈ W) : A v := by
    apply Classical.byContradiction
    intro h
    have ht : card A < W.length := lenSubset
      (List.nodup_cons.mpr ⟨fun hi => h (vertexMem.mp hi),distinctVertices A⟩)
      (r := W) fun y hy => by
        rcases List.mem_cons.mp hy with rfl|hi
        · exact hv
        exact hsub _ (vertexMem.mp hi)
    omega
  refine ⟨heq,?_⟩
  apply funext
  intro v
  apply propext
  constructor
  · intro hv
    rcases List.mem_append.mp (hsub v hv) with h|h
    · exact Or.inl ⟨List.mem_of_mem_erase h,(adjNe hv).symm⟩
    obtain ⟨i,hi⟩ := List.getElem?_of_mem (List.mem_filter.mp h).1
    have := (hq' i v hi).mp hv
    obtain ⟨hu,hi'⟩ := inMiddle.mp hi
    exact Or.inr ⟨Q.length+i+1,⟨by omega,hi'⟩,by omega,by omega,by omega⟩
  rintro (⟨hv,hn⟩|⟨i,⟨_,hi⟩,h1,h2,h3⟩)
  · exact hw' v (List.mem_append.mpr (Or.inl ((List.mem_erase_of_ne hn).mpr hv)))
  have hv : M[i-1-Q.length]? = some v := inMiddle.mpr ⟨by omega,by
    rw [show Q.length+(i-1-Q.length) = i-1 by omega,hi]⟩
  exact (hq' _ v hv).mpr (by omega)

theorem insertAcross {j k : Nat} {a b : Fin n}
    (hp : pathOn G (allV n) P) (hq : pathOn G (outside (verts P)) Q)
    (hi : P[i]? = some a) (hj : P[j]? = some b) (hlt : i < j)
    (hx : Q.head? = some x) (hy : Q.getLast? = some y) (ha : adj G x a) (hb : adj G y b)
    (hk : 0 < k) (hlen : k + j ≤ P.length + i + 1 + Q.length) :
    hasPath G (allV n) k := by
  let U := P.take (i+1)
  let V := P.drop j
  have hi' := (List.getElem?_eq_some_iff.mp hi).choose
  have hj' := (List.getElem?_eq_some_iff.mp hj).choose
  have hu : U.getLast? = some a := by
    unfold U
    rw [List.getLast?_eq_getElem?,List.length_take,Nat.min_eq_left (by omega),
      Nat.add_sub_cancel,List.getElem?_take_of_lt (by omega),hi]
  have hv : V.head? = some b := by unfold V;rw [List.head?_drop,hj]
  have hU : linked G U := (linkSplit (P := U) (Q := P.drop (i+1))
    (by unfold U;rw [List.take_append_drop];exact hp.2.2.2)).1
  have hV : linked G V := (linkSplit (P := P.take j) (Q := V)
    (by unfold V;rw [List.take_append_drop];exact hp.2.2.2)).2
  have hq' := linkJoin hU hq.2.2.2 hu hx (adjSym ha)
  have hall := linkJoin hq' hV (by simp [List.getLast?_append,hy]) hv hb
  have hd : (P.take j ++ V).Nodup := by unfold V;rw [List.take_append_drop];exact hp.2.1
  have hsub : U.Sublist (P.take j) := by
    have := List.take_sublist (i+1) (P.take j)
    rw [List.take_take,Nat.min_eq_left (by omega)] at this
    exact this
  have hdu := hp.2.1.sublist (List.take_sublist (i+1) _)
  have ht : (U ++ Q).Nodup := by
    refine List.nodup_append.mpr ⟨hdu,hq.2.1,?_⟩
    rintro u h v h' rfl
    exact hq.2.2.1 _ h' (List.mem_of_mem_take h)
  have hw : (U ++ Q ++ V).Nodup := by
    refine List.nodup_append.mpr ⟨ht,(List.nodup_append.mp hd).2.1,?_⟩
    rintro u h v h' rfl
    rcases List.mem_append.mp h with h|h
    · exact (List.nodup_append.mp hd).2.2 _ (hsub.subset h) _ h' rfl
    exact hq.2.2.1 _ h ((List.drop_sublist _ _).subset h')
  have hl : k ≤ (U ++ Q ++ V).length := by
    unfold U V
    rw [List.length_append,List.length_append,List.length_take,List.length_drop];omega
  exact pathLengthDown ⟨by intro h;rw [h] at hl;simp at hl;omega,hw,fun _ _ => trivial,hall⟩ hk hl

theorem divideMiddle (hl : P.length = 2*m-1) (hm : 3 ≤ m) :
    ∃ U V z, P = U ++ z::V ∧ U.length = m-1 ∧ V.length = m-1 := by
  have h := List.take_append_drop (m-1) P
  have h1 : (P.take (m-1)).length = m-1 := by rw [List.length_take];omega
  have h2 : (P.drop (m-1)).length = m := by rw [List.length_drop];omega
  obtain ⟨z,V,he⟩ := List.exists_cons_of_ne_nil (l := P.drop (m-1))
    (by intro h;rw [h] at h2;simp at h2;omega)
  rw [he] at h h2
  rw [List.length_cons] at h2
  exact ⟨_,V,z,h.symm,h1,by omega⟩


end
end Papers.arxiv_2612_35802
