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

public import Papers.arxiv_2612_35802.Stability

@[expose] public section

/-! The grouped coloring for the cycle anti-Ramsey number.
Each new group supplies distinct internal colors and one color to all later groups. -/
namespace Papers.arxiv_2612_35802.CycleBound
open Classical
noncomputable section
variable {n k q r : Nat} {S A : VSet n} {c : Coloring n} {P : WalkList n}

/-- The complete host restricted to S has no rainbow cycle on k vertices. -/
def safe (c : Coloring n) (S : VSet n) (k : Nat) :=
  ∀ P, cycleOn (complete n) S P → P.length = k → ¬ rainbow c (cycleGraph P)

/-- Number of different colors on the complete host restricted to S. -/
def palette (c : Coloring n) (S : VSet n) := (colors c (endsIn S)).length

theorem safeAll : safe c (allV n) k ↔ ¬ rainbowCycle c k := by
  unfold safe rainbowCycle
  grind

theorem paletteAll : palette c (allV n) = UsesColors c := by
  have he : endsIn (allV n) = complete n := by funext e; simp [endsIn,allV,complete]
  rw [palette,he,paletteSize]

theorem cycleBound {v : Nat} :
    cycleAR n k ≤ v ↔ ∀ c : Coloring n, safe c (allV n) k → UsesColors c ≤ v := by
  unfold cycleAR maxUpTo
  rw [scanBound]
  constructor
  · intro h d hd
    exact h.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le (colorCap d))) ⟨d,rfl,safeAll.mp hd⟩
  · intro h
    exact ⟨Nat.zero_le _,fun _ _ ⟨d,he,hf⟩ => he ▸ h d (safeAll.mpr hf)⟩

theorem endsCycle {e : Edge n} (he : cycleGraph P e) : endsIn (verts P) e := by
  have he' : ∀ z, incident e z → z ∈ P := by
    intro z hz
    exact (List.mem_append.mp (pathEnds he z hz)).elim id List.mem_of_mem_take
  exact ⟨he' _ (.inl rfl),he' _ (.inr rfl)⟩

-- Remove one crossing edge of the cycle. A spanning path survives and avoids
-- the crossing color, so its vertices are all on the same side of the cut.
theorem oneSide (hp : cycleOn (complete n) S P) (hr : rainbow c (cycleGraph P))
    (hcut : ∀ e, cycleGraph P e → ¬ (A e.val.1 ↔ A e.val.2) → c e = 0) :
    inside (verts P) A ∨ apart (verts P) A := by
  have hcy : cycleOn (cycleGraph P) (allV n) P :=
    ⟨hp.1,hp.2.1,fun _ _ => trivial,fun _ h => h⟩
  obtain ⟨Q,hq,hperm,hav⟩ : ∃ Q, pathOn (cycleGraph P) (allV n) Q ∧ P.Perm Q ∧
      ∀ e, pathGraph Q e → c e ≠ 0 := by
    by_cases h : ∃ e, cycleGraph P e ∧ c e = 0
    · obtain ⟨e,he,hz⟩ := h
      obtain ⟨Q,hq,hperm,hn⟩ := breakCycle hcy e
      refine ⟨Q,hq,hperm,?_⟩
      intro f hf hf'
      exact hn (repInject hr (hq.2.2.2 f hf) he (hf'.trans hz.symm) ▸ hf)
    exact ⟨P,(openCycle hcy).1,List.Perm.refl _,
      fun e he hz => h ⟨e,(openCycle hcy).1.2.2.2 e he,hz⟩⟩
  by_cases h : ∃ x, x ∈ P ∧ A x
  · obtain ⟨x,hx,ha⟩ := h
    have hc := pathVertexConnected (G := pathGraph Q)
      ⟨hq.1,hq.2.1,hq.2.2.1,fun _ h => h⟩
    have hi : inside (verts Q) A := by
      apply propagate hc (hperm.mem_iff.mp hx) ha
      rintro u v hu _ _ ⟨e,he,hg⟩
      have ht := pairVertices he
      have hh : A e.val.1 ↔ A e.val.2 :=
        Classical.byContradiction (fun hn => hav e hg (hcut e (hq.2.2.2 e hg) hn))
      grind
    exact .inl (fun i h => hi i (hperm.mem_iff.mp h))
  exact .inr (fun x hx ha => h ⟨x,hx,ha⟩)

/-- Add a rainbow clique on A, one color across its cut and disjoint labels on the remaining
vertices. -/
def addGroup (A : VSet n) (c : Coloring n) : Coloring n := fun e =>
  if endsIn A e then 2*edgeCode e+1 else if meets A e then 0 else 2*c e+2

theorem groupSafe (ha : card A < k) (hs : safe c (diffV S A) k) :
    safe (addGroup A c) S k := by
  intro P hp hl hr
  have hcut : ∀ e, cycleGraph P e → ¬ (A e.val.1 ↔ A e.val.2) → addGroup A c e = 0 := by
    intro e _ he
    unfold addGroup endsIn meets
    grind
  rcases oneSide hp hr hcut with hi|hi
  · have := cardMono hi
    rw [cardList hp.2.1] at this
    omega
  apply hs P ⟨hp.1,hp.2.1,fun x h => ⟨hp.2.2.1 _ h,hi _ h⟩,hp.2.2.2⟩ hl
  have he (e) (h : cycleGraph P e) : addGroup A c e = 2*c e+2 := by
    have h₁ := hi _ (endsCycle h).1
    have h₂ := hi _ (endsCycle h).2
    simp [addGroup,endsIn,meets,h₁,h₂]
  exact rainbowOf (fun e f h g h' => repInject hr h g (by rw [he _ h,he _ g,h']))

theorem groupCount (hi : inside A S) (ha : 0 < card A) (ht : 0 < card (diffV S A))
    (c : Coloring n) :
    chooseTwo (card A) + 1 + palette c (diffV S A) ≤ palette (addGroup A c) S := by
  let B := diffV S A
  let E := (edges (endsIn A)).map fun e => 2*edgeCode e+1
  let L := (colors c (endsIn B)).map fun i => 2*i+2
  have hd : (0 :: E ++ L).Nodup := by
    change (0 :: (E ++ L)).Nodup
    apply List.nodup_cons.mpr
    refine ⟨by simp [E,L], List.nodup_append.mpr ⟨?_,?_,?_⟩⟩
    · exact mappedDistinct (edgeListNodup _) (fun x _ y _ h => edgeCodeInj (by omega))
    · exact mappedDistinct (distinctErase _) (fun _ _ _ _ h => by omega)
    · intro i hi j hj
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hj
      omega
  have hl := lenSubset hd (r := colors (addGroup A c) (endsIn S)) (by
    intro i h
    apply (memColors i).mpr
    rcases List.mem_cons.mp h with rfl|h
    · obtain ⟨x,hx⟩ := cardPos ha
      obtain ⟨y,hy,hy'⟩ := cardPos ht
      obtain ⟨e,he⟩ := pairExists (show x ≠ y from fun h => hy' (h ▸ hx))
      have hv := pairVertices (show e ∈ edgeBetween x y by simp [he])
      have := hi x hx
      refine ⟨e,by unfold endsIn;grind,?_⟩
      unfold addGroup endsIn meets
      grind
    rcases List.mem_append.mp h with h|h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      have hA := (memEdges _).mp he
      exact ⟨e,⟨hi _ hA.1,hi _ hA.2⟩,by simp [addGroup,hA]⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,he,rfl⟩ := (memColors _).mp hj
    exact ⟨e,⟨he.1.1,he.2.1⟩,by simp [addGroup,endsIn,meets,he.1.2,he.2.2]⟩)
  unfold E L at hl
  rw [List.length_append,List.length_cons,List.length_map,List.length_map] at hl
  rw [← cliqueCount]
  unfold palette size
  unfold B at hl
  omega

theorem takeGroup (d : Nat) (hd : d ≤ card S) : ∃ A, inside A S ∧ card A = d := by
  refine ⟨verts ((vertices S).take d),fun _ h => vertexMem.mp (List.mem_of_mem_take h),?_⟩
  rw [cardList (List.Nodup.sublist (List.take_sublist _ _) (distinctVertices S)),
    List.length_take,Nat.min_eq_left (show d ≤ (vertices S).length from hd)]

-- Use the positive remainder convention N = q*d + r with 1 ≤ r ≤ d.
-- This makes every removed block contribute exactly chooseTwo d + 1 colors.
/-- Cycle bound from complete groups of size d and a final remainder. -/
def val (N d : Nat) := (N-1)/d * (chooseTwo d + 1) + chooseTwo ((N-1)%d + 1)

theorem valEq {N d : Nat} (hd : N = q*d+r) (hr : 0 < r) (hu : r ≤ d) :
    val N d = q*(chooseTwo d + 1) + chooseTwo r := by
  have h : N-1 = r-1 + d*q := by rw [Nat.mul_comm d];omega
  rw [val,h,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),Nat.zero_add,Nat.sub_add_cancel hr]

theorem valSmall {N d : Nat} (hd : N ≤ d) : val N d = chooseTwo N := by
  by_cases h : N = 0
  · subst N; simp [val,chooseTwo]
  simpa using valEq (N := N) (d := d) (q := 0) (r := N) (by simp) (by omega) hd

theorem valStep {N d : Nat} (hn : d < N) (hd : 0 < d) :
    val N d = chooseTwo d + 1 + val (N-d) d := by
  have h : N-1 = (N-d-1)+d*1 := by omega
  unfold val
  rw [h,Nat.add_mul_div_left _ _ hd,Nat.add_mul_mod_self_left,Nat.succ_mul]
  omega

theorem buildGroups (S : VSet n) (hk : 3 ≤ k) :
    ∃ c : Coloring n, safe c S k ∧ val (card S) (k-1) ≤ palette c S := by
  by_cases hs : card S ≤ k-1
  · refine ⟨edgeCode,?_,?_⟩
    · intro P hp hl
      have := cardMono hp.2.2.1
      rw [cardList hp.2.1] at this
      omega
    rw [valSmall hs,← cliqueCount]
    exact imageLower (edgeListNodup (endsIn S)) (fun _ _ _ _ h => edgeCodeInj h)
      (fun e he => (memColors _).mpr ⟨e,(memEdges _).mp he,rfl⟩)
  obtain ⟨A,hi,ha⟩ := takeGroup (S := S) (k-1) (by omega)
  have ht : card A + card (diffV S A) = card S := stableSplit hi
  obtain ⟨c,hc,hl⟩ := buildGroups (diffV S A) hk
  refine ⟨addGroup A c,groupSafe (by omega) hc,?_⟩
  rw [valStep (by omega) (by omega),← ha,show card S - card A = card (diffV S A) by omega]
  rw [← ha] at hl
  exact Nat.le_trans (Nat.add_le_add_left hl _) (groupCount hi (by omega) (by omega) c)
termination_by card S
decreasing_by omega

theorem lower (n : Nat) (hk : 3 ≤ k) : val n (k-1) ≤ cycleAR n k := by
  obtain ⟨c,hc,hl⟩ := buildGroups (allV n) hk
  rw [cardAll,paletteAll] at hl
  exact Nat.le_trans hl (cycleBound.mp (Nat.le_refl _) c hc)

theorem valFormula (hk : 3 ≤ k) (hn : k ≤ n) (hd : n = q*(k-1)+r) (hr : r < k-1) :
    val n (k-1) = q*chooseTwo (k-1)+chooseTwo r + (n+k-2)/(k-1) - 1 := by
  have hceil : (n+k-2)/(k-1) = q+(r+k-2)/(k-1) := by
    rw [show n+k-2 = r+k-2+(k-1)*q by rw [Nat.mul_comm (k-1)];omega,
      Nat.add_mul_div_left _ _ (by omega),Nat.add_comm]
  rw [hceil]
  by_cases h : r = 0
  · subst r
    cases q with
    | zero => simp at hd;omega
    | succ q =>
      rw [Nat.succ_mul] at hd
      rw [valEq (q := q) (r := k-1) (by omega) (by omega) (by omega),
        Nat.div_eq_of_lt (by omega : 0+k-2 < k-1),Nat.succ_mul,Nat.mul_add,Nat.mul_one]
      have : chooseTwo 0 = 0 := rfl
      omega
  have he : (r+k-2)/(k-1) = 1 := by
    rw [show r+k-2 = r-1+(k-1)*1 by omega,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega)]
  rw [valEq hd (by omega) (by omega),Nat.mul_add,Nat.mul_one,he]
  omega

end
end Papers.arxiv_2612_35802.CycleBound
