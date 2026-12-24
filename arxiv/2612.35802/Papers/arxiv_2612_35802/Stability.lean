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

public import Papers.arxiv_2612_35802.DiracEquality
public import Papers.arxiv_2612_35802.StabilityTools

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n k t : Nat} {G : Graph n} {S : VSet n}

-- Compare the two inner endpoints of Kopylov's convex bound.
theorem stableConvex {N k z : Nat} (hn : k ≤ N)
    (hl : 3 ≤ z) (hu : z ≤ (k-1)/2-1) : h N k z ≤ stability N k := by
  have h1 := kopylovExpand hn (by omega : z ≤ k)
  have h2 := kopylovExpand hn (by omega : 3 ≤ k)
  have h3 := kopylovExpand hn (by omega : (k-1)/2-1 ≤ k)
  unfold stability
  by_cases hb : 3*(z+3)+2*N+1 ≤ 4*k
  · apply Nat.le_trans _ (Nat.le_max_left _ _)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hl
    have := Nat.mul_le_mul_right s hb
    grind
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  have hb' : 4*k ≤ 3*(z+((k-1)/2-1))+2*N+1 := by omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hu
  rw [hd] at h3 hb' ⊢
  have := Nat.mul_le_mul_right d hb'
  grind

-- The dense subset rules out deletion of the whole graph at threshold t.
-- With a nonempty core, the inner endpoint bound forces a (2t-1)-clique.
theorem stableCore (ht : 4 ≤ t) (hc : twoConnected G S) (hn : 2*t+1 ≤ card S)
    (hf : circBelow G S (2*t+1)) (he : stability (card S) (2*t+1) < countIn G S)
    (hd : ∃ U, inside U S ∧ card U = 2*t-1 ∧ h (card U) (2*t+1) t < countIn G U) :
    inH G S (2*t+1) 2 := by
  obtain ⟨H,hsub,hc',hf',hs⟩ := saturate hc hf
  have hle (U : VSet n) : countIn G U ≤ countIn H U := by
    apply lenSubset (edgeListNodup (induced G U)) (r := edges (induced H U))
    intro e hm
    obtain ⟨hg,hu⟩ := (memEdges e).mp hm
    exact (memEdges _).mpr ⟨hsub _ hg,hu⟩
  have hk : 5 ≤ 2*t+1 := by omega
  rcases kopylovCore hk hc' hf' hs with hlow|⟨B,hb,hcl,hl,hm⟩
  · obtain ⟨U,hi,hu,hden⟩ := hd
    apply False.elim
    apply Nat.not_lt_of_ge _ (Nat.lt_of_lt_of_le hden (hle U))
    refine deleteToCoreBound (fun V => inside V S) hi (by omega) ?_
    intro V hv hcard
    obtain ⟨v,hv',hdeg⟩ := hlow V hv (by omega)
    exact ⟨v,hv',by omega,fun _ h => hv _ h.1⟩
  have hcap := saturatedCliqueBound hk hn hc' hf' hb hcl
  have hsize : card B = 2*t+1-2 := by
    apply Classical.byContradiction
    intro hne
    have hup := stableConvex (z := 2*t+1-card B) hn (by omega) (by omega)
    have hbnd : countIn H S ≤ h (card S) (2*t+1) (2*t+1-card B) :=
      coreEdgeBound hb (by omega) (fun _ => kopylovPeel hk hc' hf' hs hb hcl hm)
    exact Nat.not_lt_of_ge (Nat.le_trans (hle S) (Nat.le_trans hbnd hup)) he
  obtain ⟨A,C,hai,hci,ha,hd',hg⟩ := stableLargeClique hc' hn (by omega) hf' hb hcl hsize
  exact ⟨A,C,hai,hci,ha,hd',fun e h => hg _ ⟨hsub _ h.1,h.2⟩⟩

/- Odd FKLV stability. We track the edges outside a set of order 2t−1
   during contraction. In the second alternative, the excess over the
   (t−1)-bound is preserved inside that set relative to the t-bound.
   This lets us apply disintegration only once, in the original graph. -/
/-- A set of order 2t − 1 meeting the comparison bound on the number of edges lost. -/
def stableSeed (G : Graph n) (S : VSet n) (t : Nat) :=
  ∃ U, inside U S ∧ card U = 2*t-1 ∧
    countIn G S + h (card U) (2*t+1) t ≤ countIn G U + h (card S) (2*t+1) (t-1)

theorem stableBaseGap (ht : 4 ≤ t) :
    (t+2) + h (2*t-1) (2*t+1) t = h (2*t+1) (2*t+1) (t-1) := by
  unfold h
  rw [show 2*t+1-t=t+1 by omega,show 2*t-1+t-(2*t+1)=t-2 by omega,
    show 2*t+1-(t-1)=t+2 by omega,show 2*t+1+(t-1)-(2*t+1)=t-1 by omega]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
  have := twiceChoose (4+a+1)
  have := twiceChoose (4+a+2)
  rw [show 4+a-2=2+a by omega,show 4+a-1=3+a by omega]
  grind

theorem stableBase (ht : 4 ≤ t) (hc : twoConnected G S) (hs : card S = 2*t+1)
    (hf : circBelow G S (2*t+1)) (he : h (card S) (2*t+1) (t-1) < countIn G S) :
    nearBipartite G S t (t+1) (t-3) ∨ stableSeed G S t := by
  rcases stableDegree ht hs hc hf he with hh|⟨r,hr,hb,X,hi,hX,hd⟩
  · exact Or.inl (fklvDense ht (by omega) hh he)
  obtain ⟨x,hx⟩ := cardPos (S := X) (by omega)
  have := removeOneCard hx
  obtain ⟨y,hy,hne⟩ := cardPos (S := without X x) (by omega)
  have hx' := hi x hx
  have hy' : without S x y := ⟨hi _ hy,hne⟩
  have := removeOneCard hx'
  have := removeOneCard hy'
  have hm : degreeIn G (without S x) y ≤ degreeIn G S y := by
    apply cardMono
    rintro z ⟨e,h1,h2,h3,h4⟩
    exact ⟨e,h1,h2,h3.1,h4.1⟩
  have := hd _ hx
  have := hd _ hy
  have := egVertexDelete G S x
  have := egVertexDelete G (without S x) y
  have hu : card (without (without S x) y) = 2*t-1 := by omega
  right
  refine ⟨_,fun _ h => h.1.1,hu,?_⟩
  rw [hs,hu,←stableBaseGap ht]
  omega

theorem stableStep {x : Fin n} (ht : 4 ≤ t) (hn : 2*t+1 < card S) (hx : S x) :
    h (card S) (2*t+1) (t-1) = h (card (without S x)) (2*t+1) (t-1) + (t-1) := by
  have := removeOneCard hx
  unfold h
  rw [show card S+(t-1)-(2*t+1) = card (without S x)+(t-1)-(2*t+1)+1 by omega,Nat.mul_succ]
  omega

theorem stableDescent (ht : 4 ≤ t)
    (hhigh : ∀ {R : Graph n} {U : VSet n}, twoConnected R U → 2*t+1 < card U →
      circBelow R U (2*t+1) → h (card U) (2*t+1) (t-1) < countIn R U →
      (∀ v, U v → t ≤ degreeIn R U v) → nearBipartite R U t (t+1) (t-3))
    (hc : twoConnected G S) (hn : 2*t+1 ≤ card S)
    (hf : circBelow G S (2*t+1)) (he : h (card S) (2*t+1) (t-1) < countIn G S) :
    nearBipartite G S t (t+1) (t-3) ∨ stableSeed G S t := by
  generalize hv : card S = m
  induction m using Nat.strongRecOn generalizing G S with
  | ind m ih =>
    by_cases hs : card S = 2*t+1
    · exact stableBase ht hc hs hf he
    have hn' : 2*t+1 < card S := by omega
    by_cases hd : ∀ v, S v → t ≤ degreeIn G S v
    · exact Or.inl (hhigh hc hn' hf he hd)
    obtain ⟨x,hx⟩ := Classical.not_forall.mp hd
    have hxs : S x := Classical.byContradiction (fun h => hx (fun i => (h i).elim))
    have hx' : degreeIn G S x ≤ t-1 := by
      have := Nat.lt_of_not_ge (fun h => hx (fun _ => h))
      omega
    obtain ⟨y,hy,ha,hc'⟩ := contractChoice hc (by omega) hxs
    have hf' := contractCirc hxs hy ha hf
    have := removeOneCard hxs
    have hl := contractDelete hxs hy (adjSym ha)
    have hm := stableStep ht hn' hxs
    rcases ih (card (without S x)) (by omega) hc' (by omega) hf' (by omega) rfl with
      h|⟨U,hi,hu,hd⟩
    · exact Or.inl (fklvLift ht hy hxs (adjSym ha) hc hc' hf h)
    have := contractLoss hxs hy (adjSym ha) hi
    exact Or.inr ⟨U,fun _ h => (hi _ h).1,hu,by omega⟩

-- §3.1, (3.3), (3.4), and Appendix A, FKLV Theorem 2.3 for odd k.
theorem fklvStability (hc : twoConnected G S) (hn : k ≤ card S)
    (hk : 9 ≤ k) (ho : k%2 = 1) (hcirc : circBelow G S k)
    (he : stability (card S) k < countIn G S) :
    inH G S k 2 ∨ inH G S k ((k-1)/2) := by
  let t := (k-1)/2
  have ht : 4 ≤ t := by unfold t; omega
  have hk' : k = 2*t+1 := by unfold t; omega
  change inH G S k 2 ∨ inH G S k t
  have he' : h (card S) k (t-1) < countIn G S :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) he
  rw [hk'] at hcirc hn he he' ⊢
  rcases stableDescent ht (fun hc hn hf he hd =>
    diracDense hc ht (Nat.le_of_lt hn) hd hf he) hc hn hcirc he' with hd|⟨U,hi,hl,hm⟩
  · exact Or.inr (stableDense ht hc hn hcirc he' hd)
  exact Or.inl (stableCore ht hc hn hcirc he ⟨U,hi,hl,by omega⟩)

end
end Papers.arxiv_2612_35802
