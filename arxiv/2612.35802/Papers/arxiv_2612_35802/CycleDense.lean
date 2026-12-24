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

public import Papers.arxiv_2612_35802.CycleChords

@[expose] public section

/-! Local representatives and the dense case in the cycle formula. -/
namespace Papers.arxiv_2612_35802.CycleBound
open Classical
noncomputable section
variable {n k t q r : Nat} {G H : Graph n} {S A B : VSet n} {c : Coloring n}
    {e f : Edge n} {x y : Fin n}

theorem monoSize (hs : subgraph G H) : size G ≤ size H :=
  lenSubset (edgeListNodup G) (r := edges H) (fun e he => (memEdges e).mpr (hs _ ((memEdges e).mp he)))

theorem palMax (c : Coloring n) (S : VSet n) : palette c S ≤ chooseTwo (card S) := by
  have h := lenSubset (distinctErase ((edges (endsIn S)).map c))
    (r := (edges (endsIn S)).map c) (fun _ => List.mem_eraseDups.mp)
  rw [List.length_map] at h
  rw [← cliqueCount];exact h

theorem safeMono (hs : safe c S k) (hi : inside A S) : safe c A k :=
  fun P hp => hs P ⟨hp.1,hp.2.1,fun _ h => hi _ (hp.2.2.1 _ h),hp.2.2.2⟩

theorem avoidRep (hs : safe c S k) (hr : rainbow c G) : ¬ hasCycle G S k := by
  rintro ⟨P,hp,hl⟩
  apply hs P ⟨hp.1,hp.2.1,hp.2.2.1,fun _ _ => trivial⟩ hl
  exact rainbowOf (fun _ _ h g => repInject hr (hp.2.2.2 _ h) (hp.2.2.2 _ g))

theorem rainbowSub (hr : rainbow c G) (hs : subgraph H G) : rainbow c H :=
  rainbowOf (fun _ _ h g => repInject hr (hs _ h) (hs _ g))

theorem rainbowSwap (hr : rainbow c G) (e : Edge n) : rainbow c (swapIn c G e) := by
  obtain ⟨R,hR,hi⟩ := extendRainbow hr
  exact rainbowSub (exchange hR e).1 (fun _ h => h.imp_right (fun g => ⟨hi _ g.1,g.2⟩))

theorem swapSize (hr : rainbow c G) (H : Graph n) (e : Edge n) :
    size (fun f => G f ∧ H f) ≤ size (fun f => swapIn c G e f ∧ H f) + 1 := by
  obtain ⟨R,hR,hi⟩ := extendRainbow hr
  obtain ⟨f,hf,he⟩ := hR.2 e
  apply lenSubset (edgeListNodup _) (r := f::edges (fun f => swapIn c G e f ∧ H f))
  intro g hg
  obtain ⟨hg,hh⟩ := (memEdges _).mp hg
  by_cases h : c g = c e
  · exact List.mem_cons.mpr (.inl (repInject hR.1 (hi _ hg) hf (h.trans he.symm)))
  exact List.mem_cons_of_mem _ ((memEdges _).mpr ⟨.inr ⟨hg,h⟩,hh⟩)

/-- One representative for every color inside S, using only edges internal to S. -/
def sample (c : Coloring n) (S : VSet n) (G : Graph n) :=
  rainbow c G ∧ subgraph G (endsIn S) ∧ ∀ e, endsIn S e → ∃ f, G f ∧ c f = c e

theorem extendSample (hr : rainbow c G) (hi : subgraph G (endsIn S)) :
    ∃ H, sample c S H ∧ subgraph G H := by
  let p := fun m => ∃ H, rainbow c H ∧ subgraph H (endsIn S) ∧ subgraph G H ∧ size H = m
  obtain ⟨_,⟨H,hH,hs,hg,rfl⟩,hm⟩ := attain p (size (endsIn S))
    ⟨_,G,hr,hi,fun _ h => h,rfl⟩ (by rintro _ ⟨J,_,h,_,rfl⟩;exact monoSize h)
  refine ⟨H,⟨hH,hs,?_⟩,hg⟩
  intro e he
  apply Classical.byContradiction
  intro hn
  have ht : subgraph H (swapIn c H e) := fun f hf => .inr ⟨hf,fun h => hn ⟨f,hf,h⟩⟩
  have hlt : size H < size (swapIn c H e) := by
    apply lenSubset (l := e::edges H) (r := edges (swapIn c H e)) (List.nodup_cons.mpr
      ⟨fun h => hn ⟨_,(memEdges e).mp h,rfl⟩,edgeListNodup _⟩)
    intro f hf
    apply (memEdges f).mpr
    exact (List.mem_cons.mp hf).elim Or.inl (fun h => ht _ ((memEdges _).mp h))
  exact Nat.not_le_of_gt hlt (hm _ ⟨_,rainbowSwap hH e,fun f h =>
    h.elim (fun h => h.symm ▸ he) (fun h => hs _ h.1),fun f h => ht _ (hg _ h),rfl⟩)

theorem getSample (c : Coloring n) (S : VSet n) : ∃ G, sample c S G := by
  obtain ⟨G,h,_⟩ := extendSample (S := S) (G := fun _ => False) (c := c)
    (rainbowOf (by simp)) (fun _ h => h.elim)
  exact ⟨G,h⟩

theorem sampleSize (hs : sample c S G) : size G = palette c S := by
  unfold size palette
  rw [←List.length_map (f := c)]
  refine lenAgree hs.1 (distinctErase _) ?_
  intro i
  rw [List.mem_map,memColors]
  exact ⟨fun ⟨e,h,he⟩ => ⟨e,hs.2.1 _ ((memEdges _).mp h),he⟩,by
    rintro ⟨e,h,rfl⟩
    obtain ⟨f,hf,he⟩ := hs.2.2 e h
    exact ⟨f,(memEdges _).mpr hf,he⟩⟩

theorem sampleCount (hs : sample c S G) : countIn G S = palette c S := by
  have he : induced G S = G := by
    funext e; exact propext ⟨And.left,fun h => ⟨h,hs.2.1 _ h⟩⟩
  rw [countIn,he,sampleSize hs]

theorem rainbowBound (hr : rainbow c G) (S : VSet n) : countIn G S ≤ palette c S := by
  obtain ⟨R,hR,hi⟩ := extendSample (S := S) (G := induced G S)
    (rainbowSub hr (fun _ h => h.1)) (fun _ h => h.2)
  rw [←sampleSize hR]
  exact monoSize hi

theorem lowCost (hs : sample c S G) (v : Fin n) :
    palette c S ≤ palette c (without S v) + degreeIn G S v := by
  rw [←sampleCount hs]
  exact Nat.le_trans (egVertexDelete _ _ _) (Nat.add_le_add_right (rainbowBound hs.1 _) _)

theorem strongBipart (ht : 4 ≤ t) (hs : safe c S (2*t+1)) (hr : rainbow c G)
    (hd : nearBipartite G S t (t+1) (t-3)) : False := by
  obtain ⟨Y,X,hy,hx,ha,hY,hX,hh⟩ := hd
  have ha' : apart X Y := fun _ h h' => ha _ h' h
  obtain ⟨x,hx'⟩ := cardPos (S := X) (by omega)
  obtain ⟨y,hy',hne⟩ := vineOther (L := X) (by omega) x
  obtain ⟨e,he⟩ := pairExists hne
  have hem : e ∈ edgeBetween y x := by simp [he]
  have hle : size (bipart G Y X) ≤ size (bipart (swapIn c G e) Y X) + 1 :=
    swapSize hr (fun f => (Y f.val.1 ∧ X f.val.2) ∨ (X f.val.1 ∧ Y f.val.2)) e
  rw [bipartFlip] at hle
  rw [bipartFlip] at hh
  rw [bipartFlip (swapIn c G e)] at hle
  obtain ⟨P,hp,hu,hv,hl⟩ := fklvPath (G := swapIn c G e) ha' hx' hy' hne.symm hX hY
    (by rw [hX,hY,Nat.mul_comm];omega)
  have hps := pathWiden hp (T := S) (fun z h => h.elim (hx z) (hy z))
  exact avoidRep hs (rainbowSwap hr e) ⟨P,kpClose hps hu hv ⟨e,hem,.inl rfl⟩ (by omega),hl⟩

theorem hCap {z : Nat} (hz : z ≤ k) (hs : inH G S k z) :
    countIn G S ≤ h (card S) k z := by
  obtain ⟨X,Y,hx,hy,hX,hY,hg⟩ := hs
  have ha : inside X S := fun _ h => hy _ (hx _ h)
  let Z := diffV S Y
  have hz' : card Y + card Z = card S := stableSplit hy
  have hle : countIn G S ≤ size (endsIn Y) + size (bipart G X Z) := by
    have h := lenSubset (edgeListNodup (induced G S)) (r := edges (endsIn Y) ++ edges (bipart G X Z))
      (by
        intro e he
        have h := (memEdges _).mp he
        have ht := hg _ h
        simp only [List.mem_append,memEdges]
        unfold kopylovGraph endsIn meets at ht
        unfold induced endsIn at h
        unfold inside at hx
        unfold bipart Z diffV endsIn
        grind)
    rw [List.length_append] at h
    exact h
  have hmax := bipartMax G (X := X) (Y := Z) (fun _ h h' => h'.2 (hx _ h))
  rw [cliqueCount,hY] at hle
  rw [hX,show card Z = card S+z-k by omega] at hmax
  exact Nat.le_trans hle (Nat.add_le_add_left hmax _)

/-- The numerical density condition in the rainbow cycle argument. -/
def dense (m k q : Nat) := chooseTwo (k-1) + chooseTwo (q+1) + 3 ≤ m + k/2

theorem denseMissing {m : Nat} (hk : 6 ≤ k) (hd : dense m k q) :
    chooseTwo (k-1+q) < m + (q+1)*(k-3) ∨ k/2 ≤ q := by
  have h := twiceChoose (k-1+q)
  have := twiceChoose (k-1)
  have := twiceChoose (q+1)
  have := congrArg (q*·) (show k-1 = k-3+2 by omega)
  unfold dense at hd
  grind

theorem denseLong {m : Nat} (hk : 6 ≤ k) (hq : 2 ≤ q) (hu : q < k/2)
    (hd : dense m k q) :
    (k-1+q)*(k-1+q) + (q-2)*(q-2) < 4*m := by
  have hn : 2*q+1 ≤ k-1 := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hn
  have hm := twiceChoose (k-1)
  have := twiceChoose (q+1)
  have ht : 2*(k/2) ≤ k-1+1 := by omega
  unfold dense at hd
  have hs := congrArg (fun z => z*z) (show q-2+2=q by omega)
  have hh := Nat.le_mul_self a
  have hp := Nat.mul_le_mul_left a (show 2 ≤ q by omega)
  rw [ha] at hm ht ⊢
  grind

theorem denseEndpoints {m : Nat} (hk : 6 ≤ k) (hq : 1 ≤ q) (hu : q < k/2)
    (hd : dense m k q) :
    h (k-1+q) k 2 < m ∧ h (k-1+q) k (k/2-1) < m ∧
    (8 ≤ k → h (k-1+q) k 3 < m) := by
  have hm := twiceChoose (k-1)
  have hq' := twiceChoose (q+1)
  unfold dense at hd
  constructor
  · have := twiceChoose (k-2)
    have he : k-1 = k-2+1 := by omega
    have hqq : 3*q ≤ q*q+2 := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq
      have := Nat.le_mul_self u
      grind
    have ht : k/2+1 ≤ k-2 := by omega
    unfold h
    rw [show k-1+q+2-k=q+1 by omega]
    rw [he] at hm hd
    grind
  constructor
  · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hu
    have hh := Nat.le_mul_self a
    have h1 : k/2-1=q+a := by omega
    have h2 := twiceChoose (k-(k/2-1))
    unfold h
    rw [show k-1+q+(k/2-1)-k = q-1+(k/2-1) by omega,h1]
    have ht : k-1 = q+(q+a+a)+1 ∨ k-1 = q+(q+a+a)+2 := by omega
    obtain ⟨u,he⟩ := Nat.exists_eq_add_of_le hq
    rw [h1] at h2
    have hz : q-1=u := by omega
    rw [hz]
    rcases ht with ht|ht
    · have hp : k-(q+a) = q+a+2 := by omega
      rw [hp] at h2 ⊢
      rw [ht] at hm hd
      rw [he] at hq' h2 hd hm ⊢
      grind
    have hp : k-(q+a) = q+a+3 := by omega
    rw [hp] at h2 ⊢
    rw [ht] at hm hd
    rw [he] at hq' h2 hd hm ⊢
    grind
  intro h8
  have := twiceChoose (k-3)
  have he : k-1=k-3+2 := by omega
  have ht : k/2+1 ≤ k-3 := by omega
  have hh : 5*q ≤ q*q+6 := by
    by_cases h : q ≤ 2
    · have : q = 1 ∨ q = 2 := by omega
      rcases this with h|h <;> rw [h] <;> decide
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ q by omega)
    have := Nat.zero_le (a*a)
    grind
  unfold h
  rw [show k-1+q+3-k=q+2 by omega]
  rw [he] at hm hd
  grind

theorem noGap (hn : card S = k-1+q) (hk : 6 ≤ k) (hq : 1 ≤ q) (hu : q < k/2)
    (hd : dense (countIn G S) k q) (hm : ∀ v, S v → q+1 ≤ degreeIn G S v) :
    twoConnected G S := by
  have hside {z : Fin n} (hz : S z) {U : VSet n} (hi : inside U (without S z))
      (hp : ∃ v, U v)
      (hc : ∀ a b, U a → without S z b → adj G a b → U b) : q+1 ≤ card U := by
    obtain ⟨v,hv⟩ := hp
    let W : VSet n := fun i => U i ∨ i = z
    have hw : card W = card U+1 := by
      have he : without W z = U := by
        funext u;apply propext
        exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,(hi u h).2⟩⟩
      rw [←removeOneCard (Or.inr rfl : W z),he]
    have hle : degreeIn G S v ≤ degreeIn G W v := by
      apply cardMono
      rintro y ⟨e,he,hg,ht⟩
      have h := pairVertices he
      have hy : S y := by unfold endsIn at ht;grind
      have hw' : W y := by
        by_cases h' : y = z
        · exact .inr h'
        exact .inl (hc v y hv ⟨hy,h'⟩ ⟨e,he,hg⟩)
      exact stableNeigh (.inl hv) hw' ⟨e,he,hg⟩
    have := hm _ (hi _ hv).1
    have := dcSmallDegree (G := G) (U := W) (z := v) (Or.inl hv)
    omega
  have hconn (z) (hz : S z) : connected G (without S z) := by
    let T := without S z
    have ht : card T+1 = card S := removeOneCard hz
    obtain ⟨u,hu'⟩ := cardPos (S := T) (by omega)
    obtain ⟨U,hU,hx⟩ := componentAt G hu'
    by_cases he : U = T
    · rw [he] at hU;exact hU.2.1
    let V := diffV T U
    have ha : apart U V := fun _ h h' => h'.2 h
    have hf : ∃ v, V v := by
      apply Classical.byContradiction;intro h;apply he
      funext i;exact propext ⟨hU.1 _,fun hi => Classical.byContradiction (fun hn => h ⟨i,hi,hn⟩)⟩
    have h1 := hside hz hU.1 ⟨u,hx⟩ hU.2.2
    have h2 := hside hz (U := V) (fun _ h => h.1) hf
      (fun _ _ h h' a => ⟨h',fun hb => h.2 (hU.2.2 _ _ hb h.1 (adjSym a))⟩)
    have h3 : card U + card V = card T := stableSplit hU.1
    have h4 : (q+1)*(k-3) ≤ card U * card V := by
      obtain ⟨a,ha'⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨b,hb'⟩ := Nat.exists_eq_add_of_le h2
      have he' : k-3 = q+1+a+b := by omega
      rw [ha',hb',he']
      have := Nat.zero_le (a*b)
      grind
    let F := bipart (complete n) U V
    have hs : size F = card U * card V := by
      apply fklvFull ha
      intro a b ha' hb'
      obtain ⟨e,he'⟩ := pairExists (show a ≠ b from fun h => ha _ ha' (h.symm ▸ hb'))
      exact ⟨e,by simp [he'],trivial⟩
    have hc : countIn G S + size F ≤ chooseTwo (card S) := by
      rw [←cliqueCount]
      let J : Graph n := fun e => induced G S e ∨ F e
      have hj : size J = countIn G S + size F := by
        apply splitSize _ _ _ (fun _ => Iff.rfl)
        rintro e hg ⟨_,⟨hl,hr⟩|⟨hl,hr⟩⟩
        · exact hr.2 (hU.2.2 _ _ hl hr.1 (edgeAdj hg.1))
        exact hl.2 (hU.2.2 _ _ hr hl.1 (adjSym (edgeAdj hg.1)))
      rw [←hj]
      apply monoSize
      rintro e (h|⟨_,⟨hl,hr⟩|⟨hl,hr⟩⟩)
      · exact h.2
      · exact ⟨(hU.1 _ hl).1,hr.1.1⟩
      exact ⟨hl.1.1,(hU.1 _ hr).1⟩
    rw [hs,hn] at hc
    have := denseMissing hk hd
    omega
  refine ⟨by omega,⟨cardPos (by omega),?_⟩,hconn⟩
  intro u v hu' hv
  have := removeOneCard hu'
  obtain ⟨z,⟨hz,h1⟩,h2⟩ := vineOther (L := without S u) (by omega) v
  obtain ⟨P,hp,ha,hb⟩ := (hconn z hz).2 u v ⟨hu',h1.symm⟩ ⟨hv,h2.symm⟩
  exact ⟨P,pathWiden hp (fun _ h => h.1),ha,hb⟩

theorem denseShort (hn : card S = k-1+q) (hk : 6 ≤ k) (hq : 1 ≤ q) (hu : q < k/2)
    (hd : dense (countIn G S) k q) (hf : ¬ hasCycle G S k) : circBelow G S k := by
  intro P hp
  apply Nat.lt_of_not_ge
  intro hl
  obtain ⟨_,⟨Q,hQ,rfl⟩,hm⟩ := attain
    (fun i => ∃ U, cycleOn G S U ∧ U.length = i) (card S) ⟨_,P,hp,rfl⟩
    (by rintro _ ⟨U,hU,rfl⟩;rw [←cardList hU.2.1]; exact cardMono hU.2.2.1)
  have hlow := Nat.le_trans hl (hm _ ⟨_,hp,rfl⟩)
  have hne : Q.length ≠ k := fun h => hf ⟨_,hQ,h⟩
  have hhigh := cardMono hQ.2.2.1
  rw [cardList hQ.2.1] at hhigh
  have hh := longDensity (by omega) hf ⟨hQ,fun _ h => hm _ ⟨_,h,rfl⟩⟩ hlow
  rw [hn] at hh
  have ha : k-1+q-Q.length ≤ q-2 := by omega
  have := Nat.mul_le_mul ha ha
  have := denseLong hk (by omega) hu hd
  omega

theorem denseLow (hn : card S = k-1+q) (hk : 6 ≤ k) (hq : 1 ≤ q) (hu : q < k/2)
    (hs : safe c S k) (hd : dense (palette c S) k q)
    (h7 : k = 7 → q ≤ 1) :
    ∃ v, S v ∧ palette c S ≤ palette c (without S v) + q := by
  obtain ⟨G,hG⟩ := getSample c S
  apply Classical.byContradiction
  intro hno
  have hmin (v) (hv : S v) : q+1 ≤ degreeIn G S v := by
    have h : ¬palette c S ≤ palette c (without S v) + q := fun h => hno ⟨v,hv,h⟩
    have := lowCost hG v
    omega
  rw [←sampleCount hG] at hd
  have hc := noGap hn hk hq hu hd hmin
  have hf := denseShort hn hk hq hu hd (avoidRep hs hG.1)
  obtain ⟨h2,ht,h3⟩ := denseEndpoints hk hq hu hd
  have ha := kopylovCycle hc (by omega : k ≤ card S) (by omega) hf
  rw [hn] at ha
  have hmax : countIn G S ≤ h (k-1+q) k ((k-1)/2) := by omega
  by_cases he : k%2 = 0
  · rw [show (k-1)/2 = k/2-1 by omega] at hmax;omega
  by_cases hsmall : k = 7
  · have := h7 hsmall
    subst k
    have hq' : q = 1 := by omega
    subst q
    unfold dense at hd
    change countIn G S ≤ 15 at hmax
    change 15+1+3 ≤ countIn G S+3 at hd
    omega
  have hkl : 9 ≤ k := by omega
  have hh : stability (card S) k < countIn G S := by
    unfold stability
    rw [hn,show (k-1)/2 = k/2 by omega]
    exact Nat.max_lt.mpr ⟨h3 (by omega),ht⟩
  rcases fklvStability hc (by omega) hkl (by omega) hf hh with hi|hi
  · have := hCap (by omega) hi
    rw [hn] at this;omega
  let t := (k-1)/2
  have heq : k = 2*t+1 := by unfold t;omega
  change inH G S k t at hi
  rw [heq] at hi
  rw [←hn,show k/2=t by unfold t;omega,heq] at ht
  exact strongBipart (by unfold t;omega) (heq ▸ hs) hG.1
    (fklvDense (by unfold t;omega) (by omega) hi ht)

end
end Papers.arxiv_2612_35802.CycleBound
