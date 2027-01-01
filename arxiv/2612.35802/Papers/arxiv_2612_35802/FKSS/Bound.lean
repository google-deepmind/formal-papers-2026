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

public import Papers.arxiv_2612_35802.FKSS.Special

@[expose] public section

/-!
# The nonspanning matching formula

This is Theorem 1.1 of Fujita, Kaneko, Schiermeyer and Suzuki,
*A Rainbow k-Matching in the Complete Graph with r Colors* (2009), doi:10.37236/140.
The paper gives the forcing threshold. Subtracting one gives the maximum used here.

Follow §2 with a rainbow matching M of size m-1 and the list H of unmatched vertices.
The strict host inequality gives |H| ≥ 3. Discard the colors of M from a representative
graph and split M into three lists.

* P consists of the pairs whose colors occur in H.
* Q consists of the remaining pairs sending more than 2|P| edges to H and the ends of P.
* B consists of the other pairs.

Use lower-case p, q, r, h for the lengths of P, Q, B, H. The proof counts the
representative edges in the order B, Q, P. For the last group we need only the
savings proved in `Special`. The step `endpoint` allows these smaller savings by
comparing doubled counts directly to L for r ≤ 2h+1 and to K otherwise.
-/

namespace Papers.arxiv_2612_35802.FKSS
open Classical
noncomputable section
variable {n : Nat}
variable {M S T P Q : List (Pair n)} {i j k : Pair n} {x y u v : Fin n}
    {U : VSet n} {G : Rel n} {c : Coloring n} {a b : Bool}

open Split

/-- Combined upper estimate for matching edges and the three classes of incident extra edges. -/
def total (p q r h : Nat) :=
  (p + q + r) + (2*p + 2*chooseTwo p) +
    ((h + 2*p)*q + 3*chooseTwo q) + ((2*p + 3*q)*r + 4*chooseTwo r)

theorem saving (a : Nat) : 4 ≤ a*(a+1) + 2*correction (a+1) := by
  unfold correction
  split
  · omega
  split
  · have ha : a = 1 := by omega
    subst a
    decide
  · have ha : 2 ≤ a := by omega
    have := Nat.mul_le_mul ha (show 3 ≤ a+1 by omega)
    omega

theorem endpoint {p q r h z m n : Nat} (hp : 1 ≤ p) (hh : 3 ≤ h) (hm : m = p+q+r+1)
    (hn : n = 2*(p+q+r)+h) (hb : z + correction p ≤ total p q r h) :
    z ≤ max (K m) (L m n) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm 1 a] at *
  subst m n
  have t1 := twiceChoose (a+1)
  have t2 := twiceChoose q
  have t3 := twiceChoose r
  have sv := saving a
  unfold total at hb
  by_cases hr : r ≤ 2*h+1
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    unfold L
    rw [show a+1+q+r+1-2 = a+q+r by omega, Nat.add_sub_cancel]
    have t4 := twiceChoose (a+1+q+r)
    have h1 := Nat.mul_le_mul_left r hr
    have h2 := Nat.mul_le_mul_left a (show 6 ≤ 2*h by omega)
    have h3 : 0 ≤ a*q := Nat.zero_le _
    have h4 : 0 ≤ a*r := Nat.zero_le _
    grind
  · apply Nat.le_trans _ (Nat.le_max_left _ _)
    unfold K
    rw [show 2*(a+1+q+r+1)-3 = 2*(a+q+r)+1 by omega]
    have t4 := twiceChoose (2*(a+q+r)+1)
    have h1 := Nat.mul_le_mul_left q (show 2*h+1 ≤ 2*r by omega)
    have h2 := Nat.mul_le_mul_left a (show 7 ≤ 4*r by omega)
    have h3 : 0 ≤ a*q := Nat.zero_le _
    have h4 : 0 ≤ q*q := Nat.zero_le _
    have h5 : 0 ≤ a*a := Nat.zero_le _
    grind

theorem Split.count {H : HList n} {A B : List (Pair n)}
    (D : Split M P A H G c) (dp : P.Nodup) (dq : Q.Nodup) (db : B.Nodup)
    (hq : ∀ i, i ∈ Q ↔ i ∈ A ∧ high G H P i)
    (hb : ∀ i, i ∈ B ↔ i ∈ A ∧ ¬ high G H P i) :
    (B ++ (Q ++ P)).length + (crossEdges G H (B ++ (Q ++ P))).length + correction P.length ≤
      total P.length Q.length B.length H.length := by
  have kp := D.specialBound dp
  have kq := crossEdgesBound (G := G) (H := H) (d := 3) (w := H.length + 2*P.length) Q P dq
    (fun i hi => Nat.add_le_add
      (D.frame.lock.toFreeBound (D.sub ((hq i).mp hi).1) D.hd (fun _ h => h) (by have := D.hl; omega))
      (D.toSpecialBound ((hq i).mp hi).1))
    (fun i hi j hj hne => D.highPairBound ((hq i).mp hi).1 ((hq j).mp hj).1 hne
      ((hq i).mp hi).2 ((hq j).mp hj).2)
  have kb := crossEdgesBound (G := G) (H := H) (d := 4) (w := 2*P.length + 3*Q.length)
    B (Q ++ P) db (by
      intro i hi
      obtain ⟨hiA,hsmall⟩ := (hb i).mp hi
      have h := D.lowPairBound hiA hsmall dq (fun h => hsmall ((hq i).mp h).2) (fun j => (hq j).mp)
      have add : toPairs G i (Q ++ P) = toPairs G i Q + toPairs G i P := by simp [toPairs]
      rw [add]
      omega) (fun i _ j _ _ => crossCap G i j)
  simp only [List.length_append, total]
  omega

theorem maximal {m : Nat} (hn : 2*m < n) (ha : avoids c (matching m))
    (hm : m = M.length+1) (hd : proper c M) :
    UsesColors c ≤ max (K m) (L m n) := by
  obtain ⟨R,hr,_⟩ := extendRainbow (c := c) (G := fun _ => False) (rainbowOf (by simp))
  let G := extra R c M
  have F : MatchingData M (free M) G c := matchingData hr.1 hd (by rw [← hm]; exact ha)
  let H := vertices (free M)
  have hH : ∀ z, z ∈ H ↔ free M z := fun _ => vertexMem
  have hv : verts H = free M := funext fun z => propext (hH z)
  have he : 2*M.length + H.length = n := by
    have h := cardOutside (verts (supp M))
    rw [cardList hd.1, flatLength] at h
    exact h
  let key (i) := decide (special c (verts H) i)
  let P := M.filter key
  let A := M.filter fun i => !key i
  let rich (i) := decide (high G H P i)
  let Q := A.filter rich
  let B := A.filter fun i => !rich i
  have D : Split M P A H G c := by
    refine ⟨hv.symm ▸ F, distinctVertices _, by omega, ?_, ?_⟩
    · intro i; simp [P,key]
    · intro i; simp [A,key]
  have hq : ∀ i, i ∈ Q ↔ i ∈ A ∧ high G H P i := by intro i; simp [Q,rich]
  have hb : ∀ i, i ∈ B ↔ i ∈ A ∧ ¬ high G H P i := by intro i; simp [B,rich]
  have hs : ∀ i, i ∈ B ++ (Q ++ P) ↔ i ∈ M := by
    intro i
    simp only [List.mem_append,hq,hb,D.key,D.rest]
    grind
  have hl : M.length = P.length + Q.length + B.length := by
    have hp : (P ++ A).Perm M := List.filter_append_perm key M
    have hq : (Q ++ B).Perm A := List.filter_append_perm rich A
    rw [← hp.length_eq, List.length_append, ← hq.length_eq, List.length_append]
    omega
  have dn := uniquePairs hd.1
  have da : A.Nodup := dn.sublist List.filter_sublist
  have k := D.count (dn.sublist List.filter_sublist) (da.sublist List.filter_sublist)
    (da.sublist List.filter_sublist) hq hb
  have kl := palette hr F hH hs
  exact endpoint (q := Q.length) (r := B.length) D.specialPositive D.hl (by omega) (by omega)
    (Nat.le_trans (Nat.add_le_add_right kl _) k)

theorem increase {m n : Nat} (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    max (K m) (L m n) ≤ max (K (m+1)) (L (m+1) n) := by
  apply Nat.max_le.mpr
  constructor
  · apply Nat.le_trans _ (Nat.le_max_left _ _)
    unfold K chooseTwo
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))) _
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  unfold L
  rw [show m+1-1 = m-1+1 by omega, nextChoose,
    show m+1-2 = m-2+1 by omega, Nat.succ_mul]
  omega

/-- FKSS Theorem 1.1, in the maximum-avoiding convention. The parameter
`base` is the project's already checked two-edge case on the same host. -/
theorem formula {m n : Nat} (hm : 3 ≤ m) (hn : 2*m < n)
    (base : antiRamsey n (matching 2) = 1) :
    antiRamsey n (matching m) = max (K m) (L m n) := by
  have he : allEven (matching m) := by simp [allEven, matching, show m ≠ 0 by omega]
  apply Nat.le_antisymm _ (Nat.max_le.mpr
    ⟨cliqueKLower (by omega) (by omega) (matchingSum m) (fun i hi => (he i hi).1),
      linearLower hm (by omega) (matchingSum m) he⟩)
  -- If the coloring has no rainbow (m-1)-matching, apply the smaller case.
  -- Otherwise count relative to any such matching.
  have upper (k : Nat) (hk : 2 ≤ k) (ht : 2*k < n) :
      antiRamsey n (matching k) ≤ max (K k) (L k n) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 1
      · subst k
        rw [base]
        exact Nat.le_trans (show 1 ≤ K 2 by decide) (Nat.le_max_left _ _)
      apply arBound.mpr
      intro d hd
      by_cases hcopy : HasRainbowCopy d (matching k)
      · obtain ⟨M, hM, hdM⟩ := copyEquiv.mp hcopy
        exact maximal ht hd (by rw [hM]) hdM
      exact Nat.le_trans (arWitness hcopy)
        (Nat.le_trans (ih (by omega) (by omega)) (increase (by omega) (by omega)))
  exact upper m (by omega) hn

end
end Papers.arxiv_2612_35802.FKSS
