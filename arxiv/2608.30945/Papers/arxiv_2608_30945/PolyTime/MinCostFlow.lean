/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_30945.Algorithm.MinCostFlow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Papers.arxiv_2608_30945.PolyTime.Combinators
import Papers.arxiv_2608_30945.PolyTime.MaxFlow
import Papers.arxiv_2608_30945.PolyTime.MaxFlowInvariants

/-!
# Polynomial-time certificates for `MinCostFlow`

This file proves `Turing.MultiTapeTM.ComputableInPolyTime` for all functions of
`Papers.arxiv_2608_30945.Algorithm.MinCostFlow`: `resCost`, `relax`, `distances`, `admissible`,
`costPhase`, and `minCostFlowResidual`.

Matrices are encoded with `encList (encList encNat)`, distances as `encList (encOption encIntBin)`,
vertex indices with `encNat`, and the cost-bound parameter `C` of `minCostFlowResidual` with
`encUnary` (since the primal-dual loop runs `N (C + 1) + 1` phases).
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open MaxFlow Turing.MultiTapeTM ComputableInPolyTime Cslib

private abbrev encM : List (List ℕ) ↪ List Bool := encList (encList encNat)
private abbrev encDist : List (Option ℤ) ↪ List Bool := encList (encOption encIntBin)

/-! ### `resCost` -/

/-- `MaxFlow.resCost` runs in polynomial time with binary matrices, binary endpoints, and binary
integer output. -/
theorem computableInPolyTime_resCost :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => resCost p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encNat)
        encNat) encIntBin := by
  unfold resCost
  have hcond : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ =>
        decide (0 < entry p.1.1.1 p.1.2 p.2))
      (encPair (encPair (encPair encM encM) encNat) encNat) encBool :=
    binary_lt' (const 0) (entry_polyTime (by fun_prop) (by fun_prop) (by fun_prop))
  have hpos : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => (entry p.1.1.2 p.1.2 p.2 : ℤ))
      (encPair (encPair (encPair encM encM) encNat) encNat) encIntBin :=
    intBin_natCast.comp (entry_polyTime (by fun_prop) (by fun_prop) (by fun_prop))
  have hneg : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => -(entry p.1.1.2 p.2 p.1.2 : ℤ))
      (encPair (encPair (encPair encM encM) encNat) encNat) encIntBin :=
    intBin_neg.comp (intBin_natCast.comp (entry_polyTime (by fun_prop) (by fun_prop) (by fun_prop)))
  exact ite_decide hcond hpos hneg

private theorem resCost_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {cap cost : γ → List (List ℕ)} {u w : γ → ℕ}
    (hcap : ComputableInPolyTime cap encIn encM)
    (hcost : ComputableInPolyTime cost encIn encM)
    (hu : ComputableInPolyTime u encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => resCost (cap x) (cost x) (u x) (w x)) encIn encIntBin := by
  simpa only [Function.comp_def] using
    computableInPolyTime_resCost.comp (((hcap.prod hcost).prod hu).prod hw)

/-! ### `relax` and `distances` invariants and polytime proofs -/

private def relaxInnerStep (cap cost res : List (List ℕ)) (u : ℕ) (du : ℤ)
    (d : List (Option ℤ)) (w : ℕ) : List (Option ℤ) :=
  if 0 < entry res u w then
    let c := du + resCost cap cost u w
    match d.getD w none with
    | some dw => if c < dw then d.set w (some c) else d
    | none => d.set w (some c)
  else d

private def relaxOuterStep (cap cost res : List (List ℕ))
    (d : List (Option ℤ)) (u : ℕ) : List (Option ℤ) :=
  match d.getD u none with
  | none => d
  | some du => (List.range res.length).foldl (relaxInnerStep cap cost res u du) d

private theorem resCost_natAbs_le (cap cost : List (List ℕ)) (u w : ℕ) :
    (resCost cap cost u w).natAbs ≤ 2 ^ (encM cost).length := by
  have hentry : ∀ a b, entry cost a b ≤ 2 ^ (encM cost).length := by
    intro a b
    by_cases ha : a < cost.length
    · by_cases hb : b < cost[a].length
      · rw [entry_eq_getElem cost ha hb]
        have hsz : cost[a][b].size ≤ (encM cost).length := by
          rw [← length_encNat_eq_size]
          exact length_encNat_le_encMatrix (List.getElem_mem ha) (List.getElem_mem hb)
        exact Nat.le_of_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hsz))
      · rw [entry_eq_zero_of_not_bounds cost a b
          (fun ⟨_, h⟩ => hb (by rwa [List.getD_eq_getElem _ _ ha] at h))]
        exact Nat.zero_le _
    · rw [entry_eq_zero_of_not_bounds cost a b (fun ⟨h, _⟩ => ha h)]
      exact Nat.zero_le _
  unfold resCost
  split_ifs
  · simpa only [Int.natAbs_natCast] using hentry u w
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hentry w u

private theorem relaxInnerStep_bounds (cap cost res : List (List ℕ)) (u : ℕ) (du : ℤ)
    (d : List (Option ℤ)) (w : ℕ) {M C : ℕ}
    (hdu : du.natAbs ≤ M)
    (hC : ∀ a b, (resCost cap cost a b).natAbs ≤ C)
    (hd : ∀ z, some z ∈ d → z.natAbs ≤ M + C) :
    (relaxInnerStep cap cost res u du d w).length = d.length ∧
      ∀ z, some z ∈ relaxInnerStep cap cost res u du d w → z.natAbs ≤ M + C := by
  unfold relaxInnerStep
  have hset : ∀ c : ℤ, c.natAbs ≤ M + C →
      (d.set w (some c)).length = d.length ∧
        ∀ z, some z ∈ d.set w (some c) → z.natAbs ≤ M + C := by
    intro c hc
    refine ⟨List.length_set, fun z hz => ?_⟩
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hz
    rw [List.getElem_set] at heq
    split_ifs at heq
    · exact Option.some.inj heq ▸ hc
    · exact hd z (heq ▸ List.getElem_mem (by simp only [List.length_set] at hi; exact hi))
  have hc_le : (du + resCost cap cost u w).natAbs ≤ M + C :=
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add hdu (hC u w))
  split_ifs
  · cases d.getD w none with
    | none => exact hset _ hc_le
    | some dw =>
      dsimp only
      split_ifs
      · exact hset _ hc_le
      · exact ⟨rfl, hd⟩
  · exact ⟨rfl, hd⟩

private theorem foldl_relaxInnerStep_bounds (cap cost res : List (List ℕ)) (u : ℕ) (du : ℤ)
    {M C : ℕ} (hdu : du.natAbs ≤ M) (hC : ∀ a b, (resCost cap cost a b).natAbs ≤ C) :
    ∀ (l : List ℕ) (d : List (Option ℤ)),
      (∀ z, some z ∈ d → z.natAbs ≤ M + C) →
      (l.foldl (relaxInnerStep cap cost res u du) d).length = d.length ∧
        ∀ z, some z ∈ l.foldl (relaxInnerStep cap cost res u du) d → z.natAbs ≤ M + C
  | [], d, hd => ⟨rfl, hd⟩
  | w :: t, d, hd => by
    obtain ⟨hlen1, hd1⟩ := relaxInnerStep_bounds cap cost res u du d w hdu hC hd
    obtain ⟨hlen2, hd2⟩ := foldl_relaxInnerStep_bounds cap cost res u du hdu hC t _ hd1
    exact ⟨hlen2.trans hlen1, hd2⟩

private theorem relaxOuterStep_bounds (cap cost res : List (List ℕ))
    (d : List (Option ℤ)) (u : ℕ) {M C : ℕ}
    (hC : ∀ a b, (resCost cap cost a b).natAbs ≤ C)
    (hd : ∀ z, some z ∈ d → z.natAbs ≤ M) :
    (relaxOuterStep cap cost res d u).length = d.length ∧
      ∀ z, some z ∈ relaxOuterStep cap cost res d u → z.natAbs ≤ M + C := by
  unfold relaxOuterStep
  cases hget : d.getD u none with
  | none => exact ⟨rfl, fun z hz => (hd z hz).trans (Nat.le_add_right M C)⟩
  | some du =>
    have hdu_mem : some du ∈ d := by
      by_cases hu : u < d.length
      · rw [List.getD_eq_getElem _ _ hu] at hget
        exact hget ▸ List.getElem_mem hu
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hu)] at hget
        exact nomatch hget
    exact foldl_relaxInnerStep_bounds cap cost res u du (hd du hdu_mem) hC
      (List.range res.length) d (fun z hz => (hd z hz).trans (Nat.le_add_right M C))

private theorem foldl_relaxOuterStep_bounds (cap cost res : List (List ℕ))
    {C : ℕ} (hC : ∀ a b, (resCost cap cost a b).natAbs ≤ C) :
    ∀ (l : List ℕ) (d : List (Option ℤ)) (M : ℕ),
      (∀ z, some z ∈ d → z.natAbs ≤ M) →
      (l.foldl (relaxOuterStep cap cost res) d).length = d.length ∧
        ∀ z, some z ∈ l.foldl (relaxOuterStep cap cost res) d → z.natAbs ≤ M + l.length * C
  | [], d, M, hd => ⟨rfl, by simpa only [List.foldl_nil, List.length_nil, Nat.zero_mul,
      Nat.add_zero] using hd⟩
  | u :: t, d, M, hd => by
    obtain ⟨hlen1, hd1⟩ := relaxOuterStep_bounds cap cost res d u hC hd
    obtain ⟨hlen2, hd2⟩ := foldl_relaxOuterStep_bounds cap cost res hC t _ (M + C) hd1
    refine ⟨hlen2.trans hlen1, fun z hz => ?_⟩
    have h := hd2 z hz
    have hmul : (t.length + 1) * C = t.length * C + C := Nat.succ_mul t.length C
    simp only [List.length_cons]
    omega

private theorem length_encDist_le (d : List (Option ℤ)) {N B : ℕ}
    (hN : d.length ≤ N)
    (hB : ∀ z, some z ∈ d → z.natAbs ≤ B) :
    (encDist d).length ≤ N * (2 * (B.size + 2) + 1) := by
  refine (length_encList_le (encOption encIntBin) d fun o ho => ?_).trans
    (Nat.mul_le_mul_right _ hN)
  refine length_encOption_le encIntBin fun z hz => ?_
  rw [length_encIntBin]
  exact Nat.add_le_add_right (Nat.size_le_size (hB z (hz ▸ ho))) 1

private theorem natAbs_le_two_pow_encDist {d : List (Option ℤ)} {z : ℤ} (hz : some z ∈ d) :
    z.natAbs ≤ 2 ^ (encDist d).length := by
  have h1 : (encOption encIntBin (some z)).length ≤ (encDist d).length :=
    SizedListEncoding.length_elem_le (encA := encOption encIntBin) (encL := encDist) d (some z) hz
  have h2 : z.natAbs.size ≤ (encDist d).length := by
    simp only [encOption_some, List.length_cons, length_encIntBin] at h1
    omega
  exact Nat.le_of_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) h2))

private theorem size_mul_two_pow_le (k L : ℕ) : (k * 2 ^ L).size ≤ k + L + 1 := by
  rw [← length_encNat_eq_size]
  have h1 := length_encNat_mul_le k (2 ^ L)
  have h2 := length_encNat_le_self k
  have h3 : (encNat (2 ^ L)).length = L + 1 := by rw [length_encNat_eq_size, Nat.size_pow]
  omega

/-- Tuple parameter for the inner Bellman–Ford relaxation step:
`(((((cap, cost), res), u), du), dist), w`. -/
private abbrev RelaxIn :=
  (((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × ℕ) × ℤ) × List (Option ℤ)) × ℕ

private abbrev RelaxIn.cap (q : RelaxIn) : List (List ℕ) := q.1.1.1.1.1.1
private abbrev RelaxIn.cost (q : RelaxIn) : List (List ℕ) := q.1.1.1.1.1.2
private abbrev RelaxIn.res (q : RelaxIn) : List (List ℕ) := q.1.1.1.1.2
private abbrev RelaxIn.u (q : RelaxIn) : ℕ := q.1.1.1.2
private abbrev RelaxIn.du (q : RelaxIn) : ℤ := q.1.1.2
private abbrev RelaxIn.dist (q : RelaxIn) : List (Option ℤ) := q.1.2
private abbrev RelaxIn.w (q : RelaxIn) : ℕ := q.2

/-- Conditional distance update inside `relaxInnerStep` when `d.getD w none = some dw`. -/
private theorem computableInPolyTime_relaxInnerStep_some :
    let Q := encPair (encPair (encPair (encPair (encPair (encPair encM encM) encM) encUnary)
      encIntBin) encDist) encUnary
    ComputableInPolyTime
      (fun r : RelaxIn × ℤ =>
        if r.1.du + resCost r.1.cap r.1.cost r.1.u r.1.w < r.2 then
          r.1.dist.set r.1.w (some (r.1.du + resCost r.1.cap r.1.cost r.1.u r.1.w))
        else r.1.dist)
      (encPair Q encIntBin) encDist := by
  let Q := encPair (encPair (encPair (encPair (encPair (encPair encM encM) encM) encUnary)
    encIntBin) encDist) encUnary
  let R := encPair Q encIntBin
  have hu : ComputableInPolyTime (fun r : RelaxIn × ℤ => r.1.u) R encNat :=
    unary_to_binary.comp (by fun_prop)
  have hw : ComputableInPolyTime (fun r : RelaxIn × ℤ => r.1.w) R encNat :=
    unary_to_binary.comp (by fun_prop)
  have hc : ComputableInPolyTime
      (fun r : RelaxIn × ℤ => r.1.du + resCost r.1.cap r.1.cost r.1.u r.1.w) R encIntBin :=
    intBin_add' (by fun_prop) (resCost_polyTime (by fun_prop) (by fun_prop) hu hw)
  have hset : ComputableInPolyTime
      (fun r : RelaxIn × ℤ =>
        r.1.dist.set r.1.w (some (r.1.du + resCost r.1.cap r.1.cost r.1.u r.1.w)))
      R encDist :=
    listSet_unary (by fun_prop) (by fun_prop) ((optionSome encIntBin).comp hc)
  exact ite_decide (intBin_lt' hc (by fun_prop)) hset (by fun_prop)

/-- One inner relaxation step of `MaxFlow.relax` runs in polynomial time. -/
private theorem computableInPolyTime_relaxInnerStep :
    ComputableInPolyTime
      (fun q : RelaxIn => relaxInnerStep q.cap q.cost q.res q.u q.du q.dist q.w)
      (encPair (encPair (encPair (encPair (encPair (encPair encM encM) encM) encUnary) encIntBin)
        encDist) encUnary) encDist := by
  let Q := encPair (encPair (encPair (encPair (encPair (encPair encM encM) encM) encUnary)
    encIntBin) encDist) encUnary
  unfold relaxInnerStep
  have hu : ComputableInPolyTime (fun q : RelaxIn => q.u) Q encNat :=
    unary_to_binary.comp (by fun_prop)
  have hw_bin : ComputableInPolyTime (fun q : RelaxIn => q.w) Q encNat :=
    unary_to_binary.comp (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun q : RelaxIn => decide (0 < entry q.res q.u q.w)) Q encBool :=
    binary_lt' (const 0) (entry_polyTime (by fun_prop) hu hw_bin)
  have hc : ComputableInPolyTime
      (fun q : RelaxIn => q.du + resCost q.cap q.cost q.u q.w) Q encIntBin :=
    intBin_add' (by fun_prop) (resCost_polyTime (by fun_prop) (by fun_prop) hu hw_bin)
  have hset : ComputableInPolyTime
      (fun q : RelaxIn => q.dist.set q.w (some (q.du + resCost q.cap q.cost q.u q.w)))
      Q encDist :=
    listSet_unary (by fun_prop) (by fun_prop) ((optionSome encIntBin).comp hc)
  have hget : ComputableInPolyTime
      (fun q : RelaxIn => q.dist.getD q.w none) Q (encOption encIntBin) :=
    listGetDWithInput (by fun_prop) (by fun_prop) none
  have hbody : ComputableInPolyTime
      (fun q : RelaxIn =>
        let c := q.du + resCost q.cap q.cost q.u q.w
        match q.dist.getD q.w none with
        | some dw => if c < dw then q.dist.set q.w (some c) else q.dist
        | none => q.dist.set q.w (some c)) Q encDist :=
    (optionElimWithInput hget hset computableInPolyTime_relaxInnerStep_some).of_enc_eq fun q =>
      congrArg encDist (by cases q.dist.getD q.w none <;> rfl)
  exact ite_decide hcond hbody (by fun_prop)

private def relaxInnerStepP
    (p : ((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × ℕ) × ℤ))
    (d : List (Option ℤ)) (w : ℕ) : List (Option ℤ) :=
  relaxInnerStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 d w

private def relaxOuterStepP
    (p : (List (List ℕ) × List (List ℕ)) × List (List ℕ))
    (d : List (Option ℤ)) (u : ℕ) : List (Option ℤ) :=
  relaxOuterStep p.1.1 p.1.2 p.2 d u

/-- Encoded-size bound on intermediate distance lists during the inner fold of `relaxOuterStep`. -/
private theorem relaxOuterStep_fold_encLength_le
    (r : ((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) × ℕ) × ℤ)
    (i : ℕ) :
    let encW := encPair (encPair (encPair (encPair (encPair encM encM) encM) encDist) encUnary)
      encIntBin
    let L := (encW r).length
    (encDist (((List.range r.1.1.1.2.length).take i).foldl
      (relaxInnerStepP ((((r.1.1.1.1.1, r.1.1.1.1.2), r.1.1.1.2), r.1.2), r.2)) r.1.1.2)).length ≤
      L * (2 * (L + 4) + 1) := by
  intro encW L
  have hcostL : (encM r.1.1.1.1.2).length ≤ L :=
    (((length_le_encPair_right encM encM r.1.1.1.1).trans
      (length_le_encPair_left _ encM r.1.1.1)).trans
      (length_le_encPair_left _ encDist r.1.1)).trans
      ((length_le_encPair_left _ encUnary r.1).trans (length_le_encPair_left _ encIntBin r))
  have hdL : (encDist r.1.1.2).length ≤ L :=
    (length_le_encPair_right _ encDist r.1.1).trans
      ((length_le_encPair_left _ encUnary r.1).trans (length_le_encPair_left _ encIntBin r))
  have hduL : (encIntBin r.2).length ≤ L := length_le_encPair_right _ encIntBin r
  have hdu : r.2.natAbs ≤ 2 ^ L := by
    have hsz : r.2.natAbs.size ≤ L := by rw [length_encIntBin] at hduL; omega
    exact Nat.le_of_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hsz))
  have hC : ∀ a b, (resCost r.1.1.1.1.1 r.1.1.1.1.2 a b).natAbs ≤ 2 ^ L := fun a b =>
    (resCost_natAbs_le _ _ a b).trans (Nat.pow_le_pow_right (by omega) hcostL)
  have hd : ∀ z, some z ∈ r.1.1.2 → z.natAbs ≤ 2 ^ L + 2 ^ L := fun z hz =>
    ((natAbs_le_two_pow_encDist hz).trans (Nat.pow_le_pow_right (by omega) hdL)).trans
      (Nat.le_add_right _ _)
  obtain ⟨hlen, hbd⟩ := foldl_relaxInnerStep_bounds r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.1.2
    r.1.2 r.2 hdu hC ((List.range r.1.1.1.2.length).take i) r.1.1.2 hd
  have hN : r.1.1.2.length ≤ L :=
    (SizedListEncoding.length_le (encA := encOption encIntBin) (encL := encDist) r.1.1.2).trans hdL
  have hsz : (2 ^ L + 2 ^ L).size + 2 ≤ L + 4 := by
    have h1 : 2 ^ L + 2 ^ L = 2 ^ (L + 1) := by ring
    rw [h1, Nat.size_pow]
  exact (length_encDist_le _ (hlen ▸ hN) hbd).trans
    (Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsz) 1))

/-- One outer vertex relaxation step of `MaxFlow.relax` runs in polynomial time. -/
private theorem computableInPolyTime_relaxOuterStep :
    ComputableInPolyTime
      (fun q : (((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) × ℕ =>
        relaxOuterStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encM encM) encM) encDist) encUnary) encDist := by
  let encIn := encPair (encPair (encPair (encPair encM encM) encM) encDist) encUnary
  let encW := encPair encIn encIntBin
  have hget : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) × ℕ =>
        q.1.2.getD q.2 none) encIn (encOption encIntBin) :=
    listGetDWithInput (by fun_prop) (by fun_prop) none
  have hB : PolyBounded (fun r : ((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) ×
        List (Option ℤ)) × ℕ) × ℤ => (encW r).length)
      (fun r => (encW r).length * (2 * ((encW r).length + 4) + 1)) := by
    refine PolyBounded.of_forall_le 12 2 fun r => ?_
    set L := (encW r).length
    have : L * (2 * (L + 4) + 1) ≤ 12 * (L + 1) ^ 2 := by nlinarith
    exact this
  let encPar := encPair (encPair (encPair (encPair encM encM) encM) encUnary) encIntBin
  have hpar : ComputableInPolyTime
      (fun r : ((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) × ℕ) × ℤ =>
        ((((r.1.1.1.1.1, r.1.1.1.1.2), r.1.1.1.2), r.1.2), r.2)) encW encPar := by fun_prop
  have hlist : ComputableInPolyTime
      (fun r : ((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) × ℕ) × ℤ =>
        List.range r.1.1.1.2.length) encW (encList encUnary) := by fun_prop
  have hinit : ComputableInPolyTime
      (fun r : ((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) × ℕ) × ℤ =>
        r.1.1.2) encW encDist := by fun_prop
  have hfold : ComputableInPolyTime
      (fun r : ((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) × ℕ) × ℤ =>
        (List.range r.1.1.1.2.length).foldl
          (relaxInnerStepP ((((r.1.1.1.1.1, r.1.1.1.1.2), r.1.1.1.2), r.1.2), r.2)) r.1.1.2)
      encW encDist :=
    ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encDist)
      (encL := encList encUnary) (encP := encPar) (step := relaxInnerStepP)
      hpar hlist hinit computableInPolyTime_relaxInnerStep hB fun r i _ =>
        relaxOuterStep_fold_encLength_le r i
  have hd_id : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) × ℕ => q.1.2)
      encIn encDist := by fun_prop
  exact (optionElimWithInput hget hd_id hfold).of_enc_eq fun q => congrArg encDist (by
    unfold relaxOuterStep; cases q.1.2.getD q.2 none <;> rfl)

/-- Encoded-size bound on intermediate distance lists during `MaxFlow.relax`. -/
private theorem relax_fold_encLength_le
    (p : ((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) (i : ℕ) :
    let encIn := encPair (encPair (encPair encM encM) encM) encDist
    let L := (encIn p).length
    (encDist (((List.range p.1.2.length).take i).foldl (relaxOuterStepP p.1) p.2)).length ≤
      L * (2 * (2 * L + 4) + 1) := by
  intro encIn L
  have hcostL : (encM p.1.1.2).length ≤ L :=
    ((length_le_encPair_right encM encM p.1.1).trans
      (length_le_encPair_left _ encM p.1)).trans (length_le_encPair_left _ encDist p)
  have hresL : p.1.2.length ≤ L :=
    (SizedListEncoding.length_le (encA := encList encNat) (encL := encM) p.1.2).trans
      ((length_le_encPair_right _ encM p.1).trans (length_le_encPair_left _ encDist p))
  have hdL : (encDist p.2).length ≤ L := length_le_encPair_right _ encDist p
  have hC : ∀ a b, (resCost p.1.1.1 p.1.1.2 a b).natAbs ≤ 2 ^ L := fun a b =>
    (resCost_natAbs_le _ _ a b).trans (Nat.pow_le_pow_right (by omega) hcostL)
  have hd0 : ∀ z, some z ∈ p.2 → z.natAbs ≤ 2 ^ L := fun z hz =>
    (natAbs_le_two_pow_encDist hz).trans (Nat.pow_le_pow_right (by omega) hdL)
  obtain ⟨hlen, hbd⟩ := foldl_relaxOuterStep_bounds p.1.1.1 p.1.1.2 p.1.2 hC
    ((List.range p.1.2.length).take i) p.2 (2 ^ L) hd0
  have hplen : ((List.range p.1.2.length).take i).length ≤ L := by
    have h1 := List.length_take_le' i (List.range p.1.2.length)
    simp only [List.length_range] at h1; omega
  have hbd' : ∀ z, some z ∈ ((List.range p.1.2.length).take i).foldl
      (relaxOuterStepP p.1) p.2 → z.natAbs ≤ (L + 1) * 2 ^ L := fun z hz => by
    calc z.natAbs ≤ 2 ^ L + ((List.range p.1.2.length).take i).length * 2 ^ L := hbd z hz
      _ ≤ 2 ^ L + L * 2 ^ L := Nat.add_le_add_left (Nat.mul_le_mul_right _ hplen) _
      _ = (L + 1) * 2 ^ L := by ring
  have hN : p.2.length ≤ L :=
    (SizedListEncoding.length_le (encA := encOption encIntBin) (encL := encDist) p.2).trans hdL
  have hsz : ((L + 1) * 2 ^ L).size + 2 ≤ 2 * L + 4 := by
    have := size_mul_two_pow_le (L + 1) L; omega
  exact (length_encDist_le _ (hlen ▸ hN) hbd').trans
    (Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsz) 1))

/-- `MaxFlow.relax` runs in polynomial time. -/
theorem computableInPolyTime_relax :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ) =>
        relax p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encList (encList encNat))) (encList (encOption encIntBin)))
      (encList (encOption encIntBin)) := by
  let encIn := encPair (encPair (encPair encM encM) encM) encDist
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => (encIn p).length * (2 * (2 * (encIn p).length + 4) + 1)) := by
    refine PolyBounded.of_forall_le 14 2 fun p => ?_
    set L := (encIn p).length
    have : L * (2 * (2 * L + 4) + 1) ≤ 14 * (L + 1) ^ 2 := by nlinarith
    exact this
  let encPar := encPair (encPair encM encM) encM
  have hfold : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ) =>
        (List.range p.1.2.length).foldl (relaxOuterStepP p.1) p.2)
      encIn encDist :=
    ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encDist)
      (encL := encList encUnary) (encP := encPar) (step := relaxOuterStepP)
      (by fun_prop) (by fun_prop) (by fun_prop) computableInPolyTime_relaxOuterStep hB
      fun p i _ => relax_fold_encLength_le p i
  exact hfold.of_enc_eq fun p => congrArg encDist rfl

private theorem iterate_relax_bounds (cap cost res : List (List ℕ)) (s : ℕ)
    {C : ℕ} (hC : ∀ a b, (resCost cap cost a b).natAbs ≤ C) (k : ℕ) :
    let d0 := (List.range res.length).map fun v => if v = s then some (0 : ℤ) else none
    ((relax cap cost res)^[k] d0).length = res.length ∧
      ∀ z, some z ∈ (relax cap cost res)^[k] d0 → z.natAbs ≤ k * (res.length * C) := by
  intro d0
  induction k with
  | zero =>
    refine ⟨by simp only [Function.iterate_zero_apply, d0, List.length_map, List.length_range],
      fun z hz => ?_⟩
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hz
    split_ifs at hv
    have : z = 0 := (Option.some.inj hv).symm
    simp only [this, Int.natAbs_zero, Nat.zero_le]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hlen, hbd⟩ := foldl_relaxOuterStep_bounds cap cost res hC (List.range res.length)
      ((relax cap cost res)^[k] d0) (k * (res.length * C)) ih.2
    refine ⟨hlen.trans ih.1, fun z hz => ?_⟩
    have h1 := hbd z hz
    simp only [List.length_range] at h1
    have h2 : (k + 1) * (res.length * C) = k * (res.length * C) + res.length * C :=
      Nat.succ_mul k (res.length * C)
    omega

/-- Encoded-size bound on intermediate distance lists during `MaxFlow.distances`. -/
private theorem distances_iter_encLength_le
    (p : ((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × ℕ) {i : ℕ}
    (hi : i ≤ p.1.2.length) :
    let encIn := encPair (encPair (encPair encM encM) encM) encNat
    let L := (encIn p).length
    (encDist ((relax p.1.1.1 p.1.1.2 p.1.2)^[i]
      ((List.range p.1.2.length).map fun v => if v = p.2 then some (0 : ℤ) else none))).length ≤
      L * (2 * (L * L + L + 3) + 1) := by
  intro encIn L
  have hcostL : (encM p.1.1.2).length ≤ L :=
    ((length_le_encPair_right encM encM p.1.1).trans
      (length_le_encPair_left _ encM p.1)).trans (length_le_encPair_left _ encNat p)
  have hresL : p.1.2.length ≤ L :=
    (SizedListEncoding.length_le (encA := encList encNat) (encL := encM) p.1.2).trans
      ((length_le_encPair_right _ encM p.1).trans (length_le_encPair_left _ encNat p))
  have hC : ∀ a b, (resCost p.1.1.1 p.1.1.2 a b).natAbs ≤ 2 ^ L := fun a b =>
    (resCost_natAbs_le _ _ a b).trans (Nat.pow_le_pow_right (by omega) hcostL)
  obtain ⟨hlen, hbd⟩ := iterate_relax_bounds p.1.1.1 p.1.1.2 p.1.2 p.2 hC i
  have hiL : i ≤ L := hi.trans hresL
  have hbd' : ∀ z, some z ∈ (relax p.1.1.1 p.1.1.2 p.1.2)^[i]
      ((List.range p.1.2.length).map fun v => if v = p.2 then some (0 : ℤ) else none) →
      z.natAbs ≤ (L * L) * 2 ^ L := fun z hz => by
    calc z.natAbs ≤ i * (p.1.2.length * 2 ^ L) := hbd z hz
      _ = (i * p.1.2.length) * 2 ^ L := by ring
      _ ≤ (L * L) * 2 ^ L := Nat.mul_le_mul_right _ (Nat.mul_le_mul hiL hresL)
  have hsz : ((L * L) * 2 ^ L).size + 2 ≤ L * L + L + 3 := by
    have := size_mul_two_pow_le (L * L) L; omega
  exact (length_encDist_le _ (hlen.trans_le hresL) hbd').trans
    (Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsz) 1))

/-- `MaxFlow.distances` runs in polynomial time. -/
theorem computableInPolyTime_distances :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × ℕ =>
        distances p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encList (encList encNat))) encNat)
      (encList (encOption encIntBin)) := by
  let encIn := encPair (encPair (encPair encM encM) encM) encNat
  have hcount : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × ℕ => p.1.2.length)
      encIn encUnary := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × ℕ =>
        (List.range p.1.2.length).map fun v => if v = p.2 then some (0 : ℤ) else none)
      encIn encDist :=
    mapWithInput (range.comp hcount)
      (ite_decide (binary_eq' (unary_to_binary.comp (by fun_prop)) (by fun_prop))
        (const (some 0)) (const none))
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => (encIn p).length *
        (2 * ((encIn p).length * (encIn p).length + (encIn p).length + 3) + 1)) := by
    refine PolyBounded.of_forall_le 12 3 fun p => ?_
    set L := (encIn p).length
    have h1 : L * L + L + 3 ≤ 5 * (L + 1) ^ 2 := by nlinarith
    have h2 : 2 * (L * L + L + 3) + 1 ≤ 12 * (L + 1) ^ 2 := by
      have hsq : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
      omega
    calc L * (2 * (L * L + L + 3) + 1)
        ≤ (L + 1) * (12 * (L + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ L) h2
      _ = 12 * (L + 1) ^ 3 := by ring
  unfold distances
  exact iterateWith_triple (by fun_prop) (by fun_prop) (by fun_prop) hcount hinit
    computableInPolyTime_relax hB fun p _ hi => distances_iter_encLength_le p hi

/-! ### `admissible`, `costPhase`, and `minCostFlowResidual` -/

/-- Tuple parameter for the inner admissible-edge check:
`(((((cap, cost), res), dist), (row, u)), (val, w))`. -/
private abbrev AdmissibleIn :=
  ((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) ×
    (List ℕ × ℕ)) × (ℕ × ℕ)

private abbrev AdmissibleIn.cap (r : AdmissibleIn) : List (List ℕ) := r.1.1.1.1.1
private abbrev AdmissibleIn.cost (r : AdmissibleIn) : List (List ℕ) := r.1.1.1.1.2
private abbrev AdmissibleIn.dist (r : AdmissibleIn) : List (Option ℤ) := r.1.1.2
private abbrev AdmissibleIn.u (r : AdmissibleIn) : ℕ := r.1.2.2
private abbrev AdmissibleIn.val (r : AdmissibleIn) : ℕ := r.2.1
private abbrev AdmissibleIn.w (r : AdmissibleIn) : ℕ := r.2.2

/-- Inner option-elimination step of `MaxFlow.admissible` once `d.getD u none = some du`. -/
private theorem computableInPolyTime_admissible_outer :
    let encIn := encPair (encPair (encPair encM encM) encM) encDist
    let R := encPair (encPair encIn (encPair (encList encNat) encUnary)) (encPair encNat encUnary)
    ComputableInPolyTime
      (fun q : AdmissibleIn × ℤ =>
        (q.1.dist.getD q.1.w none).elim 0 fun dw =>
          if dw = q.2 + resCost q.1.cap q.1.cost q.1.u q.1.w then q.1.val else 0)
      (encPair R encIntBin) encNat := by
  let encIn := encPair (encPair (encPair encM encM) encM) encDist
  let R := encPair (encPair encIn (encPair (encList encNat) encUnary)) (encPair encNat encUnary)
  let S := encPair (encPair R encIntBin) encIntBin
  have hdw : ComputableInPolyTime
      (fun q : AdmissibleIn × ℤ => q.1.dist.getD q.1.w none)
      (encPair R encIntBin) (encOption encIntBin) :=
    listGetDWithInput (by fun_prop) (by fun_prop) none
  have hu : ComputableInPolyTime (fun s : (AdmissibleIn × ℤ) × ℤ => s.1.1.u) S encNat :=
    unary_to_binary.comp (by fun_prop)
  have hw : ComputableInPolyTime (fun s : (AdmissibleIn × ℤ) × ℤ => s.1.1.w) S encNat :=
    unary_to_binary.comp (by fun_prop)
  have hrc : ComputableInPolyTime
      (fun s : (AdmissibleIn × ℤ) × ℤ => resCost s.1.1.cap s.1.1.cost s.1.1.u s.1.1.w)
      S encIntBin :=
    resCost_polyTime (by fun_prop) (by fun_prop) hu hw
  have hinner : ComputableInPolyTime
      (fun s : (AdmissibleIn × ℤ) × ℤ =>
        if s.2 = s.1.2 + resCost s.1.1.cap s.1.1.cost s.1.1.u s.1.1.w then s.1.1.val else 0)
      S encNat :=
    ite_decide (decide_eq' (by fun_prop) (intBin_add' (by fun_prop) hrc)) (by fun_prop) (const 0)
  exact optionElimWithInput hdw (const 0) hinner

/-- `MaxFlow.admissible` runs in polynomial time. -/
theorem computableInPolyTime_admissible :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ) =>
        admissible p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encList (encList encNat))) (encList (encOption encIntBin)))
      (encList (encList encNat)) := by
  let encIn := encPair (encPair (encPair encM encM) encM) encDist
  unfold admissible
  refine mapIdxWithInput (by fun_prop) ?_
  refine mapIdxWithInput (by fun_prop) ?_
  let R := encPair (encPair encIn (encPair (encList encNat) encUnary)) (encPair encNat encUnary)
  have hdu : ComputableInPolyTime
      (fun r : ((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) ×
          (List ℕ × ℕ)) × (ℕ × ℕ) => r.1.1.2.getD r.1.2.2 none) R (encOption encIntBin) :=
    listGetDWithInput (by fun_prop) (by fun_prop) none
  have hres_elim : ComputableInPolyTime
      (fun r : ((((List (List ℕ) × List (List ℕ)) × List (List ℕ)) × List (Option ℤ)) ×
          (List ℕ × ℕ)) × (ℕ × ℕ) =>
        (r.1.1.2.getD r.1.2.2 none).elim 0 fun du =>
          (r.1.1.2.getD r.2.2 none).elim 0 fun dw =>
            if dw = du + resCost r.1.1.1.1.1 r.1.1.1.1.2 r.1.2.2 r.2.2 then r.2.1 else 0)
      R encNat :=
    optionElimWithInput (encA := R) (encB := encIntBin) (encC := encNat)
      hdu (const 0) computableInPolyTime_admissible_outer
  exact hres_elim.of_enc_eq fun r => congrArg encNat (by
    cases r.1.1.2.getD r.1.2.2 none <;> cases r.1.1.2.getD r.2.2 none <;> rfl)

/-- `MaxFlow.costPhase` runs in polynomial time. -/
theorem computableInPolyTime_costPhase :
    ComputableInPolyTime
      (fun p : (((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × List (List ℕ) =>
        costPhase p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        encNat) encNat) (encList (encList encNat))) (encList (encList encNat)) := by
  let encIn := encPair (encPair (encPair (encPair encM encM) encNat) encNat) encM
  have hdistArg : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × List (List ℕ) =>
        (((p.1.1.1.1, p.1.1.1.2), p.2), p.1.1.2))
      encIn (encPair (encPair (encPair encM encM) encM) encNat) := by fun_prop
  have hdist : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × List (List ℕ) =>
        distances p.1.1.1.1 p.1.1.1.2 p.2 p.1.1.2) encIn encDist := by
    simpa only [Function.comp_def] using computableInPolyTime_distances.comp hdistArg
  have hadmArg : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × List (List ℕ) =>
        (((p.1.1.1.1, p.1.1.1.2), p.2), distances p.1.1.1.1 p.1.1.1.2 p.2 p.1.1.2))
      encIn (encPair (encPair (encPair encM encM) encM) encDist) :=
    ((by fun_prop : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × List (List ℕ) =>
        ((p.1.1.1.1, p.1.1.1.2), p.2)) encIn (encPair (encPair encM encM) encM)).prod hdist)
  have hA : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × List (List ℕ) =>
        admissible p.1.1.1.1 p.1.1.1.2 p.2 (distances p.1.1.1.1 p.1.1.1.2 p.2 p.1.1.2))
      encIn encM := by
    simpa only [Function.comp_def] using computableInPolyTime_admissible.comp hadmArg
  have hA' : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × List (List ℕ) =>
        maxFlowResidual
          (admissible p.1.1.1.1 p.1.1.1.2 p.2 (distances p.1.1.1.1 p.1.1.1.2 p.2 p.1.1.2))
          p.1.1.2 p.1.2) encIn encM := by
    simpa only [Function.comp_def] using
      computableInPolyTime_maxFlowResidual.comp ((hA.prod (by fun_prop)).prod (by fun_prop))
  have hAA' : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × List (List ℕ) =>
        let A := admissible p.1.1.1.1 p.1.1.1.2 p.2 (distances p.1.1.1.1 p.1.1.1.2 p.2 p.1.1.2)
        A.zip (maxFlowResidual A p.1.1.2 p.1.2))
      encIn (encList (encPair (encList encNat) (encList encNat))) := by
    simpa only [Function.comp_def] using (zip (encList encNat) (encList encNat)).comp (hA.prod hA')
  unfold costPhase
  refine zipWithWithInput (by fun_prop) hAA' ?_
  have hzipRow : ComputableInPolyTime
      (fun q : ((((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × List (List ℕ)) ×
          (List ℕ × (List ℕ × List ℕ)) => q.2.2.1.zip q.2.2.2)
      (encPair encIn (encPair (encList encNat) (encPair (encList encNat) (encList encNat))))
      (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using (zip encNat encNat).comp (by fun_prop)
  refine zipWithWithInput (by fun_prop) hzipRow ?_
  exact binary_add' (binary_sub' (by fun_prop) (by fun_prop)) (by fun_prop)

private theorem admissible_shape (cap cost res : List (List ℕ)) (d : List (Option ℤ)) :
    (admissible cap cost res d).map List.length = res.map List.length := by
  unfold admissible
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem entry_admissible_le (cap cost res : List (List ℕ)) (d : List (Option ℤ)) (u w : ℕ) :
    entry (admissible cap cost res d) u w ≤ entry res u w := by
  by_cases hu : u < res.length
  · by_cases hw : w < res[u].length
    · have hu' : u < (admissible cap cost res d).length := by
        simp only [admissible, List.length_mapIdx]; exact hu
      have hw' : w < (admissible cap cost res d)[u].length := by
        simp only [admissible, List.getElem_mapIdx, List.length_mapIdx]; exact hw
      rw [entry_eq_getElem _ hu' hw', entry_eq_getElem res hu hw]
      simp only [admissible, List.getElem_mapIdx]
      split
      · split_ifs <;> omega
      · exact Nat.zero_le _
    · rw [entry_eq_zero_of_not_bounds]
      · exact Nat.zero_le _
      · intro ⟨_, h⟩
        have hu' : u < (admissible cap cost res d).length := by
          simp only [admissible, List.length_mapIdx]; exact hu
        rw [List.getD_eq_getElem _ _ hu'] at h
        simp only [admissible, List.getElem_mapIdx, List.length_mapIdx] at h
        exact hw h
  · rw [entry_eq_zero_of_not_bounds]
    · exact Nat.zero_le _
    · intro ⟨h, _⟩
      simp only [admissible, List.length_mapIdx] at h
      exact hu h

private theorem costPhase_shape (cap cost : List (List ℕ)) (s t : ℕ) (res : List (List ℕ)) :
    (costPhase cap cost s t res).map List.length = res.map List.length := by
  dsimp only [costPhase]
  have hA : (admissible cap cost res (distances cap cost res s)).map List.length =
      res.map List.length := admissible_shape cap cost res _
  have hA' : (maxFlowResidual (admissible cap cost res (distances cap cost res s)) s t).map
      List.length = res.map List.length := (maxFlowResidual_shape _ s t).trans hA
  have hAlen : (admissible cap cost res (distances cap cost res s)).length = res.length := by
    simpa only [List.length_map] using congrArg List.length hA
  have hA'len : (maxFlowResidual (admissible cap cost res (distances cap cost res s)) s t).length =
      res.length := by
    simpa only [List.length_map] using congrArg List.length hA'
  apply List.ext_getElem
  · simp [hAlen, hA'len]
  · intro i h1 h2
    simp only [List.length_map, List.length_zipWith, List.length_zip, hAlen, hA'len,
      min_self] at h1 h2
    have hAi : (admissible cap cost res (distances cap cost res s))[i].length = res[i].length := by
      have := congrArg (fun l => l[i]?) hA
      simpa only [List.getElem?_map, List.getElem?_eq_getElem (hAlen.symm ▸ h2),
        List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] using this
    have hA'i : (maxFlowResidual (admissible cap cost res (distances cap cost res s)) s t)[i].length
        = res[i].length := by
      have := congrArg (fun l => l[i]?) hA'
      simpa only [List.getElem?_map, List.getElem?_eq_getElem (hA'len.symm ▸ h2),
        List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] using this
    simp [hAi, hA'i]

private theorem entry_costPhase (cap cost : List (List ℕ)) (s t : ℕ) (res : List (List ℕ))
    (u w : ℕ) :
    let A := admissible cap cost res (distances cap cost res s)
    let A' := maxFlowResidual A s t
    entry (costPhase cap cost s t res) u w = entry res u w - entry A u w + entry A' u w := by
  intro A A'
  have hA : A.map List.length = res.map List.length := admissible_shape cap cost res _
  have hA' : A'.map List.length = res.map List.length := (maxFlowResidual_shape A s t).trans hA
  have hcp : (costPhase cap cost s t res).map List.length = res.map List.length :=
    costPhase_shape cap cost s t res
  have hAlen : A.length = res.length := by
    simpa only [List.length_map] using congrArg List.length hA
  have hA'len : A'.length = res.length := by
    simpa only [List.length_map] using congrArg List.length hA'
  have hcplen : (costPhase cap cost s t res).length = res.length := by
    simpa only [List.length_map] using congrArg List.length hcp
  by_cases hu : u < res.length
  · have hAu : A[u].length = res[u].length := by
      have := congrArg (fun l => l[u]?) hA
      simpa only [List.getElem?_map, List.getElem?_eq_getElem (hAlen.symm ▸ hu),
        List.getElem?_eq_getElem hu, Option.map_some, Option.some.injEq] using this
    have hA'u : A'[u].length = res[u].length := by
      have := congrArg (fun l => l[u]?) hA'
      simpa only [List.getElem?_map, List.getElem?_eq_getElem (hA'len.symm ▸ hu),
        List.getElem?_eq_getElem hu, Option.map_some, Option.some.injEq] using this
    have hcpu : (costPhase cap cost s t res)[u].length = res[u].length := by
      have := congrArg (fun l => l[u]?) hcp
      simpa only [List.getElem?_map, List.getElem?_eq_getElem (hcplen.symm ▸ hu),
        List.getElem?_eq_getElem hu, Option.map_some, Option.some.injEq] using this
    by_cases hw : w < res[u].length
    · rw [entry_eq_getElem _ (hcplen ▸ hu) (hcpu ▸ hw), entry_eq_getElem res hu hw,
        entry_eq_getElem A (hAlen ▸ hu) (hAu ▸ hw), entry_eq_getElem A' (hA'len ▸ hu) (hA'u ▸ hw)]
      simp [costPhase, A, A']
    · have h0 : ∀ m : List (List ℕ), m.length = res.length →
          (∀ h : u < m.length, m[u].length = res[u].length) → entry m u w = 0 := by
        intro m hml hmu
        apply entry_eq_zero_of_not_bounds
        intro ⟨hm1, hm2⟩
        rw [List.getD_eq_getElem _ _ hm1, hmu hm1] at hm2
        exact hw hm2
      rw [h0 _ hcplen (fun _ => hcpu), h0 _ rfl (fun _ => rfl),
        h0 _ hAlen (fun _ => hAu), h0 _ hA'len (fun _ => hA'u)]
  · have h0 : ∀ m : List (List ℕ), m.length = res.length → entry m u w = 0 := fun m hml =>
      entry_eq_zero_of_not_bounds m u w fun ⟨h, _⟩ => hu (hml ▸ h)
    rw [h0 _ hcplen, h0 _ rfl, h0 _ hAlen, h0 _ hA'len]

private theorem costPhase_entry_add_le (cap cost : List (List ℕ)) (s t : ℕ) (res : List (List ℕ))
    (u w : ℕ) :
    entry (costPhase cap cost s t res) u w + entry (costPhase cap cost s t res) w u ≤
      entry res u w + entry res w u := by
  have h1 := entry_costPhase cap cost s t res u w
  have h2 := entry_costPhase cap cost s t res w u
  dsimp only at h1 h2
  have hle1 : entry (admissible cap cost res (distances cap cost res s)) u w ≤ entry res u w :=
    entry_admissible_le cap cost res _ u w
  have hle2 : entry (admissible cap cost res (distances cap cost res s)) w u ≤ entry res w u :=
    entry_admissible_le cap cost res _ w u
  have hmf : entry (maxFlowResidual (admissible cap cost res (distances cap cost res s)) s t) u w +
      entry (maxFlowResidual (admissible cap cost res (distances cap cost res s)) s t) w u ≤
      entry (admissible cap cost res (distances cap cost res s)) u w +
        entry (admissible cap cost res (distances cap cost res s)) w u :=
    maxFlowResidual_entry_add_le _ s t u w
  omega

private theorem iterate_costPhase_shape (cap cost : List (List ℕ)) (s t k : ℕ) :
    ((costPhase cap cost s t)^[k] cap).map List.length = cap.map List.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', costPhase_shape, ih]

private theorem iterate_costPhase_entry_add_le (cap cost : List (List ℕ)) (s t k u w : ℕ) :
    entry ((costPhase cap cost s t)^[k] cap) u w + entry ((costPhase cap cost s t)^[k] cap) w u ≤
      entry cap u w + entry cap w u := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (costPhase_entry_add_le cap cost s t _ u w).trans ih

/-- `MaxFlow.minCostFlowResidual` runs in polynomial time with binary capacities/costs/endpoints
and unary cost bound `C`. -/
theorem computableInPolyTime_minCostFlowResidual :
    ComputableInPolyTime
      (fun p : (((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × ℕ =>
        minCostFlowResidual p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        encNat) encNat) encUnary) (encList (encList encNat)) := by
  let encIn := encPair (encPair (encPair (encPair encM encM) encNat) encNat) encUnary
  have hcount : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ) × ℕ =>
        p.1.1.1.1.length * (p.2 + 1) + 1) encIn encUnary :=
    unary_add' (unary_mul' (by fun_prop) (unary_add' (by fun_prop) (const 1))) (const 1)
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => (encIn p).length * (2 * ((encIn p).length * (2 * (encIn p).length + 3)) + 1)) :=
    PolyBounded.of_forall_le 11 3 fun p => matrix_bound_le_cube 2 3 (encIn p).length
  unfold minCostFlowResidual
  refine iterateWith_quad (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    hcount (by fun_prop) computableInPolyTime_costPhase hB fun p i _ => ?_
  have hcapL : (encM p.1.1.1.1).length ≤ (encIn p).length :=
    (((length_le_encPair_left encM encM p.1.1.1).trans
      (length_le_encPair_left _ encNat p.1.1)).trans
      (length_le_encPair_left _ encNat p.1)).trans (length_le_encPair_left _ encUnary p)
  exact (length_encMatrix_of_antiparallel_bound
    (iterate_costPhase_shape p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 i)
    (iterate_costPhase_entry_add_le p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 i)).trans
    (matrix_bound_mono (a := 2) (b := 3) hcapL)

end Papers.arxiv_2608_30945.PolyTime

end
