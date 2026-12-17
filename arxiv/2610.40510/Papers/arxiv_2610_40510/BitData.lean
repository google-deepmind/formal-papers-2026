module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.List.EraseDupsBy

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime
import PaperLib.Computability.Complexity.RatCountingTuring

/-!
# Binary arithmetic and bounded graph enumeration for Lemma 5.9

Graphs are input as row-major adjacency matrices. The small vertex sets are represented by
increasing lists of indices. At each step we extend a rooted connected set by a neighbour and
remove duplicates. The cap `K` bounds all enumeration lengths even on malformed inputs.
-/

public section

namespace Papers.arxiv_2610_40510.BitCounting
open Turing.MultiTapeTM

/-- Recover the order of a graph from the length of its square adjacency matrix. -/
@[expose] def gOrder (A : List Bool) : ℕ := A.length.sqrt

/-- Read one adjacency bit, returning false outside the matrix. -/
@[expose] def gAdj (A : List Bool) (u v : ℕ) : Bool := A.getD (u * gOrder A + v) false

/-- Digit at position `i` of `a` in base `B`, starting with the least significant digit. -/
@[expose] def digit (B i a : ℕ) : ℕ := a / B ^ i % B

/-- Insert a vertex and list the resulting subset of the first `n` vertices in order. -/
@[expose] def gInsert (n v : ℕ) (S : List ℕ) : List ℕ :=
  (List.range n).filter fun u => decide (u = v) || decide (u ∈ S)

/-- Grow each set by one adjacent vertex and keep at most `K` distinct results. -/
@[expose] def gExtend (A : List Bool) (K : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  (((L.flatMap fun S => S.flatMap fun u =>
    ((List.range (gOrder A)).filter fun v => gAdj A u v && !decide (v ∈ S)).map
      fun v => gInsert (gOrder A) v S).eraseDupsBy fun a b => decide (a = b))).take K

/-- Enumerate rooted connected sets by performing `r` extensions from a singleton. -/
@[expose] def gRoot (A : List Bool) (K v r : ℕ) : List (List ℕ) :=
  (gExtend A K)^[r] [[v]]

/-- Select the subset whose indicator is the binary mask `M` in the order of `S`. -/
@[expose] def gSub (S : List ℕ) (M : ℕ) : List ℕ :=
  S.filter fun u => digit 2 (S.idxOf u) M == 1

/-- Ordered pairs of vertices in the given list, including diagonal pairs. -/
@[expose] def gPairs (T : List ℕ) : List (ℕ × ℕ) :=
  T.flatMap fun i => T.map fun j => (i, j)

/-- Count monochromatic edges once each for the base-`q` coloring encoded by `c`. -/
@[expose] def gMono (A : List Bool) (T : List ℕ) (q c : ℕ) : ℕ :=
  (gPairs T).countP fun e =>
    decide (e.1 < e.2) && gAdj A e.1 e.2 &&
      digit q (T.idxOf e.1) c == digit q (T.idxOf e.2) c

/-- Check that no two vertices of the chosen set are adjacent. -/
@[expose] def gIndependent (A : List Bool) (T : List ℕ) : Bool :=
  (gPairs T).all fun e => !gAdj A e.1 e.2

/-- Count independent sets by size through degree `m`, inspecting at most `K` masks. -/
@[expose] def hcList (A : List Bool) (T : List ℕ) (m K : ℕ) : List ℤ :=
  (List.range (m + 1)).map fun k =>
    (((List.range (min K (2 ^ T.length))).countP fun c =>
      gIndependent A (gSub T c) && (gSub T c).length == k : ℕ) : ℤ)

/-- Compute shifted Potts coefficients through degree `m` from at most `K` colorings. -/
@[expose] def pottsList (q : ℕ) (A : List Bool) (T : List ℕ) (m K : ℕ) : List ℤ :=
  (List.range (m + 1)).map fun k =>
    ((List.range (min K (q ^ T.length))).map fun c =>
      (-1 : ℤ) ^ k * ((gMono A T q c).choose k : ℤ)).sum

/-- Convolve two integer coefficient lists through degree `m`. -/
@[expose] def polyMulTrunc (m : ℕ) (a s : List ℤ) : List ℤ :=
  (List.range (m + 1)).map fun k =>
    ((List.range (k + 1)).map fun i => a.getD i 0 * s.getD (k - i) 0).sum

/-- The coefficient list of the polynomial one, padded through degree `m`. -/
@[expose] def polyOne (m : ℕ) : List ℤ := (List.range (m + 1)).map fun k => if k = 0 then 1 else 0

/-- Raise a polynomial to a natural power, discarding terms above degree `m` at each step. -/
@[expose] def polyPow (m : ℕ) (a : List ℤ) (r : ℕ) : List ℤ := (polyMulTrunc m a)^[r] (polyOne m)

/-- Coefficient of degree `k` in the Mercator series with nonconstant coefficients
scaled by the common denominator `D`. -/
@[expose] def logCoeffList (m : ℕ) (b : List ℤ) (D k : ℕ) : ℚ :=
  List.sum ((List.range k).map fun r =>
    (-1 : ℚ) ^ r / (((r + 1 : ℕ) : ℚ) * (D : ℚ) ^ (r + 1)) *
      (((polyPow m (0 :: b.tail) (r + 1)).getD k 0 : ℤ) : ℚ))

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem pt_gOrder {A : γ → List Bool} (hA : ComputableInPolyTime A enc encBits) :
    ComputableInPolyTime (fun x => gOrder (A x)) enc encUnary := by
  unfold gOrder
  fun_prop

@[fun_prop]
theorem pt_gAdj {A : γ → List Bool} {u v : γ → ℕ} (hA : ComputableInPolyTime A enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => gAdj (A x) (u x) (v x)) enc encBool := by
  unfold gAdj
  fun_prop

theorem pt_digit_binary (B : ℕ) {i a : γ → ℕ} (hi : ComputableInPolyTime i enc encUnary)
    (ha : ComputableInPolyTime a enc encNat) :
    ComputableInPolyTime (fun x => digit B (i x) (a x)) enc encNat := by
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_div' ha (ComputableInPolyTime.binary_pow'
      (ComputableInPolyTime.const B) hi)) (ComputableInPolyTime.const B)

@[fun_prop]
theorem pt_digit {B : ℕ} (hB : 0 < B) {i a : γ → ℕ} (hi : ComputableInPolyTime i enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => digit B (i x) (a x)) enc encUnary := by
  have h := ComputableInPolyTime.binary_min_unary' (input := enc)
    (left := fun _ => B) (ComputableInPolyTime.const B)
    (pt_digit_binary B hi (ComputableInPolyTime.unary_to_binary.comp ha))
  refine h.of_enc_eq fun x => congrArg encUnary ?_
  exact (min_eq_right (Nat.mod_lt _ hB).le).symm


open ComputableInPolyTime

@[fun_prop]
theorem pt_two_digit {i a : γ → ℕ} (hi : ComputableInPolyTime i enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => digit 2 (i x) (a x)) enc encUnary :=
  pt_digit (by decide) hi ha

@[fun_prop]
theorem pt_gInsert {n v : γ → ℕ} {S : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hv : ComputableInPolyTime v enc encUnary)
    (hS : ComputableInPolyTime S enc (encList encUnary)) :
    ComputableInPolyTime (fun x => gInsert (n x) (v x) (S x)) enc (encList encUnary) := by
  unfold gInsert
  fun_prop

@[fun_prop]
theorem pt_gExtend {A : γ → List Bool} {K : γ → ℕ} {L : γ → List (List ℕ)}
    (hA : ComputableInPolyTime A enc encBits) (hK : ComputableInPolyTime K enc encUnary)
    (hL : ComputableInPolyTime L enc (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => gExtend (A x) (K x) (L x))
      enc (encList (encList encUnary)) := by
  unfold gExtend
  refine listTakeWithInput (eraseDupsByWithInput ?_ ?_) hK
  · fun_prop
  · exact decide_eq' (fst _ _).snd' (snd _ _)

@[fun_prop]
theorem pt_gPairs {T : γ → List ℕ} (hT : ComputableInPolyTime T enc (encList encUnary)) :
    ComputableInPolyTime (fun x => gPairs (T x)) enc (encList (encPair encUnary encUnary)) := by
  unfold gPairs
  fun_prop

@[fun_prop]
theorem pt_gIndependent {A : γ → List Bool} {T : γ → List ℕ}
    (hA : ComputableInPolyTime A enc encBits) (hT : ComputableInPolyTime T enc (encList encUnary)) :
    ComputableInPolyTime (fun x => gIndependent (A x) (T x)) enc encBool := by
  unfold gIndependent
  fun_prop


@[fun_prop]
theorem pt_gMono {A : γ → List Bool} {T : γ → List ℕ} {q : ℕ} (hq : 0 < q) {c : γ → ℕ}
    (hA : ComputableInPolyTime A enc encBits) (hT : ComputableInPolyTime T enc (encList encUnary))
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => gMono (A x) (T x) q (c x)) enc encUnary := by
  unfold gMono
  fun_prop

@[fun_prop]
theorem pt_gSub {S : γ → List ℕ} {M : γ → ℕ} (hS : ComputableInPolyTime S enc (encList encUnary))
    (hM : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime (fun x => gSub (S x) (M x)) enc (encList encUnary) := by
  unfold gSub
  fun_prop


@[fun_prop]
theorem pt_rat_sum {L : γ → List ℚ} (hL : ComputableInPolyTime L enc (encList encRat)) :
    ComputableInPolyTime (fun x => (L x).sum) enc encRat := by
  simpa only [Function.comp_def, PaperLib.Computability.ratListSum_eq_sum] using
    PaperLib.Computability.computableInPolyTime_ratListSum.comp hL

@[fun_prop]
theorem pt_min_pow {K i : γ → ℕ} (B : ℕ)
    (hK : ComputableInPolyTime K enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => min (K x) (B ^ i x)) enc encUnary :=
  binary_min_unary' hK (binary_pow' (ComputableInPolyTime.const B) hi)

@[fun_prop]
theorem pt_hcList {A : γ → List Bool} {T : γ → List ℕ} {m K : γ → ℕ}
    (hA : ComputableInPolyTime A enc encBits) (hT : ComputableInPolyTime T enc (encList encUnary))
    (hm : ComputableInPolyTime m enc encUnary) (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime (fun x => hcList (A x) (T x) (m x) (K x)) enc (encList encIntBin) := by
  unfold hcList
  refine mapWithInput (by fun_prop) (intBin_natCast_unary.comp ?_)
  fun_prop

@[fun_prop]
theorem pt_pottsList {A : γ → List Bool} {T : γ → List ℕ} {m K : γ → ℕ} {q : ℕ} (hq : 0 < q)
    (hA : ComputableInPolyTime A enc encBits) (hT : ComputableInPolyTime T enc (encList encUnary))
    (hm : ComputableInPolyTime m enc encUnary) (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime (fun x => pottsList q (A x) (T x) (m x) (K x))
      enc (encList encIntBin) := by
  unfold pottsList
  fun_prop

@[fun_prop]
theorem pt_polyMulTrunc {m : γ → ℕ} {a s : γ → List ℤ}
    (hm : ComputableInPolyTime m enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encIntBin))
    (hs : ComputableInPolyTime s enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => polyMulTrunc (m x) (a x) (s x)) enc (encList encIntBin) := by
  unfold polyMulTrunc
  fun_prop

@[fun_prop]
theorem pt_polyOne {m : γ → ℕ} (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => polyOne (m x)) enc (encList encIntBin) := by
  unfold polyOne
  fun_prop

private lemma length_gExtend (A : List Bool) (K : ℕ) (L : List (List ℕ)) :
    (encList (encList encUnary) (gExtend A K L)).length ≤
      K * (2 * (gOrder A * (2 * gOrder A + 1)) + 1) := by
  have hlen : (gExtend A K L).length ≤ K := by
    rw [gExtend, List.length_take]
    exact min_le_left _ _
  refine (length_encList_le _ _ (b := gOrder A * (2 * gOrder A + 1)) ?_).trans
    (Nat.mul_le_mul_right _ hlen)
  intro S hS
  have h := List.mem_eraseDupsBy_eq.mp (List.mem_of_mem_take hS)
  obtain ⟨T, _, u, _, v, _, rfl⟩ := by
    simpa only [List.mem_flatMap, List.mem_map] using h
  unfold gInsert
  refine (length_encList_le _ _ (b := gOrder A) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro x hx
    simpa [encUnary_apply] using (List.mem_range.mp (List.mem_filter.mp hx).1).le
  · simpa using List.length_filter_le (fun x => decide (x = v) || decide (x ∈ T))
      (List.range (gOrder A))

@[fun_prop]
theorem pt_gRoot {A : γ → List Bool} {K v r : γ → ℕ}
    (hA : ComputableInPolyTime A enc encBits) (hK : ComputableInPolyTime K enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => gRoot (A x) (K x) (v x) (r x))
      enc (encList (encList encUnary)) := by
  have hi : ComputableInPolyTime (fun x => [[v x]]) enc (encList (encList encUnary)) := by fun_prop
  have hb : ComputableInPolyTime (fun x => K x * (2 * (gOrder (A x) * (2 * gOrder (A x) + 1)) + 1))
      enc encUnary := by fun_prop
  refine iterateWith (step := fun p => gExtend p.1 p.2) (hA.prod hK) hr hi (by fun_prop)
    (hi.polyBounded_length.add hb.polyBounded) ?_
  intro x i _
  cases i with
  | zero => exact Nat.le_add_right _ _
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact (length_gExtend _ _ _).trans (Nat.le_add_left _ _)

private lemma int_getD_size {a : List ℤ} {B : ℕ} (ha : ∀ z ∈ a, z.natAbs.size ≤ B) (i : ℕ) :
    (a.getD i 0).natAbs.size ≤ B := by
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact ha _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    exact Nat.zero_le _

/-- The bit length of each coefficient grows by at most the bit length of a coefficient of
the fixed multiplier plus the cost of summing at most `m + 1` products, at every iteration. -/
private lemma polyPow_size (m : ℕ) (a : List ℤ) (i : ℕ) :
    ∀ z ∈ polyPow m a i,
      z.natAbs.size ≤ 1 + i * ((encList encIntBin a).length + (m + 1)) := by
  induction i with
  | zero =>
    intro z hz
    simp only [polyPow, Function.iterate_zero_apply, polyOne, List.mem_map] at hz
    obtain ⟨k, _, rfl⟩ := hz
    split <;> simp
  | succ i ih =>
    intro z hz
    rw [polyPow, Function.iterate_succ_apply', polyMulTrunc] at hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
    have hk1 := List.mem_range.mp hk
    let N := (encList encIntBin a).length
    have ha : ∀ z ∈ a, z.natAbs.size ≤ N := by
      intro z hz
      have hl : (encIntBin z).length ≤ N :=
        SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin) a z hz
      rw [length_encIntBin] at hl
      exact (Nat.le_succ _).trans hl
    refine (Int.size_natAbs_sum_le (b := N + (1 + i * (N + (m + 1)))) ?_).trans ?_
    · intro w hw
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
      exact (Int.size_natAbs_mul_le _ _).trans
        (Nat.add_le_add (int_getD_size ha j) (int_getD_size ih (k - j)))
    · rw [List.length_map, List.length_range, Nat.succ_mul]
      dsimp only [N]
      have := Nat.size_le_self (k + 1)
      omega

private lemma enc_polyPow_le (m : ℕ) (a : List ℤ) {i r : ℕ} (hi : i ≤ r) :
    (encList encIntBin (polyPow m a i)).length ≤
      (m + 1) * (2 * ((1 + r * ((encList encIntBin a).length + (m + 1))) + 1) + 1) := by
  have hl : (polyPow m a i).length = m + 1 := by
    cases i with
    | zero => simp [polyPow, polyOne]
    | succ i => simp [polyPow, Function.iterate_succ_apply', polyMulTrunc]
  refine (length_encList_le _ _ (b := 1 + r * ((encList encIntBin a).length + (m + 1)) + 1)
    ?_).trans (le_of_eq (congrArg (· * _) hl))
  intro z hz
  rw [length_encIntBin]
  exact Nat.add_le_add_right ((polyPow_size m a i z hz).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)) _

@[fun_prop]
theorem pt_polyPow {m r : γ → ℕ} {a : γ → List ℤ}
    (hm : ComputableInPolyTime m enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encIntBin))
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => polyPow (m x) (a x) (r x)) enc (encList encIntBin) := by
  have hb := hm.polyBounded.add (PolyBounded.const 1)
  have hc := (PolyBounded.const 1).add (hr.polyBounded.mul (ha.polyBounded_length.add hb))
  refine iterateWith (step := fun p => polyMulTrunc p.1 p.2) (hm.prod ha) hr (pt_polyOne hm)
    (by fun_prop)
    (hb.mul (((PolyBounded.const 2).mul (hc.add (PolyBounded.const 1))).add (PolyBounded.const 1)))
    fun x _ hi => enc_polyPow_le _ _ hi

@[fun_prop]
theorem pt_unary_rat {n : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => (n x : ℚ)) enc encRat :=
  rat_natCast.comp (unary_to_binary.comp hn)

@[fun_prop]
theorem pt_logCoeffList {m D k : γ → ℕ} {b : γ → List ℤ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime b enc (encList encIntBin)) (hD : ComputableInPolyTime D enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => logCoeffList (m x) (b x) (D x) (k x)) enc encRat := by
  unfold logCoeffList
  fun_prop

end PolyTime

end Papers.arxiv_2610_40510.BitCounting
