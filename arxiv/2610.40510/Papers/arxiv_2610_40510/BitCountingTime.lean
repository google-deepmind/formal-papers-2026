module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitPlan
public import Papers.arxiv_2610_40510.BitTaylorTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.PolyTime

/-!
# Bit complexity of the counting algorithms

The input contains the adjacency matrix, the model parameter and the requested accuracy
in binary. The machine computes the precision `⌈1 / ε⌉₊` and writes it in unary internally.
Time and space are polynomial in the bit length of the input plus that precision. The
output is a signed binary rational in lowest terms.

The scale and the integer vector representing the conformal polynomial are fixed finite
constants of the algorithm. No real parameter is supplied to the machine.
When the graph order is at most the Taylor order, direct summation fits in the
same polynomial budget and avoids constructing the interpolation polynomial.
-/

public section

namespace Papers.arxiv_2610_40510

open Turing.MultiTapeTM

namespace BitCounting

/-- The external input consists entirely of binary data. -/
@[expose] def encInstance : List Bool × ℚ × ℚ ↪ List Bool :=
  encPair encBits (encPair encRat encRat)

lemma instance_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (z ε : ℚ) :
    (encInstance (matrixBits G, z, ε)).length = 2 * (n * n) + 1 +
      (2 * (encRat z).length + 1 + (encRat ε).length) := by
  simp only [encInstance, length_encPair, encBits_apply, matrixBits_length]

/-- Bit length of the input to the logarithm, with a fixed multiplier determined by the sleeve. -/
@[expose] def degree (L N R : ℕ) : ℕ := L * ((N + 1) * R).size + 2

/-- Truncated exponential before the last `m` squarings. -/
@[expose] def expStart (m : ℕ) (x : ℚ) : ℚ :=
  ((List.range (2 * m + 4 + 1)).map fun j : ℕ =>
    (x / 2 ^ m) ^ j / (j.factorial : ℚ)).sum

/-- The common base used in both the rounded and the exact-power algorithms. -/
@[expose] def estimateBase (p : Plan) (m : ℕ) (z : ℚ) (a : List ℚ) : ℚ :=
  if m = 0 then 1 else
    let scaled := (List.range (m + 1)).map fun j : ℕ => z ^ j * a.getD j 0
    let logEstimate := ((List.range m).map fun k =>
      composeCoeff m scaled p.numerators p.denominator (k + 1)).sum
    expStart m logEstimate

/-- Exact powering for the FPTAS. Here `2^m` itself is polynomial in the allowed budget. -/
@[expose] def estimate (p : Plan) (m : ℕ) (z : ℚ) (a : List ℚ) : ℚ :=
  estimateBase p m z a ^ (2 ^ m : ℕ)

/-- Hardcore approximation at integer precision `R` and reciprocal-width bound `k`. -/
@[expose] def hcAtPrecision (d k : ℕ) (A : List Bool) (α : ℚ) (R : ℕ) : ℚ :=
  let n := gOrder A
  let m := degree (degreeFactor k) (d * n + 1) R
  if n ≤ m then
    hcDirect A (α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d) (2 ^ min m n)
  else
    let a := hcCoeffs d A m (budget d 2 m)
    ((1 - 2 * α) ^ (d * n))⁻¹ * estimate (makePlan k) m α a

/-- Potts approximation at integer precision `R` and reciprocal-width bound `k`.
The endpoint `β = 1` needs neither enumeration nor interpolation. -/
@[expose] def pottsAtPrecision (d q k : ℕ) (A : List Bool) (β : ℚ) (R : ℕ) : ℚ :=
  let n := gOrder A
  if β = 1 then (q : ℚ) ^ n else
    let m := degree (degreeFactor k) (d * n + 1) R
    if n ≤ m then pottsDirect q A β (q ^ min m n) else
      let a := pottsCoeffs q A m (budget d q m)
      (q : ℚ) ^ n * estimate (makePlan k) m (1 - β) a

end BitCounting

open BitCounting

/-- The deterministic rational algorithm for Corollary 1.3. -/
@[expose] def hardcoreCountAlg (d k : ℕ) (A : List Bool) (α ε : ℚ) : ℚ :=
  hcAtPrecision d k A α (precision ε)

/-- The deterministic rational algorithm for Corollaries 1.5 and 1.7, including `β = 0`. -/
@[expose] def pottsCountAlg (d q k : ℕ) (A : List Bool) (β ε : ℚ) : ℚ :=
  pottsAtPrecision d q k A β (precision ε)

/-- The multi-tape Turing-machine condition used in the approximate counting corollaries. -/
@[expose] def FPTASTime (f : List Bool → ℚ → ℚ → ℚ) : Prop :=
  PolyTimeIn (fun x : List Bool × ℚ × ℚ => f x.1 x.2.1 x.2.2) encInstance encRat
    (fun x => (encInstance x).length + precision x.2.2)

namespace BitCounting

open ComputableInPolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-- Computing the reciprocal accuracy in binary takes polynomial time. -/
theorem pt_precision_binary : ComputableInPolyTime precision encRat encNat := by
  have h : ComputableInPolyTime (fun ε : ℚ => (-(-(1 / ε)).floor).toNat) encRat encNat := by
    fun_prop
  exact h.of_enc_eq fun _ => rfl

lemma two_pow_size_le (n : ℕ) : 2 ^ n.size ≤ 2 * n + 1 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [Nat.size_eq_log_two_add_one hn, pow_succ']
  exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn)).trans (Nat.le_succ _)

/-- Producing the *value* of an exponential in unary is polynomial for these exponents. -/
theorem pt_pow_size (B : ℕ) {u : γ → ℕ} (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => B ^ (u x).size) enc encUnary := by
  have hs := binary_size.comp (unary_to_binary.comp hu)
  have hb : ComputableInPolyTime (fun x => (2 * u x + 1) ^ B) enc encUnary :=
    (unary_pow B).comp (by fun_prop)
  have h := binary_min_unary' hb (binary_pow' (ComputableInPolyTime.const B) hs)
  refine h.of_enc_eq fun x => congrArg encUnary (min_eq_right ?_).symm
  change B ^ (u x).size ≤ (2 * u x + 1) ^ B
  calc
    _ ≤ (2 ^ B) ^ (u x).size := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = (2 ^ (u x).size) ^ B := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (two_pow_size_le _) _

@[fun_prop]
theorem pt_degree (L : ℕ) {N R : γ → ℕ} (hN : ComputableInPolyTime N enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) :
    ComputableInPolyTime (fun x => degree L (N x) (R x)) enc encUnary := by
  have hu : ComputableInPolyTime (fun x => (N x + 1) * R x) enc encUnary := by fun_prop
  exact unary_add' (unary_mul' (ComputableInPolyTime.const L)
    (binary_size.comp (unary_to_binary.comp hu))) (ComputableInPolyTime.const 2)

theorem pt_pow_degree (L B : ℕ) {N R : γ → ℕ} (hN : ComputableInPolyTime N enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) :
    ComputableInPolyTime (fun x => B ^ degree L (N x) (R x)) enc encUnary := by
  have hu : ComputableInPolyTime (fun x => (N x + 1) * R x) enc encUnary := by fun_prop
  have h := unary_mul' (pt_pow_size (B ^ L) hu) (ComputableInPolyTime.const (B ^ 2))
  exact h.of_enc_eq fun x => congrArg encUnary (by rw [degree, pow_add, pow_mul])

theorem pt_budget (d q L : ℕ) {N R : γ → ℕ} (hN : ComputableInPolyTime N enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) :
    ComputableInPolyTime (fun x => budget d q (degree L (N x) (R x))) enc encUnary := by
  have h := unary_mul' (ComputableInPolyTime.const 3)
    (pt_pow_degree L ((3 * (d + 1) + q + 2) ^ 2) hN hR)
  exact h.of_enc_eq fun x => congrArg encUnary (by rw [budget, pow_mul])

@[fun_prop]
theorem pt_expStart {m : γ → ℕ} {x : γ → ℚ} (hm : ComputableInPolyTime m enc encUnary)
    (hx : ComputableInPolyTime x enc encRat) :
    ComputableInPolyTime (fun t => expStart (m t) (x t)) enc encRat := by
  unfold expStart
  refine pt_rat_sum (mapWithInput (by fun_prop) ?_)
  refine rat_div' (by fun_prop) ?_
  exact rat_natCast.comp (binary_factorial.comp (snd _ _))

theorem pt_estimateBase (p : Plan) {m : γ → ℕ} {z : γ → ℚ} {a : γ → List ℚ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hz : ComputableInPolyTime z enc encRat)
    (ha : ComputableInPolyTime a enc (encList encRat)) :
    ComputableInPolyTime (fun x => estimateBase p (m x) (z x) (a x)) enc encRat := by
  unfold estimateBase
  fun_prop

theorem pt_estimate (p : Plan) {m : γ → ℕ} {z : γ → ℚ} {a : γ → List ℚ}
    (hm : ComputableInPolyTime m enc encUnary)
    (h2 : ComputableInPolyTime (fun x => 2 ^ m x) enc encUnary)
    (hz : ComputableInPolyTime z enc encRat)
    (ha : ComputableInPolyTime a enc (encList encRat)) :
    ComputableInPolyTime (fun x => estimate p (m x) (z x) (a x)) enc encRat :=
  rat_pow' (pt_estimateBase p hm hz ha) h2

private abbrev Job := (List Bool × ℚ × ℚ) × ℕ

private abbrev encJob := encPair encInstance encUnary

private theorem input_times :
    ComputableInPolyTime (fun x : Job => x.1.1) encJob encBits ∧
    ComputableInPolyTime (fun x : Job => x.1.2.1) encJob encRat ∧
    ComputableInPolyTime (fun x : Job => x.2) encJob encUnary := by
  have h := ComputableInPolyTime.id' (encIn := encPair (encPair encBits
    (encPair encRat encRat)) encUnary)
  exact ⟨h.fst'.fst', h.fst'.snd'.fst', h.snd'⟩

private theorem compute_precision (f : List Bool → ℚ → ℕ → ℚ)
    (h : ComputableInPolyTime (fun x : Job => f x.1.1 x.1.2.1 x.2) encJob encRat) :
    FPTASTime (fun A z ε => f A z (precision ε)) := by
  have hi := ComputableInPolyTime.id' (encIn := encPair encBits (encPair encRat encRat))
  exact with_budget (pt_precision_binary.comp hi.snd'.snd') h

/-- Only enumerate up to `B ^ min m n` possibilities. Its unary length is at most
`B ^ m`, which is polynomial for the Taylor order chosen by the algorithm. -/
theorem pt_direct_bound {B : ℕ} (hB : 0 < B) {m n : γ → ℕ}
    (hm : ComputableInPolyTime (fun x => B ^ m x) enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => B ^ min (m x) (n x)) enc encUnary := by
  have hmono : Monotone (fun i : ℕ => B ^ i) := fun _ _ h => Nat.pow_le_pow_right hB h
  exact (pt_min_pow B hm hn).of_enc_eq fun x =>
    congrArg encUnary hmono.map_min

theorem pt_hcDirect {A : γ → List Bool} {t : γ → ℚ} {K : γ → ℕ}
    (hA : ComputableInPolyTime A enc encBits) (ht : ComputableInPolyTime t enc encRat)
    (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime (fun x => hcDirect (A x) (t x) (K x)) enc encRat := by
  unfold hcDirect
  fun_prop

theorem pt_pottsDirect {q : ℕ} (hq : 0 < q) {A : γ → List Bool} {β : γ → ℚ} {K : γ → ℕ}
    (hA : ComputableInPolyTime A enc encBits) (hβ : ComputableInPolyTime β enc encRat)
    (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime (fun x => pottsDirect q (A x) (β x) (K x)) enc encRat := by
  unfold pottsDirect
  fun_prop

theorem hardcore_time (d k : ℕ) : FPTASTime (hardcoreCountAlg d k) := by
  refine compute_precision (hcAtPrecision d k) ?_
  obtain ⟨hA, hα, hR⟩ := input_times
  have hN : ComputableInPolyTime (fun x : Job => d * gOrder x.1.1 + 1)
      encJob encUnary := by fun_prop
  have hm := pt_degree (degreeFactor k) hN hR
  have h2 := pt_pow_degree (degreeFactor k) 2 hN hR
  have ht : ComputableInPolyTime (fun x : Job =>
      x.1.2.1 * (1 - x.1.2.1) ^ (d - 1) / (1 - 2 * x.1.2.1) ^ d) encJob encRat := by fun_prop
  have he := pt_hcDirect hA ht (pt_direct_bound (by decide : 0 < 2) h2 (pt_gOrder hA))
  have hi := pt_estimate (makePlan k) hm h2 hα
    (pt_hcCoeffs d hA hm (pt_budget d 2 (degreeFactor k) hN hR))
  unfold hcAtPrecision
  dsimp only
  fun_prop

theorem potts_time (d : ℕ) {q : ℕ} (hq : 0 < q) (k : ℕ) :
    FPTASTime (pottsCountAlg d q k) := by
  refine compute_precision (pottsAtPrecision d q k) ?_
  obtain ⟨hA, hβ, hR⟩ := input_times
  have hN : ComputableInPolyTime (fun x : Job => d * gOrder x.1.1 + 1)
      encJob encUnary := by fun_prop
  have hm := pt_degree (degreeFactor k) hN hR
  have he := pt_pottsDirect hq hA hβ (pt_direct_bound hq
    (pt_pow_degree (degreeFactor k) q hN hR) (pt_gOrder hA))
  have hi := pt_estimate (makePlan k) hm (pt_pow_degree (degreeFactor k) 2 hN hR)
    (rat_sub' (ComputableInPolyTime.const 1) hβ)
    (pt_pottsCoeffs hq hA hm (pt_budget d q (degreeFactor k) hN hR))
  unfold pottsAtPrecision
  dsimp only
  fun_prop

end BitCounting
end Papers.arxiv_2610_40510
