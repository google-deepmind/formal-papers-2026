module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2610_40510.BitPatelRegts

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
in binary, plus the unary precision `⌈1 / ε⌉₊`. Thus polynomial time in the input length
has the usual FPTAS meaning. The output is a signed binary rational in lowest terms.

The scale and the integer vector representing the conformal polynomial are fixed finite
constants of the algorithm. No real parameter is supplied to the machine.
-/

public section

namespace Papers.arxiv_2610_40510

open Turing.MultiTapeTM

namespace BitCounting

/-- Finite data for one algorithm. The entries represent a polynomial in ascending powers. -/
structure Plan where
  /-- Multiplier for the binary length used to select the Taylor degree. -/
  factor : ℕ
  /-- Numerators of the coefficients of the change of variable. -/
  numerators : List ℤ
  /-- Common denominator of those coefficients. -/
  denominator : ℕ

/-- Number of unary precision bits. -/
@[expose] def precision (ε : ℚ) : ℕ := ⌈1 / ε⌉₊

/-- Accuracy encoding for a fully polynomial approximation scheme. -/
@[expose] def encAccuracy : ℚ ↪ List Bool :=
  ⟨fun ε => encPair encRat encUnary (ε, precision ε), fun _ _ h =>
    congrArg Prod.fst ((encPair encRat encUnary).injective h)⟩

/-- Encoded instance of the counting problem. -/
@[expose] def encInstance : List Bool × ℚ × ℚ ↪ List Bool :=
  encPair encBits (encPair encRat encAccuracy)

lemma instance_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (z ε : ℚ) :
    (encInstance (matrixBits G, z, ε)).length = 2 * (n * n) + 1 +
      (2 * (encRat z).length + 1 + (2 * (encRat ε).length + 1 + precision ε)) := by
  have he : encAccuracy ε = encPair encRat encUnary (ε, precision ε) := rfl
  simp only [encInstance, length_encPair, encBits_apply, matrixBits_length, he, encUnary_apply,
    List.length_replicate]

/-- Bit length of the input to the logarithm, with a fixed multiplier determined by the sleeve. -/
@[expose] def degree (L N R : ℕ) : ℕ := L * ((N + 1) * R).size + 2

/-- The exponential approximation. The degree parameter `m` also controls the exponent.
The polynomial-time proof below constructs that exponent itself in unary. -/
@[expose] def expApprox (m : ℕ) (x : ℚ) : ℚ :=
  ((List.range (2 * m + 4 + 1)).map fun j : ℕ =>
    (x / 2 ^ m) ^ j / (j.factorial : ℚ)).sum ^ (2 ^ m : ℕ)

/-- Evaluation at the rational target `z` using a rational polynomial and a finite log series. -/
@[expose] def estimate (p : Plan) (m : ℕ) (z : ℚ) (a : List ℚ) : ℚ :=
  let scaled := (List.range (m + 1)).map fun j : ℕ => z ^ j * a.getD j 0
  let logEstimate := ((List.range m).map fun k =>
    composeCoeff m scaled p.numerators p.denominator (k + 1)).sum
  expApprox m logEstimate

end BitCounting

open BitCounting

/-- The deterministic rational algorithm for Corollary 1.3. -/
@[expose] def hardcoreCountAlg (d : ℕ) (p : Plan) (A : List Bool) (α ε : ℚ) : ℚ :=
  let m := degree p.factor (d * gOrder A + 1) (precision ε)
  let a := hcCoeffs d A m (budget d 2 m)
  ((1 - 2 * α) ^ (d * gOrder A))⁻¹ * estimate p m α a

/-- The deterministic rational algorithm for Corollaries 1.5 and 1.7, including `β = 0`. -/
@[expose] def pottsCountAlg (d q : ℕ) (p : Plan) (A : List Bool) (β ε : ℚ) : ℚ :=
  let m := degree p.factor (d * gOrder A + 1) (precision ε)
  let a := pottsCoeffs q A m (budget d q m)
  (q : ℚ) ^ gOrder A * (if β = 1 then 1 else estimate p m (1 - β) a)

/-- The multi-tape Turing-machine condition used in the approximate counting corollaries. -/
@[expose] def FPTASTime (f : List Bool → ℚ → ℚ → ℚ) : Prop :=
  ComputableInPolyTime (fun x : List Bool × ℚ × ℚ => f x.1 x.2.1 x.2.2) encInstance encRat

namespace BitCounting

open ComputableInPolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-- Even without the unary precision field, its numerical value can be computed in binary. -/
theorem pt_precision_binary : ComputableInPolyTime precision encRat encNat := by
  have h : ComputableInPolyTime (fun ε : ℚ => (-(-(1 / ε)).floor).toNat) encRat encNat := by
    fun_prop
  exact h.of_enc_eq fun _ => rfl

theorem pt_precision : ComputableInPolyTime precision encAccuracy encUnary := by
  have h : ComputableInPolyTime (fun ε => (ε, precision ε)) encAccuracy
      (encPair encRat encUnary) := ComputableInPolyTime.of_eq fun _ => rfl
  exact h.snd'

private lemma two_pow_size_le (n : ℕ) : 2 ^ n.size ≤ 2 * n + 1 := by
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

theorem pt_expApprox {m : γ → ℕ} {x : γ → ℚ}
    (hm : ComputableInPolyTime m enc encUnary)
    (h2 : ComputableInPolyTime (fun t => 2 ^ m t) enc encUnary)
    (hx : ComputableInPolyTime x enc encRat) :
    ComputableInPolyTime (fun t => expApprox (m t) (x t)) enc encRat := by
  unfold expApprox
  refine rat_pow' (pt_rat_sum (mapWithInput (by fun_prop) ?_)) h2
  refine rat_div' (by fun_prop) ?_
  exact rat_natCast.comp (binary_factorial.comp (snd _ _))

theorem pt_estimate (p : Plan) {m : γ → ℕ} {z : γ → ℚ} {a : γ → List ℚ}
    (hm : ComputableInPolyTime m enc encUnary)
    (h2 : ComputableInPolyTime (fun x => 2 ^ m x) enc encUnary)
    (hz : ComputableInPolyTime z enc encRat)
    (ha : ComputableInPolyTime a enc (encList encRat)) :
    ComputableInPolyTime (fun x => estimate p (m x) (z x) (a x)) enc encRat := by
  unfold estimate
  refine pt_expApprox hm h2 ?_
  fun_prop

private theorem input_times :
    ComputableInPolyTime (fun x : List Bool × ℚ × ℚ => x.1) encInstance encBits ∧
    ComputableInPolyTime (fun x : List Bool × ℚ × ℚ => x.2.1) encInstance encRat ∧
    ComputableInPolyTime (fun x : List Bool × ℚ × ℚ => precision x.2.2) encInstance encUnary := by
  have h := ComputableInPolyTime.id' (encIn := encPair encBits (encPair encRat encAccuracy))
  exact ⟨h.fst', h.snd'.fst', pt_precision.comp h.snd'.snd'⟩

theorem hardcore_time (d : ℕ) (p : Plan) : FPTASTime (hardcoreCountAlg d p) := by
  obtain ⟨hA, hα, hR⟩ := input_times
  have hN : ComputableInPolyTime (fun x : List Bool × ℚ × ℚ => d * gOrder x.1 + 1)
      encInstance encUnary := by fun_prop
  unfold FPTASTime hardcoreCountAlg
  refine rat_mul' (by fun_prop) (pt_estimate p (pt_degree p.factor hN hR)
    (pt_pow_degree p.factor 2 hN hR) hα ?_)
  exact pt_hcCoeffs d hA (pt_degree p.factor hN hR) (pt_budget d 2 p.factor hN hR)

theorem potts_time (d : ℕ) {q : ℕ} (hq : 0 < q) (p : Plan) :
    FPTASTime (pottsCountAlg d q p) := by
  obtain ⟨hA, hβ, hR⟩ := input_times
  have hN : ComputableInPolyTime (fun x : List Bool × ℚ × ℚ => d * gOrder x.1 + 1)
      encInstance encUnary := by fun_prop
  have he := pt_estimate p (pt_degree p.factor hN hR) (pt_pow_degree p.factor 2 hN hR)
    (rat_sub' (ComputableInPolyTime.const 1) hβ)
    (pt_pottsCoeffs hq hA (pt_degree p.factor hN hR) (pt_budget d q p.factor hN hR))
  unfold FPTASTime pottsCountAlg
  dsimp only
  fun_prop

end BitCounting
end Papers.arxiv_2610_40510
