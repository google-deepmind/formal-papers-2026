module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitPatelRegts
public import Papers.arxiv_2610_40510.BitBudget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# Turing-machine bounds for the two Taylor polynomials in Lemma 5.9

The inputs are an adjacency matrix and the degree `m` in unary. The output lists the
`m + 1` rational coefficients, each encoded in binary. Both machines compute their own
enumeration bound. Its exponential dependence on `m` gives the claimed running time.
-/

public section
namespace Papers.arxiv_2610_40510

open Turing.MultiTapeTM
open scoped Polynomial

namespace BitCounting

open ComputableInPolyTime

/-- Input encoding for the coefficient algorithms. -/
@[expose] def encTaylor : List Bool × ℕ ↪ List Bool := encPair encBits encUnary

/-- Bit time and space at most `C (|A| + 1)^k B^m`, where `|A| = n²` on a graph of order `n`. -/
@[expose] def TaylorTime (f : List Bool → ℕ → List ℚ) : Prop :=
  ∃ C k B : ℕ, ComputableInTimeAndSpace (fun x : List Bool × ℕ => f x.1 x.2)
    encTaylor (encList encRat)
    (fun x => C * (x.1.length + 1) ^ k * B ^ x.2)
    (fun x => C * (x.1.length + 1) ^ k * B ^ x.2)

private lemma budget_binary (d q : ℕ) :
    ComputableInPolyTime (fun x : List Bool × ℕ => budget d q x.2) encTaylor encNat :=
  binary_mul' (ComputableInPolyTime.const 3) (binary_pow' (ComputableInPolyTime.const _)
    (unary_mul' (ComputableInPolyTime.const 2) (snd encBits encUnary)))

private lemma size_le (d q : ℕ) (x : List Bool × ℕ) :
    (encTaylor x).length + budget d q x.2 + 1 ≤
      6 * (x.1.length + 1) * ((3 * (d + 1) + q + 2) ^ 2) ^ x.2 := by
  let B := (3 * (d + 1) + q + 2) ^ 2
  have hB : 2 ≤ B := (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have h1 : 1 ≤ B ^ x.2 := Nat.one_le_pow _ _ (by omega)
  have hm : x.2 ≤ B ^ x.2 :=
    (Nat.lt_two_pow_self (n := x.2)).le.trans (Nat.pow_le_pow_left hB _)
  simp only [encTaylor, length_encPair, encBits_apply, encUnary_apply, List.length_replicate,
    budget, pow_mul]
  change 2 * x.1.length + 1 + x.2 + 3 * B ^ x.2 + 1 ≤ 6 * (x.1.length + 1) * B ^ x.2
  nlinarith [Nat.mul_le_mul_left x.1.length h1]

private lemma taylor_time (d q : ℕ) (f : List Bool → ℕ → ℕ → List ℚ)
    (hf : ComputableInPolyTime (fun x : (List Bool × ℕ) × ℕ => f x.1.1 x.1.2 x.2)
      (encPair encTaylor encUnary) (encList encRat)) :
    TaylorTime (fun A m => f A m (budget d q m)) := by
  obtain ⟨t, s, ht, hs, h⟩ := with_budget (budget_binary d q) hf
  obtain ⟨C, k, hC⟩ := (ht.add hs).exists_le
  let B := (3 * (d + 1) + q + 2) ^ 2
  have hfinal (x : List Bool × ℕ) :
      t x + s x ≤ C * 6 ^ k * (x.1.length + 1) ^ k * (B ^ k) ^ x.2 := by
    refine (hC x).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (size_le d q x) k)).trans_eq ?_)
    simp only [mul_pow, mul_assoc, ← pow_mul, B, Nat.mul_comm k x.2]
  exact ⟨C * 6 ^ k, k, B ^ k, h.mono
    (fun x => (Nat.le_add_right _ _).trans (hfinal x))
    (fun x => (Nat.le_add_left _ _).trans (hfinal x))⟩

/-- Executable coefficient list of the normalized hardcore logarithm. -/
@[expose] def hcTaylor (d : ℕ) (A : List Bool) (m : ℕ) : List ℚ :=
  hcCoeffs d A m (budget d 2 m)

/-- Executable coefficient list of the normalized shifted Potts logarithm. -/
@[expose] def pottsTaylor (d q : ℕ) (A : List Bool) (m : ℕ) : List ℚ :=
  pottsCoeffs q A m (budget d q m)

theorem hcTaylor_time (d : ℕ) : TaylorTime (hcTaylor d) := by
  have h := ComputableInPolyTime.id' (encIn := encPair (encPair encBits encUnary) encUnary)
  exact taylor_time d 2 (hcCoeffs d) (pt_hcCoeffs d h.fst'.fst' h.fst'.snd' h.snd')

theorem pottsTaylor_time (d : ℕ) {q : ℕ} (hq : 1 ≤ q) : TaylorTime (pottsTaylor d q) := by
  have h := ComputableInPolyTime.id' (encIn := encPair (encPair encBits encUnary) encUnary)
  exact taylor_time d q (pottsCoeffs q) (pt_pottsCoeffs hq h.fst'.fst' h.fst'.snd' h.snd')

/-- All Taylor coefficients through degree `m`, both formally and for every branch
of the natural logarithm normalized at zero. -/
@[expose] def IsLogTaylor (P : ℚ[X]) (m : ℕ) (a : List ℚ) : Prop :=
  a.length = m + 1 ∧
  (∀ k ≤ m, a.getD k 0 = logSeriesCoeff P k) ∧
  (∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → (0 : ℂ) ∈ U → DifferentiableOn ℂ f U →
    Set.EqOn (Complex.exp ∘ f) (P.map (algebraMap ℚ ℂ)).eval U →
    f 0 = 0 → ∀ k ≤ m, (a.getD k 0 : ℂ) = iteratedDeriv k f 0 / (k.factorial : ℂ))

lemma isLogTaylor_of_coeff {P : ℚ[X]} {m : ℕ} {a : List ℚ} (hP : P.coeff 0 = 1)
    (hlen : a.length = m + 1) (ha : ∀ k ≤ m, a.getD k 0 = logSeriesCoeff P k) :
    IsLogTaylor P m a := by
  refine ⟨hlen, ha, fun U f hU h0 hf he hf0 k hk => ?_⟩
  rw [ha k hk]
  exact logSeriesCoeff_rat_eq_iteratedDeriv hP hU h0 hf he hf0 k

end BitCounting

open BitCounting

/-- **Lemma 5.9**. For fixed `d` and `q`, the two Taylor polynomials can be computed
in time polynomial in the graph order and singly exponential in the degree, on a
multi-tape Turing machine with binary rational output. -/
theorem patel_regts_taylor_coeffs (d : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    TaylorTime (hcTaylor d) ∧ TaylorTime (pottsTaylor d q) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ u : Fin n, G.degree u ≤ d) → ∀ m : ℕ,
      IsLogTaylor (hardcoreNormalizedPoly G d) m (hcTaylor d (matrixBits G) m) ∧
      IsLogTaylor (pottsNormalizedPoly G q) m (pottsTaylor d q (matrixBits G) m) := by
  refine ⟨hcTaylor_time d, pottsTaylor_time d hq, fun n G _ hdeg m => ?_⟩
  exact ⟨isLogTaylor_of_coeff (hardcoreNormalizedPoly_coeff_zero G d)
      (by simp [hcTaylor, hcCoeffs]) (fun _ hk => hcCoeffs_spec G hdeg le_rfl hk),
    isLogTaylor_of_coeff (pottsNormalizedPoly_coeff_zero hq G)
      (by simp [pottsTaylor, pottsCoeffs]) (fun _ hk => pottsCoeffs_spec G hdeg hq le_rfl hk)⟩

end Papers.arxiv_2610_40510
