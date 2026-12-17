module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitArithmetic
public import Papers.arxiv_2610_40510.BitEnumeration

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

/-!
# The connected-subgraph algorithm on a multi-tape Turing machine

The two lists of Taylor coefficients use the same ordering as the rational polynomials in
Lemma 5.9. The running time is polynomial in the input length, degree and enumeration budget.
The budget is exponential in the degree for fixed `d` and `q`. The application to approximate
counting proves it can be generated in unary in polynomial time.
-/

public section
namespace Papers.arxiv_2610_40510.BitCounting

open Turing.MultiTapeTM

/-- Logarithm coefficients before the change of variable to the hardcore density. -/
@[expose] def hcFugCoeffs (A : List Bool) (m K : ℕ) : List ℚ :=
  (List.range (m + 1)).map fun k : ℕ =>
    if k = 0 then 0 else rootedSum A K m (subsetSum K fun T =>
      logCoeffList m (hcList A T m K) 1 k)

/-- Taylor coefficients of the normalized hardcore logarithm. -/
@[expose] def hcCoeffs (d : ℕ) (A : List Bool) (m K : ℕ) : List ℚ :=
  let a := hcFugCoeffs A m K
  let b := hcInner d m
  (List.range (m + 1)).map fun k : ℕ =>
    if k = 0 then 0 else
      -((d * gOrder A : ℕ) : ℚ) * 2 ^ k / (k : ℚ) + composeCoeff m a b 1 k

/-- Taylor coefficients of the shifted normalized Potts logarithm. -/
@[expose] def pottsCoeffs (q : ℕ) (A : List Bool) (m K : ℕ) : List ℚ :=
  (List.range (m + 1)).map fun k : ℕ =>
    if k = 0 then 0 else rootedSum A K (2 * m) (subsetSum K fun T =>
      logCoeffList m (pottsList q A T m K) (q ^ T.length) k)

section Correctness

variable {n d q m K k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma hc_zero (T : Finset (Fin n)) : hcSubCoeffs G T 0 = 1 := by
  have h : (T.powerset.filter fun I => (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) ∧ I.card = 0) =
      {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero,
      Finset.mem_singleton]
    exact ⟨fun h => h.2.2, fun h => by subst I; simp⟩
  rw [hcSubCoeffs, h]; simp

private lemma potts_zero (hq : 0 < q) (T : Finset (Fin n)) :
    pottsSubCoeffs G q T 0 = 1 := by
  have hq' : (q : ℚ) ≠ 0 := by positivity
  simp [pottsSubCoeffs, hq']

theorem hcFugCoeffs_spec (hdeg : ∀ u : Fin n, G.degree u ≤ d) (hK : budget d q m ≤ K)
    (hk : k ≤ m) :
    (hcFugCoeffs (matrixBits G) m K).getD k 0 = (patelRegtsHardcoreFugAlg G d m).val k := by
  rw [hcFugCoeffs, get_range_map _ _ hk]
  by_cases hk0 : k = 0
  · simp [patelRegtsHardcoreFugAlg, hk0]
  simp only [patelRegtsHardcoreFugAlg, hk0, hk, ↓reduceIte]
  refine rootedSum_spec G hdeg hK (by omega) _ _ fun S hS => ?_
  have hs : 2 ^ S.card ≤ K :=
    (le_budget (m := m) (d := d) (q := q) (by omega) (by omega)).trans hK
  refine subsetSum_spec S hs _ _ fun T hT => ?_
  have ht : 2 ^ T.card ≤ K :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.card_le_card hT)).trans hs
  refine logCoeffList_spec _ 1 _ (hc_zero G T) (fun j hj => ?_) hk
  simpa only [Nat.cast_one, inv_one, one_mul] using hcList_spec G T ht hj

theorem hcCoeffs_spec (hdeg : ∀ u : Fin n, G.degree u ≤ d) (hK : budget d q m ≤ K)
    (hk : k ≤ m) :
    (hcCoeffs d (matrixBits G) m K).getD k 0 = logSeriesCoeff (hardcoreNormalizedPoly G d) k := by
  rw [← patelRegtsHardcoreAlg_exact G d m hk, hcCoeffs]
  rw [get_range_map _ _ hk, matrixBits_order]
  by_cases hk0 : k = 0
  · simp [hk0, patelRegtsHardcoreAlg]
  simp only [hk0, hk, ↓reduceIte, patelRegtsHardcoreAlg]
  rw [composeCoeff_hc d _ (patelRegtsHardcoreFugAlg G d m).val
    (fun _ hj => hcFugCoeffs_spec G hdeg hK hj) hk]
  rfl

theorem pottsCoeffs_spec (hdeg : ∀ u : Fin n, G.degree u ≤ d) (hq : 0 < q)
    (hK : budget d q m ≤ K) (hk : k ≤ m) :
    (pottsCoeffs q (matrixBits G) m K).getD k 0 =
      logSeriesCoeff (pottsNormalizedPoly G q) k := by
  rw [← patelRegtsPottsAlg_exact hq G d m hk, pottsCoeffs, get_range_map _ _ hk]
  by_cases hk0 : k = 0
  · simp [patelRegtsPottsAlg, hk0]
  simp only [hk0, hk, ↓reduceIte, patelRegtsPottsAlg]
  refine rootedSum_spec G hdeg hK le_rfl _ _ fun S hS => ?_
  have hs : 2 ^ S.card ≤ K := (le_budget (d := d) (q := q) hS (by omega)).trans hK
  refine subsetSum_spec S hs _ _ fun T hT => ?_
  have ht : q ^ T.card ≤ K :=
    (le_budget (d := d) (q := q) ((Finset.card_le_card hT).trans hS) (by omega)).trans hK
  exact logCoeffList_spec _ _ _ (potts_zero G hq T) (fun _ hj => pottsList_spec G T ht hj) hk

end Correctness

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

open ComputableInPolyTime

@[fun_prop]
theorem pt_hcNegDenom (d : ℕ) {m : γ → ℕ} (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => hcNegDenom d (m x)) enc (encList encIntBin) := by
  unfold hcNegDenom
  fun_prop

@[fun_prop]
theorem pt_hcInv (d : ℕ) {m : γ → ℕ} (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => hcInv d (m x)) enc (encList encIntBin) := by
  unfold hcInv
  fun_prop

@[fun_prop]
theorem pt_hcNum (d : ℕ) {m : γ → ℕ} (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => hcNum d (m x)) enc (encList encIntBin) := by
  unfold hcNum
  fun_prop

@[fun_prop]
theorem pt_hcInner (d : ℕ) {m : γ → ℕ} (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => hcInner d (m x)) enc (encList encIntBin) :=
  pt_polyMulTrunc hm (pt_hcNum d hm) (pt_hcInv d hm)

@[fun_prop]
theorem pt_composeCoeff {m D k : γ → ℕ} {a : γ → List ℚ} {b : γ → List ℤ}
    (hm : ComputableInPolyTime m enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encRat))
    (hb : ComputableInPolyTime b enc (encList encIntBin))
    (hD : ComputableInPolyTime D enc encNat) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => composeCoeff (m x) (a x) (b x) (D x) (k x)) enc encRat := by
  unfold composeCoeff
  fun_prop

@[fun_prop]
theorem pt_subsetSum {K : γ → ℕ} {f : γ → List ℕ → ℚ} {S : γ → List ℕ}
    (hK : ComputableInPolyTime K enc encUnary)
    (hf : ComputableInPolyTime (fun p : γ × List ℕ => f p.1 p.2)
      (encPair enc (encList encUnary)) encRat)
    (hS : ComputableInPolyTime S enc (encList encUnary)) :
    ComputableInPolyTime (fun x => subsetSum (K x) (f x) (S x)) enc encRat := by
  unfold subsetSum
  refine pt_rat_sum (mapWithInput (by fun_prop) (rat_mul' (by fun_prop) ?_))
  have hp := fst enc encUnary
  have hq := snd enc encUnary
  have h := hf.comp (hp.prod (pt_gSub (hS.comp hp) hq))
  exact h

@[fun_prop]
theorem pt_rootedSum {A : γ → List Bool} {K M : γ → ℕ} {f : γ → List ℕ → ℚ}
    (hA : ComputableInPolyTime A enc encBits) (hK : ComputableInPolyTime K enc encUnary)
    (hM : ComputableInPolyTime M enc encUnary)
    (hf : ComputableInPolyTime (fun p : γ × List ℕ => f p.1 p.2)
      (encPair enc (encList encUnary)) encRat) :
    ComputableInPolyTime (fun x => rootedSum (A x) (K x) (M x) (f x)) enc encRat := by
  unfold rootedSum
  refine pt_rat_sum (mapWithInput (by fun_prop) (pt_rat_sum (mapWithInput (by fun_prop)
    (pt_rat_sum (mapWithInput (by fun_prop) ?_)))))
  have hp := fst (encPair (encPair enc encUnary) encUnary) (encList encUnary)
  have hq := snd (encPair (encPair enc encUnary) encUnary) (encList encUnary)
  have h := hf.comp (hp.fst'.fst'.prod hq)
  exact h

@[fun_prop]
theorem pt_hcFugCoeffs {A : γ → List Bool} {m K : γ → ℕ}
    (hA : ComputableInPolyTime A enc encBits) (hm : ComputableInPolyTime m enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime (fun x => hcFugCoeffs (A x) (m x) (K x)) enc (encList encRat) := by
  unfold hcFugCoeffs
  fun_prop

@[fun_prop]
theorem pt_hcCoeffs (d : ℕ) {A : γ → List Bool} {m K : γ → ℕ}
    (hA : ComputableInPolyTime A enc encBits) (hm : ComputableInPolyTime m enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime (fun x => hcCoeffs d (A x) (m x) (K x)) enc (encList encRat) := by
  unfold hcCoeffs
  dsimp only
  fun_prop

@[fun_prop]
theorem pt_pottsCoeffs {q : ℕ} (hq : 0 < q) {A : γ → List Bool} {m K : γ → ℕ}
    (hA : ComputableInPolyTime A enc encBits) (hm : ComputableInPolyTime m enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime (fun x => pottsCoeffs q (A x) (m x) (K x)) enc (encList encRat) := by
  unfold pottsCoeffs
  fun_prop

end PolyTime

end Papers.arxiv_2610_40510.BitCounting
