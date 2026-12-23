module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.EndpointZeroFree
public import Papers.arxiv_2610_40510.BarvinokInterpolation
public import Papers.arxiv_2610_40510.BitFixedInput
public import Papers.arxiv_2610_40510.BitTaylorOrder
public import Papers.arxiv_2610_40510.VariationalConditions
public import Papers.arxiv_2610_40510.ThresholdAsymptotics

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Zero-Free Sleeve Gluing and Deterministic Polynomial-Time Approximate Counting

Formalizes the Section 5.4 sleeve-gluing and Barvinok/Patel–Regts FPTAS reduction layer of
Chen–Wang–Zhang (arXiv:2610.40510v2), connecting Lemma 5.7 (`EndpointZeroFree`),
Lemma 5.8 (`BitInterpolation`), Lemma 5.9 (`BitTaylorTime`), and Eq. (5)
(`ising_betaRSB_eq`) to Corollaries 1.3, 1.5, 1.6, and 1.7:

1. **Exact Partition-Function Bridges**: identifies `hardcorePartitionFn`/`hardcoreZ` with
   `hardcoreFugacityZ` and `hardcoreNormalizedPoly`, and `pottsPartitionFn`/`isingPartitionFn`
   with `pottsZ` and `pottsNormalizedPoly`, together with degree and evaluation identities.
2. **Heine–Borel Zero-Free Sleeve Gluing**: lifts pointwise `whp` disk zero-freeness on a compact
   real interval `[a, b]` to a uniform open sleeve `complexNbhd (realIccC a b) η`, and specializes
   the endpoints `α = 0` and `β = 1` via Lemma 5.7 (`EndpointZeroFree`).
3. **Bit complexity**. The machines from `BitCountingTime` compute rational approximations
   on binary inputs. Direct summation is exact when the graph order is at most the Taylor
   order. The other branch uses `BitCounting.plan_correct` and the coefficient correctness
   theorems from `BitPatelRegts`.
4. **Probabilistic `whp` FPTAS & Ising Corollaries**: lifts `whp` sleeve zero-freeness under
   `rrgMeasure d n` to the exact counting guarantees of Corollaries 1.3, 1.5, 1.6, and 1.7.
-/

public section

namespace Papers.arxiv_2610_40510

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset Polynomial ProbabilityTheory

/-! ### 1. Exact Partition-Function Bridges (`SpinModels` ↔ `EndpointZeroFree`) -/

section PartitionBridges

/-- `hardcorePartitionFn` from `SpinModels` coincides with `hardcoreFugacityZ` from
`EndpointZeroFree`. -/
theorem hardcorePartitionFn_eq_hardcoreFugacityZ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℂ) :
    hardcorePartitionFn G lam = hardcoreFugacityZ G lam := by
  classical
  rw [hardcorePartitionFn, hardcoreFugacityZ, SimpleGraph.mvIndependenceEval_def]
  let e : (V → Bool) ≃ Finset V :=
    { toFun := fun σ ↦ Finset.univ.filter fun v : V ↦ σ v = true
      invFun := fun I v ↦ decide (v ∈ I)
      left_inv := fun σ ↦ funext fun v ↦ by cases h : σ v <;> simp [h]
      right_inv := fun I ↦ by ext v; simp }
  have hprod : ∀ σ : V → Bool,
      (∏ ed ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ if σ u && σ v then (0 : ℂ) else 1,
        fun _ _ ↦ by dsimp only; rw [Bool.and_comm]⟩ ed) =
      if e σ ∈ G.indepFinsets then (1 : ℂ) else 0 := fun σ ↦ by
    by_cases hind : e σ ∈ G.indepFinsets
    · simp only [hind, ↓reduceIte]
      rw [SimpleGraph.mem_indepFinsets] at hind
      refine Finset.prod_eq_one fun ed hed ↦ ?_
      induction ed using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk]
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hed
        have hnot : ¬ (σ u = true ∧ σ v = true) := fun ⟨hu, hv⟩ ↦
          hind (by simp [e, hu]) (by simp [e, hv]) (G.ne_of_adj huv) huv
        cases h1 : σ u <;> cases h2 : σ v <;> simp_all
    · simp only [hind, ↓reduceIte]
      rw [SimpleGraph.mem_indepFinsets, SimpleGraph.isIndepSet_iff, Set.Pairwise] at hind
      push Not at hind
      rcases hind with ⟨u, hu, v, hv, _, huv⟩
      have hu' : σ u = true := by simpa [e] using hu
      have hv' : σ v = true := by simpa [e] using hv
      have hs : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      exact Finset.prod_eq_zero hs (by simp [hu', hv'])
  have hsum : ∑ σ : V → Bool,
      (∏ ed ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ if σ u && σ v then (0 : ℂ) else 1,
        fun _ _ ↦ by dsimp only; rw [Bool.and_comm]⟩ ed) *
        lam ^ #(Finset.univ.filter fun v : V ↦ σ v = true) =
      ∑ I : Finset V, (if I ∈ G.indepFinsets then (1 : ℂ) else 0) * lam ^ I.card := by
    refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
    rw [hprod σ]; rfl
  rw [hsum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- `hardcoreZ d G α` equals `hardcoreFugacityZ G (hardcoreFugacity d α)`. -/
theorem hardcoreZ_eq_hardcoreFugacityZ (d : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℂ) :
    hardcoreZ d G α = hardcoreFugacityZ G (hardcoreFugacity d α) :=
  hardcorePartitionFn_eq_hardcoreFugacityZ G (hardcoreFugacity d α)

/-- The normalized hardcore polynomial evaluates to `1` at `0`. -/
theorem hardcoreNormalizedPoly_eval_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    (hardcoreNormalizedPoly G d).eval 0 = 1 := by
  classical
  rw [hardcoreNormalizedPoly]
  have hev : Polynomial.eval (0 : ℚ) (∑ I ∈ G.indepFinsets,
      (Polynomial.X * (1 - Polynomial.X) ^ (d - 1)) ^ I.card *
        (1 - Polynomial.C (2 : ℚ) * Polynomial.X) ^ (d * (Fintype.card V - I.card))) =
      ∑ I ∈ G.indepFinsets, Polynomial.eval (0 : ℚ)
        ((Polynomial.X * (1 - Polynomial.X) ^ (d - 1)) ^ I.card *
          (1 - Polynomial.C (2 : ℚ) * Polynomial.X) ^ (d * (Fintype.card V - I.card))) :=
    map_sum (Polynomial.evalRingHom (0 : ℚ)) _ _
  rw [hev, Finset.sum_eq_single ∅]
  · simp
  · intro I _ hne
    simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow (Finset.card_eq_zero.not.mpr hne)]
  · intro h; exact (h (by simp [SimpleGraph.mem_indepFinsets])).elim

/-- For `1 ≤ d`, the normalized hardcore polynomial has degree at most `d * |V|`. -/
theorem hardcoreNormalizedPoly_natDegree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) :
    (hardcoreNormalizedPoly G d).natDegree ≤ d * Fintype.card V := by
  rw [hardcoreNormalizedPoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun I _ ↦ ?_
  have h1mX : ((1 : ℚ[X]) - Polynomial.X).natDegree ≤ 1 := by
    calc ((1 : ℚ[X]) - Polynomial.X).natDegree
        ≤ max (1 : ℚ[X]).natDegree (Polynomial.X : ℚ[X]).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := by simp
  have h1m2X : ((1 : ℚ[X]) - Polynomial.C (2 : ℚ) * Polynomial.X).natDegree ≤ 1 := by
    calc ((1 : ℚ[X]) - Polynomial.C (2 : ℚ) * Polynomial.X).natDegree
        ≤ max (1 : ℚ[X]).natDegree (Polynomial.C (2 : ℚ) * Polynomial.X).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := by
          simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
          exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hL : (Polynomial.X * ((1 : ℚ[X]) - Polynomial.X) ^ (d - 1)).natDegree ≤ d := by
    calc (Polynomial.X * ((1 : ℚ[X]) - Polynomial.X) ^ (d - 1)).natDegree
        ≤ (Polynomial.X : ℚ[X]).natDegree +
            (((1 : ℚ[X]) - Polynomial.X) ^ (d - 1)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + (d - 1) * ((1 : ℚ[X]) - Polynomial.X).natDegree :=
          Nat.add_le_add Polynomial.natDegree_X_le Polynomial.natDegree_pow_le
      _ ≤ 1 + (d - 1) * 1 := Nat.add_le_add_left (Nat.mul_le_mul_left _ h1mX) 1
      _ = d := by omega
  have hI : I.card ≤ Fintype.card V := Finset.card_le_univ I
  calc ((Polynomial.X * ((1 : ℚ[X]) - Polynomial.X) ^ (d - 1)) ^ I.card *
          ((1 : ℚ[X]) - Polynomial.C (2 : ℚ) * Polynomial.X) ^
            (d * (Fintype.card V - I.card))).natDegree
      ≤ ((Polynomial.X * ((1 : ℚ[X]) - Polynomial.X) ^ (d - 1)) ^ I.card).natDegree +
          (((1 : ℚ[X]) - Polynomial.C (2 : ℚ) * Polynomial.X) ^
            (d * (Fintype.card V - I.card))).natDegree := Polynomial.natDegree_mul_le
    _ ≤ I.card * d + d * (Fintype.card V - I.card) * 1 :=
        Nat.add_le_add (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hL))
          (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1m2X))
    _ = d * Fintype.card V := by
        rw [mul_one, mul_comm I.card d, ← Nat.mul_add, Nat.add_sub_of_le hI]

/-- Exact complex evaluation identity: for `1 - 2z ≠ 0`,
`hardcoreNormalizedPoly G d` evaluated at `z : ℂ` equals `(1 - 2z)^(d * |V|) * hardcoreZ d G z`. -/
theorem hardcoreNormalizedPoly_eval_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) {z : ℂ} (hz : 1 - 2 * z ≠ 0) :
    ((hardcoreNormalizedPoly G d).map (algebraMap ℚ ℂ)).eval z =
      (1 - 2 * z) ^ (d * Fintype.card V) * hardcoreZ d G z := by
  rw [hardcoreZ_eq_hardcoreFugacityZ, hardcoreFugacityZ, SimpleGraph.mvIndependenceEval_def,
    hardcoreNormalizedPoly, Polynomial.map_sum, Finset.mul_sum]
  change (Polynomial.evalRingHom z) (∑ I ∈ G.indepFinsets, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hI : I.card ≤ Fintype.card V := Finset.card_le_univ I
  have hsplit : d * Fintype.card V = d * (Fintype.card V - I.card) + d * I.card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hI]
  simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, Finset.prod_const, hardcoreFugacity]
  rw [map_ofNat, div_pow, hsplit, pow_add, ← pow_mul,
    show (1 - 2 * z) ^ (d * (Fintype.card V - I.card)) * (1 - 2 * z) ^ (d * I.card) *
        ((z * (1 - z) ^ (d - 1)) ^ I.card / (1 - 2 * z) ^ (d * I.card)) =
      (z * (1 - z) ^ (d - 1)) ^ I.card * (1 - 2 * z) ^ (d * (Fintype.card V - I.card)) *
        ((1 - 2 * z) ^ (d * I.card) / (1 - 2 * z) ^ (d * I.card)) by ring,
    div_self (pow_ne_zero _ hz), mul_one]

/-- Exact real evaluation identity for `hardcoreNormalizedPoly G d`: for `α : ℝ` with `1 - 2α ≠ 0`,
`((hardcoreNormalizedPoly G d).map (algebraMap ℚ ℝ)).eval α` equals
`(1 - 2α)^(d * |V|) * (hardcoreZ d G α).re`. -/
theorem hardcoreNormalizedPoly_eval_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) {α : ℝ} (hα : 1 - 2 * α ≠ 0) :
    ((hardcoreNormalizedPoly G d).map (algebraMap ℚ ℝ)).eval α =
      (1 - 2 * α) ^ (d * Fintype.card V) * (hardcoreZ d G (α : ℂ)).re := by
  have hαC : (1 : ℂ) - 2 * (α : ℂ) ≠ 0 := by exact_mod_cast hα
  have hC := hardcoreNormalizedPoly_eval_complex G d hαC
  have hlhs : ((((hardcoreNormalizedPoly G d).map (algebraMap ℚ ℝ)).eval α : ℝ) : ℂ) =
      ((hardcoreNormalizedPoly G d).map (algebraMap ℚ ℂ)).eval (α : ℂ) := by
    have h1 := Polynomial.eval_map_apply
      (p := (hardcoreNormalizedPoly G d).map (algebraMap ℚ ℝ)) (algebraMap ℝ ℂ) α
    rw [Polynomial.map_map] at h1
    have hcomp : (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [hcomp] at h1
    simpa using h1.symm
  have hre := congrArg Complex.re (hlhs.trans hC)
  have h1m2 : (1 : ℂ) - 2 * (α : ℂ) = ((1 - 2 * α : ℝ) : ℂ) := by push_cast; ring
  simpa only [Complex.ofReal_re, h1m2, ← Complex.ofReal_pow, Complex.re_ofReal_mul] using hre

/-- `pottsMonoCount` from `SpinModels` coincides with `monoEdgeCountOn G Finset.univ` from
`EndpointZeroFree`. -/
theorem pottsMonoCount_eq_monoEdgeCountOn {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (σ : V → Fin q) :
    pottsMonoCount G σ = monoEdgeCountOn G Finset.univ σ := by
  classical
  rw [pottsMonoCount, monoEdgeCountOn]
  have hfilt : G.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∈ (Finset.univ : Finset V)) =
      G.edgeFinset := by
    ext e; simp
  rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp [isMonoEdge]

/-- `pottsPartitionFn` from `SpinModels` coincides with `pottsZ` from `EndpointZeroFree`. -/
theorem pottsPartitionFn_eq_pottsZ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) (β : ℂ) :
    pottsPartitionFn G q β = pottsZ G q β := by
  rw [pottsPartitionFn, pottsZ]
  convert Fintype.sum_congr (fun σ : V → Fin q ↦ β ^ pottsMonoCount G σ)
    (fun σ : V → Fin q ↦ β ^ monoEdgeCountOn G Finset.univ σ)
    (fun σ ↦ by rw [pottsMonoCount_eq_monoEdgeCountOn])

/-- `isingPartitionFn` coincides with `pottsZ G 2`. -/
theorem isingPartitionFn_eq_pottsZ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (β : ℂ) :
    isingPartitionFn G β = pottsZ G 2 β :=
  pottsPartitionFn_eq_pottsZ G 2 β

/-- For `1 ≤ q`, the normalized shifted Potts polynomial evaluates to `1` at `0`. -/
theorem pottsNormalizedPoly_eval_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) :
    (pottsNormalizedPoly G q).eval 0 = 1 := by
  classical
  rw [pottsNormalizedPoly, Polynomial.eval_mul, Polynomial.eval_C]
  have hev : Polynomial.eval (0 : ℚ)
      (∑ σ : V → Fin q, ((1 : ℚ[X]) - Polynomial.X) ^ monoEdgeCountOn G Finset.univ σ) =
      ∑ σ : V → Fin q, Polynomial.eval (0 : ℚ)
        (((1 : ℚ[X]) - Polynomial.X) ^ monoEdgeCountOn G Finset.univ σ) :=
    map_sum (Polynomial.evalRingHom (0 : ℚ)) _ _
  rw [hev]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow]
  exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))

/-- For any finite simple graph `G` with all vertex degrees `≤ d`, the normalized shifted Potts
polynomial has degree at most `d * |V| / 2`. -/
theorem pottsNormalizedPoly_natDegree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d) (q : ℕ) :
    (pottsNormalizedPoly G q).natDegree ≤ d * Fintype.card V / 2 := by
  classical
  have hedge : G.edgeFinset.card ≤ d * Fintype.card V / 2 := by
    have h2 : 2 * G.edgeFinset.card ≤ d * Fintype.card V := by
      have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges G
      have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ ↦ hdeg v
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_comm (Fintype.card V) d] at hle
      omega
    omega
  rw [pottsNormalizedPoly]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have h1mX : ((1 : ℚ[X]) - Polynomial.X).natDegree ≤ 1 := by
    calc ((1 : ℚ[X]) - Polynomial.X).natDegree
        ≤ max (1 : ℚ[X]).natDegree (Polynomial.X : ℚ[X]).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := by simp
  have hmono : monoEdgeCountOn G Finset.univ σ ≤ G.edgeFinset.card := by
    rw [monoEdgeCountOn]
    refine ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans_eq ?_
    exact congrArg Finset.card (by ext e; simp)
  calc (((1 : ℚ[X]) - Polynomial.X) ^ monoEdgeCountOn G Finset.univ σ).natDegree
      ≤ monoEdgeCountOn G Finset.univ σ * ((1 : ℚ[X]) - Polynomial.X).natDegree :=
        Polynomial.natDegree_pow_le
    _ ≤ monoEdgeCountOn G Finset.univ σ * 1 := Nat.mul_le_mul_left _ h1mX
    _ ≤ d * Fintype.card V / 2 := by rw [mul_one]; exact hmono.trans hedge

/-- Exact complex evaluation identity for `pottsNormalizedPoly G q`:
`((pottsNormalizedPoly G q).map (algebraMap ℚ ℂ)).eval u` equals
`q^(-|V|) * pottsPartitionFn G q (1 - u)`. -/
theorem pottsNormalizedPoly_eval_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) (u : ℂ) :
    ((pottsNormalizedPoly G q).map (algebraMap ℚ ℂ)).eval u =
      ((q : ℂ) ^ Fintype.card V)⁻¹ * pottsPartitionFn G q (1 - u) := by
  rw [pottsPartitionFn_eq_pottsZ, pottsZ, pottsNormalizedPoly, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_sum, Polynomial.eval_mul, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, map_inv₀, map_pow, map_natCast]

/-- Exact real evaluation identity for `pottsNormalizedPoly G q` at `u = 1 - β` (in particular at
`u = 1` for proper `q`-colorings `β = 0`). -/
theorem pottsNormalizedPoly_eval_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) (β : ℝ) :
    ((pottsNormalizedPoly G q).map (algebraMap ℚ ℝ)).eval (1 - β) =
      ((q : ℝ) ^ Fintype.card V)⁻¹ * (pottsPartitionFn G q (β : ℂ)).re := by
  have hC := pottsNormalizedPoly_eval_complex G q ((1 - β : ℝ) : ℂ)
  have h1m : (1 : ℂ) - ((1 - β : ℝ) : ℂ) = (β : ℂ) := by push_cast; ring
  rw [h1m] at hC
  have hlhs : ((((pottsNormalizedPoly G q).map (algebraMap ℚ ℝ)).eval (1 - β) : ℝ) : ℂ) =
      ((pottsNormalizedPoly G q).map (algebraMap ℚ ℂ)).eval ((1 - β : ℝ) : ℂ) := by
    have h1 := Polynomial.eval_map_apply
      (p := (pottsNormalizedPoly G q).map (algebraMap ℚ ℝ)) (algebraMap ℝ ℂ) (1 - β)
    rw [Polynomial.map_map] at h1
    have hcomp : (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [hcomp] at h1
    simpa using h1.symm
  have hre := congrArg Complex.re (hlhs.trans hC)
  have hqC : ((q : ℂ) ^ Fintype.card V)⁻¹ = ((((q : ℝ) ^ Fintype.card V)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  simpa only [Complex.ofReal_re, hqC, Complex.re_ofReal_mul] using hre

end PartitionBridges

/-! ### 2. Heine–Borel Zero-Free Sleeve Gluing and Endpoint Specializations -/

section SleeveGluing

private lemma isProbabilityMeasure_rrgMeasure_ev {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n in admissibleFilter d, IsProbabilityMeasure (rrgMeasure d n) := by
  obtain ⟨p₀, hp₀, hsimp⟩ := simplicity_prob_lower hd
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
    Filter.mem_inf_of_left hsimp] with n hadm hsp
  have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
  have hPA_ne : (cmMeasure d n) {σ | SimpleGraph.IsSimplePairing σ} ≠ 0 := fun h0 ↦
    (lt_of_lt_of_le hp₀ (hsp hadm)).ne' (by rw [Measure.real, h0, ENNReal.toReal_zero])
  have : IsProbabilityMeasure
      ((cmMeasure d n)[|{σ : RegPairing d n | SimpleGraph.IsSimplePairing σ}]) :=
    cond_isProbabilityMeasure hPA_ne
  rw [← map_cond_isSimplePairing_cmMeasure d n]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

private lemma rrgMeasure_prescribedDegreeSet_compl_zero (d n : ℕ) :
    (rrgMeasure d n).real (SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d))ᶜ = 0 := by
  rw [Measure.real, rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def,
    ProbabilityTheory.uniformOn, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply (Set.toFinite _).measurableSet, Set.compl_inter_self, measure_empty,
    smul_zero, ENNReal.toReal_zero]

private lemma rrgMeasure_real_prescribedDegreeSet_ev {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun n ↦ (rrgMeasure d n).real (SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)))
      (admissibleFilter d) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [isProbabilityMeasure_rrgMeasure_ev hd] with n _
  have hcompl := rrgMeasure_prescribedDegreeSet_compl_zero d n
  have hadd := measureReal_add_measureReal_compl (μ := rrgMeasure d n)
    (s := SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)) (Set.toFinite _).measurableSet
  rw [hcompl, add_zero, probReal_univ] at hadd
  exact hadd.symm

/-- **Heine–Borel sleeve covering lemma**: given `a ≤ b` and positive radii `r t > 0` for each
`t ∈ [a, b]`, there exist a finite subset `T ⊆ [a, b]` and a uniform sleeve width `η > 0` such that
`complexNbhd (realIccC a b) η ⊆ ⋃ t ∈ T, Metric.closedBall (t : ℂ) (r t / 2)`. -/
theorem heine_borel_complexNbhd_cover {a b : ℝ} (hab : a ≤ b) {r : ℝ → ℝ}
    (hr : ∀ t ∈ Set.Icc a b, 0 < r t) :
    ∃ (T : Finset ℝ) (η : ℝ), 0 < η ∧ (∀ t ∈ T, t ∈ Set.Icc a b) ∧
      complexNbhd (realIccC a b) η ⊆ ⋃ t ∈ T, Metric.closedBall (t : ℂ) (r t / 2) := by
  have hcomp : IsCompact (realIccC a b) := isCompact_Icc.image Complex.continuous_ofReal
  have hne : (realIccC a b).Nonempty := ⟨(a : ℂ), a, ⟨le_rfl, hab⟩, rfl⟩
  let U : {t : ℝ // t ∈ Set.Icc a b} → Set ℂ :=
    fun t ↦ Metric.ball (t.1 : ℂ) (r t.1 / 4)
  have hopen : ∀ t : {t : ℝ // t ∈ Set.Icc a b}, IsOpen (U t) :=
    fun _ ↦ Metric.isOpen_ball
  have hcov : realIccC a b ⊆ ⋃ t : {t : ℝ // t ∈ Set.Icc a b}, U t := by
    rintro z ⟨t, ht, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (by linarith [hr t ht])⟩
  obtain ⟨S, hScov⟩ := hcomp.elim_finite_subcover U hopen hcov
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rcases hne with ⟨z, hz⟩
    have hz' := hScov hz
    simp [h] at hz'
  classical
  let T : Finset ℝ := S.image Subtype.val
  have hTne : T.Nonempty := hSne.image _
  let η : ℝ := T.inf' hTne fun t ↦ r t / 4
  have hTsub : ∀ t ∈ T, t ∈ Set.Icc a b := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨s, _, rfl⟩
    exact s.2
  have hη : 0 < η := (Finset.lt_inf'_iff hTne).mpr fun t ht ↦ by linarith [hr t (hTsub t ht)]
  refine ⟨T, η, hη, hTsub, fun z hz ↦ ?_⟩
  rw [complexNbhd, Set.mem_ofPred_eq, Metric.infDist_lt_iff hne] at hz
  rcases hz with ⟨w, hw, hzw⟩
  have hw' := hScov hw
  simp only [Set.mem_iUnion, exists_prop] at hw'
  rcases hw' with ⟨s, hsS, hws⟩
  have hsT : s.1 ∈ T := Finset.mem_image_of_mem _ hsS
  have hη_le : η ≤ r s.1 / 4 := Finset.inf'_le (fun t ↦ r t / 4) hsT
  refine Set.mem_iUnion.mpr ⟨s.1, Set.mem_iUnion.mpr ⟨hsT, ?_⟩⟩
  rw [Metric.mem_closedBall]
  calc dist z (s.1 : ℂ) ≤ dist z w + dist w (s.1 : ℂ) := dist_triangle z w (s.1 : ℂ)
    _ ≤ η + r s.1 / 4 := add_le_add hzw.le (Metric.mem_ball.mp hws).le
    _ ≤ r s.1 / 2 := by linarith

/-- Finite intersection of high-probability events under `rrgMeasure d n` has probability `→ 1`. -/
theorem tendsto_rrg_biInter_of_finset {d : ℕ} (hd : 3 ≤ d) {ι : Type*} (T : Finset ι)
    {A : ι → ∀ n, Set (SimpleGraph (Fin n))}
    (hA : ∀ t ∈ T, Tendsto (fun n ↦ (rrgMeasure d n).real (A t n)) (admissibleFilter d) (𝓝 1)) :
    Tendsto (fun n ↦ (rrgMeasure d n).real (⋂ t ∈ T, A t n)) (admissibleFilter d) (𝓝 1) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [isProbabilityMeasure_rrgMeasure_ev hd] with n _
    simp [probReal_univ]
  | insert a s has ih =>
    have ha := hA a (Finset.mem_insert_self a s)
    have hs := ih fun t ht ↦ hA t (Finset.mem_insert_of_mem ht)
    have hlow : Tendsto (fun n ↦
        (rrgMeasure d n).real (A a n) + (rrgMeasure d n).real (⋂ t ∈ s, A t n) - 1)
        (admissibleFilter d) (𝓝 1) := by
      simpa using (ha.add hs).sub_const 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [isProbabilityMeasure_rrgMeasure_ev hd] with n _
      let U := A a n
      let V := ⋂ t ∈ s, A t n
      have heq : (⋂ t ∈ insert a s, A t n) = U ∩ V := by
        ext G; simp [U, V]
      rw [heq]
      have hU := measureReal_add_measureReal_compl (μ := rrgMeasure d n) (s := U)
        (Set.toFinite _).measurableSet
      have hV := measureReal_add_measureReal_compl (μ := rrgMeasure d n) (s := V)
        (Set.toFinite _).measurableSet
      have hUV := measureReal_add_measureReal_compl (μ := rrgMeasure d n) (s := U ∩ V)
        (Set.toFinite _).measurableSet
      rw [probReal_univ] at hU hV hUV
      have hunion : (rrgMeasure d n).real (U ∩ V)ᶜ ≤
          (rrgMeasure d n).real Uᶜ + (rrgMeasure d n).real Vᶜ := by
        rw [Set.compl_inter]; exact measureReal_union_le Uᶜ Vᶜ
      linarith
    · filter_upwards [isProbabilityMeasure_rrgMeasure_ev hd] with n _
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- **Compact-interval zero-free sleeve gluing (Section 5.4)**: if for every `t ∈ [a, b]` there is
`r > 0` such that `F n G` is zero-free on `closedBall (t : ℂ) (r / 2)` with probability `→ 1`
under `rrgMeasure d n`, then there exists a uniform sleeve width `η > 0` such that `F n G` is
zero-free on `complexNbhd (realIccC a b) η` with probability `→ 1`. -/
theorem zero_free_sleeve_of_pointwise {d : ℕ} (hd : 3 ≤ d) {a b : ℝ} (hab : a ≤ b)
    (F : ∀ n, SimpleGraph (Fin n) → ℂ → ℂ)
    (hpt : ∀ t ∈ Set.Icc a b, ∃ r > 0,
      Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (t : ℂ) (r / 2), F n G z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ z ∈ complexNbhd (realIccC a b) η, F n G z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
  classical
  let r : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc a b then (hpt t ht).choose else 1
  have hr_pos : ∀ t ∈ Set.Icc a b, 0 < r t := fun t ht ↦ by
    simpa only [r, ht, ↓reduceDIte] using (hpt t ht).choose_spec.1
  have hr_lim : ∀ t ∈ Set.Icc a b,
      Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (t : ℂ) (r t / 2), F n G z ≠ 0})
        (admissibleFilter d) (𝓝 1) := fun t ht ↦ by
    simpa only [r, ht, ↓reduceDIte] using (hpt t ht).choose_spec.2
  obtain ⟨T, η, hη, hTsub, hcov⟩ := heine_borel_complexNbhd_cover hab hr_pos
  refine ⟨η, hη, ?_⟩
  have hinter := tendsto_rrg_biInter_of_finset hd T
    (A := fun t n ↦ {G : SimpleGraph (Fin n) |
      ∀ z ∈ Metric.closedBall (t : ℂ) (r t / 2), F n G z ≠ 0})
    (fun t ht ↦ hr_lim t (hTsub t ht))
  refine tendsto_rrg_of_subset hd (fun n G hG z hz ↦ ?_) hinter
  have hz' := hcov hz
  simp only [Set.mem_iUnion, exists_prop] at hz'
  rcases hz' with ⟨t, htT, hzt⟩
  simp only [Set.mem_iInter] at hG
  exact hG t htT z hzt

/-- Variant of `zero_free_sleeve_of_pointwise` taking pointwise zero-freeness on open balls
`Metric.ball (t : ℂ) r`. -/
theorem zero_free_sleeve_of_pointwise_ball {d : ℕ} (hd : 3 ≤ d) {a b : ℝ} (hab : a ≤ b)
    (F : ∀ n, SimpleGraph (Fin n) → ℂ → ℂ)
    (hpt : ∀ t ∈ Set.Icc a b, ∃ r > 0,
      Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball (t : ℂ) r, F n G z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ z ∈ complexNbhd (realIccC a b) η, F n G z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
  refine zero_free_sleeve_of_pointwise hd hab F fun t ht ↦ ?_
  obtain ⟨r, hr, hlim⟩ := hpt t ht
  refine ⟨r, hr, tendsto_rrg_of_subset hd
    (A := fun n ↦ {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball (t : ℂ) r, F n G z ≠ 0})
    (fun n G hG z hz ↦ hG z (Metric.closedBall_subset_ball (by linarith) hz)) hlim⟩

/-- **Deterministic hardcore endpoint zero-freeness in `α`-coordinates (from Lemma 5.7)**:
for `d ≥ 2`, there exists `r₀ ∈ (0, 1/2)` such that for every finite simple graph `G` of maximum
degree at most `d` and every `z ∈ closedBall 0 r₀`, `1 - 2z ≠ 0` and `hardcoreZ d G z ≠ 0`. -/
theorem hardcoreZ_endpoint_zero_free {d : ℕ} (hd : 2 ≤ d) :
    ∃ r₀ > 0, r₀ < 1 / 2 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        (∀ v : V, (G.neighborSet v).ncard ≤ d) →
        ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, 1 - 2 * z ≠ 0 ∧ hardcoreZ d G z ≠ 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  have hR_pos : 0 < ((d - 1 : ℝ) ^ (d - 1)) / (d : ℝ) ^ d := by positivity
  have hcont : ContinuousAt (hardcoreFugacity d) (0 : ℂ) := by
    unfold hardcoreFugacity
    refine ContinuousAt.div ?_ ?_ (by norm_num)
    · exact continuousAt_id.mul ((continuousAt_const.sub continuousAt_id).pow _)
    · exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow _
  have h0 : hardcoreFugacity d (0 : ℂ) = 0 := by simp [hardcoreFugacity]
  have hball : Metric.ball (0 : ℂ) (((d - 1 : ℝ) ^ (d - 1)) / (d : ℝ) ^ d) ∈
      𝓝 (hardcoreFugacity d 0) := by
    rw [h0]; exact Metric.ball_mem_nhds 0 hR_pos
  rcases Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hball) with ⟨r, hr, hrsub⟩
  let r₀ : ℝ := min (r / 2) (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr) (by norm_num)
  have hr₀_lt : r₀ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨r₀, hr₀_pos, hr₀_lt, fun G hdeg z hz ↦ ?_⟩
  have hzr : z ∈ Metric.ball (0 : ℂ) r := by
    have hle : r₀ ≤ r / 2 := min_le_left _ _
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]; linarith
  have hlam : ‖hardcoreFugacity d z‖ < ((d - 1 : ℝ) ^ (d - 1)) / (d : ℝ) ^ d := by
    simpa [Metric.mem_ball, dist_zero_right] using hrsub hzr
  have h1m2 : 1 - 2 * z ≠ 0 := by
    have hnorm : ‖z‖ ≤ 1 / 4 := by
      have := Metric.mem_closedBall.mp hz
      rw [dist_zero_right] at this
      exact this.trans (min_le_right _ _)
    intro h0
    have h2z : ‖2 * z‖ = 1 := by
      have : 2 * z = 1 := by linear_combination -h0
      rw [this, norm_one]
    rw [norm_mul, Complex.norm_ofNat] at h2z
    linarith
  exact ⟨h1m2, by
    rw [hardcoreZ_eq_hardcoreFugacityZ]
    exact hardcore_endpoint_zero_free G hd hdeg hlam⟩

/-- **Hardcore sleeve gluing with Lemma 5.7 endpoint**: for `d ≥ 3` and `0 < α_hi < 1/2`, pointwise
`whp` zero-freeness of `hardcoreZ d G` on nontrivial points `t ∈ (0, α_hi]` glues with Lemma 5.7
at `t = 0` to a uniform sleeve `complexNbhd (realIccC 0 α_hi) η` with `η ≤ (1/2 - α_hi) / 2` on
which both `hardcoreZ d G` and `hardcoreNormalizedPoly G d` are zero-free with probability `→ 1`. -/
theorem hardcore_zero_free_sleeve_of_pointwise {d : ℕ} (hd : 3 ≤ d) {α_hi : ℝ}
    (hα_pos : 0 < α_hi) (hα_half : α_hi < 1 / 2)
    (hpt : ∀ t ∈ Set.Ioc 0 α_hi, ∃ r > 0,
      Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (t : ℂ) (r / 2), hardcoreZ d G z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ η > 0, η ≤ (1 / 2 - α_hi) / 2 ∧
      Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ z ∈ complexNbhd (realIccC 0 α_hi) η, hardcoreZ d G z ≠ 0})
        (admissibleFilter d) (𝓝 1) ∧
      Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ z ∈ complexNbhd (realIccC 0 α_hi) η,
          ((hardcoreNormalizedPoly G d).map (algebraMap ℚ ℂ)).eval z ≠ 0})
        (admissibleFilter d) (𝓝 1) := by
  obtain ⟨r₀, hr₀, _, hend⟩ := hardcoreZ_endpoint_zero_free (d := d) (by omega)
  have hfull : ∀ t ∈ Set.Icc 0 α_hi, ∃ r > 0,
      Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (t : ℂ) (r / 2), hardcoreZ d G z ≠ 0})
        (admissibleFilter d) (𝓝 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · refine ⟨2 * r₀, by linarith, ?_⟩
      refine tendsto_rrg_of_subset hd (fun n G hG z hz ↦ ?_)
        (rrgMeasure_real_prescribedDegreeSet_ev hd)
      have hdeg : ∀ v : Fin n, (G.neighborSet v).ncard ≤ d := fun v ↦
        (SimpleGraph.mem_prescribedDegreeSet.mp hG v).le
      have hz' : z ∈ Metric.closedBall (0 : ℂ) r₀ := by
        simpa [show 2 * r₀ / 2 = r₀ by ring] using hz
      exact (hend G hdeg z hz').2
    · exact hpt t ⟨ht_pos, ht.2⟩
  obtain ⟨η₀, hη₀, hlim₀⟩ := zero_free_sleeve_of_pointwise hd hα_pos.le
    (fun _ G z ↦ hardcoreZ d G z) hfull
  let η : ℝ := min η₀ ((1 / 2 - α_hi) / 2)
  have hη_pos : 0 < η := lt_min hη₀ (by linarith)
  have hη_le : η ≤ (1 / 2 - α_hi) / 2 := min_le_right _ _
  have hsub_nbhd : complexNbhd (realIccC 0 α_hi) η ⊆ complexNbhd (realIccC 0 α_hi) η₀ :=
    fun z hz ↦ by
      change Metric.infDist z (realIccC 0 α_hi) < η₀
      exact lt_of_lt_of_le hz (min_le_left _ _)
  have hlimZ : Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ complexNbhd (realIccC 0 α_hi) η, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
    tendsto_rrg_of_subset hd
      (A := fun n ↦ {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC 0 α_hi) η₀, hardcoreZ d G z ≠ 0})
      (fun n G hG z hz ↦ hG z (hsub_nbhd hz)) hlim₀
  have hlimP : Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ complexNbhd (realIccC 0 α_hi) η,
        ((hardcoreNormalizedPoly G d).map (algebraMap ℚ ℂ)).eval z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
    refine tendsto_rrg_of_subset hd (fun n G hG z hz ↦ ?_) hlimZ
    have hne : (realIccC 0 α_hi).Nonempty := ⟨(0 : ℂ), 0, ⟨le_rfl, hα_pos.le⟩, rfl⟩
    rcases (Metric.infDist_lt_iff hne).mp hz with ⟨w, ⟨t, ht, rfl⟩, hzw⟩
    have hre : z.re < 1 / 2 := by
      have habs : |z.re - t| ≤ dist z (t : ℂ) := by
        rw [Complex.dist_eq]
        simpa using Complex.abs_re_le_norm (z - (t : ℂ))
      linarith [(abs_le.mp habs).2, ht.2]
    have h1m2 : 1 - 2 * z ≠ 0 := by
      intro h0
      have hre0 := congrArg Complex.re h0
      simp at hre0; linarith
    rw [hardcoreNormalizedPoly_eval_complex G d h1m2]
    exact mul_ne_zero (pow_ne_zero _ h1m2) (hG z hz)
  exact ⟨η, hη_pos, hη_le, hlimZ, hlimP⟩

/-- **Deterministic Potts endpoint zero-freeness (from Lemma 5.7)**: for `d ≥ 1`, `q ≥ 2`, any
finite simple graph `G` of maximum degree at most `d`, and `‖β - 1‖ < 0.35 / d`,
`pottsPartitionFn G q β ≠ 0`. -/
theorem pottsPartitionFn_endpoint_zero_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ d) {β : ℂ} (hβ : ‖β - 1‖ < (0.35 : ℝ) / (d : ℝ)) :
    pottsPartitionFn G q β ≠ 0 := by
  rw [pottsPartitionFn_eq_pottsZ]
  exact potts_endpoint_zero_free G hd hq hdeg hβ

/-- Coordinate-change zero-freeness transfer for `pottsNormalizedPoly G q`: if `pottsPartitionFn`
is zero-free on `complexNbhd (realIccC β_lo 1) η` and `β ∈ [β_lo, 1]`, then
`pottsNormalizedPoly G q` is zero-free on `complexNbhd (realIccC 0 (1 - β)) η`. -/
theorem pottsNormalizedPoly_zero_free_of_pottsPartitionFn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q) {β_lo β η : ℝ} (hβ_lo : β_lo ≤ β) (hβ1 : β ≤ 1)
    (hZF : ∀ z ∈ complexNbhd (realIccC β_lo 1) η, pottsPartitionFn G q z ≠ 0) :
    ∀ u ∈ complexNbhd (realIccC 0 (1 - β)) η,
      ((pottsNormalizedPoly G q).map (algebraMap ℚ ℂ)).eval u ≠ 0 := by
  intro u hu
  have hne : (realIccC 0 (1 - β)).Nonempty := ⟨(0 : ℂ), 0, ⟨le_rfl, by linarith⟩, rfl⟩
  rcases (Metric.infDist_lt_iff hne).mp hu with ⟨w, ⟨s, hs, rfl⟩, huw⟩
  have hmem : 1 - u ∈ complexNbhd (realIccC β_lo 1) η := by
    have hne' : (realIccC β_lo 1).Nonempty := ⟨(1 : ℂ), 1, ⟨hβ_lo.trans hβ1, le_rfl⟩, rfl⟩
    rw [complexNbhd, Set.mem_ofPred_eq, Metric.infDist_lt_iff hne']
    refine ⟨((1 - s : ℝ) : ℂ), ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩, ?_⟩
    have hdist : dist (1 - u) ((1 - s : ℝ) : ℂ) = dist u (s : ℂ) := by
      rw [Complex.dist_eq, Complex.dist_eq, show (1 - u) - ((1 - s : ℝ) : ℂ) = -(u - (s : ℂ)) by
        push_cast; ring, norm_neg]
    rwa [hdist]
  rw [pottsNormalizedPoly_eval_complex G q u]
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))
    (hZF (1 - u) hmem)

/-- **Potts & coloring sleeve gluing with Lemma 5.7 endpoint**: for `d ≥ 3`, `q ≥ 2`, and
`0 ≤ β_lo ≤ 1`, pointwise `whp` zero-freeness of `pottsPartitionFn G q` on `[β_lo, 1)` glues with
Lemma 5.7 at `β = 1` to a uniform sleeve `complexNbhd (realIccC β_lo 1) η` on which
`pottsPartitionFn G q` is zero-free (and for every `β ∈ [β_lo, 1]`, `pottsNormalizedPoly G q` is
zero-free on `complexNbhd (realIccC 0 (1 - β)) η`) with probability `→ 1`. -/
theorem potts_zero_free_sleeve_of_pointwise {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {β_lo : ℝ} (hβ_le1 : β_lo ≤ 1)
    (hpt : ∀ t ∈ Set.Ico β_lo 1, ∃ r > 0,
      Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (t : ℂ) (r / 2), pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ η > 0,
      Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ complexNbhd (realIccC β_lo 1) η, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1) ∧
      ∀ β ∈ Set.Icc β_lo 1, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ u ∈ complexNbhd (realIccC 0 (1 - β)) η,
          ((pottsNormalizedPoly G q).map (algebraMap ℚ ℂ)).eval u ≠ 0})
        (admissibleFilter d) (𝓝 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfull : ∀ t ∈ Set.Icc β_lo 1, ∃ r > 0,
      Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (t : ℂ) (r / 2), pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | ht_lt
    · refine ⟨(0.35 : ℝ) / (d : ℝ), by positivity, ?_⟩
      refine tendsto_rrg_of_subset hd (fun n G hG z hz ↦ ?_)
        (rrgMeasure_real_prescribedDegreeSet_ev hd)
      have hdeg : ∀ v : Fin n, (G.neighborSet v).ncard ≤ d := fun v ↦
        (SimpleGraph.mem_prescribedDegreeSet.mp hG v).le
      have hnorm : ‖z - 1‖ < (0.35 : ℝ) / (d : ℝ) := by
        have := Metric.mem_closedBall.mp hz
        rw [Complex.dist_eq, Complex.ofReal_one] at this
        have hpos : (0 : ℝ) < (0.35 : ℝ) / (d : ℝ) := by positivity
        linarith
      exact pottsPartitionFn_endpoint_zero_free G (by omega) hq hdeg hnorm
    · exact hpt t ⟨ht.1, ht_lt⟩
  obtain ⟨η, hη, hlim⟩ := zero_free_sleeve_of_pointwise hd hβ_le1
    (fun _ G z ↦ pottsPartitionFn G q z) hfull
  refine ⟨η, hη, hlim, fun β hβ ↦ ?_⟩
  exact tendsto_rrg_of_subset hd
    (fun n G hG ↦ pottsNormalizedPoly_zero_free_of_pottsPartitionFn G (by omega) hβ.1 hβ.2 hG)
    hlim

end SleeveGluing

/-! ### 3. Deterministic Polynomial-Time FPTAS Algorithms & Reductions (Lemmas 5.8–5.9) -/

section DeterministicFPTAS

open BitCounting

private lemma scale_approx {z y t ε : ℝ} (ht : 0 < t)
    (h : (1 - ε) * (t * z) ≤ y ∧ y ≤ (1 + ε) * (t * z)) :
    (1 - ε) * z ≤ t⁻¹ * y ∧ t⁻¹ * y ≤ (1 + ε) * z := by
  constructor
  · calc (1 - ε) * z = t⁻¹ * ((1 - ε) * (t * z)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h.1 (by positivity)
  · calc _ ≤ t⁻¹ * ((1 + ε) * (t * z)) := mul_le_mul_of_nonneg_left h.2 (by positivity)
      _ = (1 + ε) * z := by field_simp

private lemma exact_approx {x y ε : ℝ} (he : 0 < ε) (h : 0 ≤ x ∧ x = y) :
    (1 - ε) * y ≤ x ∧ x ≤ (1 + ε) * y := by
  rw [← h.2]
  constructor <;> nlinarith [mul_nonneg he.le h.1]

/-- If the graph order fits within the Taylor order, the machine returns the exact
partition function. No regularity or zero-free region is needed in this case. -/
theorem hardcoreCountAlg_exact (d k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (α ε : ℚ) (hα : 0 ≤ (α : ℝ)) (hu : (α : ℝ) < 1 / 2)
    (hn : n ≤ BitCounting.degree (degreeFactor k) (d * n + 1) (precision ε)) :
    let y := (hardcoreCountAlg d k (matrixBits G) α ε : ℝ)
    0 ≤ y ∧ y = (hardcoreZ d G ((α : ℝ) : ℂ)).re := by
  let t := α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d
  have ht : 0 ≤ (t : ℝ) := by
    have h1 : 0 < 1 - (α : ℝ) := by linarith
    have h2 : 0 < 1 - 2 * (α : ℝ) := by linarith
    dsimp only [t]
    push_cast
    positivity
  have hz : hardcoreZ d G ((α : ℝ) : ℂ) =
      (((hardcoreFugacityZ G t : ℚ) : ℝ) : ℂ) := by
    rw [hardcoreZ_eq_hardcoreFugacityZ]
    simp only [hardcoreFugacityZ, SimpleGraph.mvIndependenceEval_def, Finset.prod_const,
      hardcoreFugacity, t]
    push_cast
    rfl
  simp only [hardcoreCountAlg, hcAtPrecision, matrixBits_order, hn, ↓reduceIte, min_eq_right hn,
    hcDirect_spec, hz, Complex.ofReal_re]
  refine ⟨?_, rfl⟩
  change 0 ≤ ((hardcoreFugacityZ G t : ℚ) : ℝ)
  rw [hardcoreFugacityZ, SimpleGraph.mvIndependenceEval_def, Rat.cast_sum]
  exact Finset.sum_nonneg fun I _ => by rw [Finset.prod_const, Rat.cast_pow]; positivity

/-- Direct evaluation is exact for every small graph and also at the endpoint `β = 1`.
It includes proper colorings, even when the graph has none. -/
theorem pottsCountAlg_exact (d q k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (β ε : ℚ) (hβ : 0 ≤ (β : ℝ))
    (h : β = 1 ∨ n ≤ BitCounting.degree (degreeFactor k) (d * n + 1) (precision ε)) :
    let y := (pottsCountAlg d q k (matrixBits G) β ε : ℝ)
    0 ≤ y ∧ y = (pottsPartitionFn G q ((β : ℝ) : ℂ)).re := by
  by_cases hb : β = 1
  · subst β
    simp only [pottsCountAlg, pottsAtPrecision, matrixBits_order, ↓reduceIte, Rat.cast_pow,
      Rat.cast_natCast, pottsPartitionFn, Rat.cast_one, Complex.ofReal_one, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact ⟨by positivity, rfl⟩
  have hn := h.resolve_left hb
  have hz : pottsPartitionFn G q ((β : ℝ) : ℂ) = (((pottsZ G q β : ℚ) : ℝ) : ℂ) := by
    rw [pottsPartitionFn_eq_pottsZ]
    simp only [pottsZ]
    push_cast
    rfl
  simp only [pottsCountAlg, pottsAtPrecision, matrixBits_order, hb, hn, ↓reduceIte,
    min_eq_right hn, pottsDirect_spec, hz, Complex.ofReal_re, eq_self, and_true]
  rw [pottsZ, Rat.cast_sum]
  exact Finset.sum_nonneg fun σ _ => by rw [Rat.cast_pow]; positivity

/-- Deterministic approximation from a zero-free normalized hardcore polynomial.
The same machine handles every rational parameter in the indicated range. -/
theorem hardcore_fptas_of_zero_free {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    let k := RationalSleeve.index η
    FPTASTime (hardcoreCountAlg d k) ∧
      ∀ α : ℚ, 0 < (α : ℝ) → (α : ℝ) < 1 / 2 →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ u : Fin n, G.degree u ≤ d) → ∀ ε : ℚ, 0 < (ε : ℝ) → (ε : ℝ) < 1 →
        (∀ z ∈ complexNbhd (realIccC 0 (α : ℝ)) η,
          ((hardcoreNormalizedPoly G d).map (algebraMap ℚ ℂ)).eval z ≠ 0) →
        let res := (hardcoreCountAlg d k (matrixBits G) α ε : ℝ)
        (1 - (ε : ℝ)) * (hardcoreZ d G ((α : ℝ) : ℂ)).re ≤ res ∧
        res ≤ (1 + (ε : ℝ)) * (hardcoreZ d G ((α : ℝ) : ℂ)).re := by
  intro k
  have hp := plan_correct hη
  refine ⟨hardcore_time d k, fun α hα0 hα n G _ hdeg ε he he1 hnz => ?_⟩
  let N := d * n + 1
  let m := BitCounting.degree (degreeFactor k) N (precision ε)
  by_cases hn : n ≤ m
  · exact exact_approx he (hardcoreCountAlg_exact d k G α ε hα0.le hα hn)
  have hdg : (hardcoreNormalizedPoly G d).natDegree ≤ N :=
    (hardcoreNormalizedPoly_natDegree_le G hd).trans (by simp [N])
  have h := hp N (Nat.succ_pos _) α hα0 (by linarith) ε he he1 (hardcoreNormalizedPoly G d)
    hdg (hardcoreNormalizedPoly_eval_zero G d) hnz
    (hcCoeffs d (matrixBits G) m (budget d 2 m)) (fun _ hj => hcCoeffs_spec G hdeg le_rfl hj)
  have ht : 0 < 1 - 2 * (α : ℝ) := by linarith
  rw [hardcoreNormalizedPoly_eval_real G d ht.ne', Fintype.card_fin] at h
  simp only [hardcoreCountAlg, hcAtPrecision, matrixBits_order]
  rw [ite_eq_right hn, Rat.cast_mul, Rat.cast_inv, Rat.cast_pow, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_one, Rat.cast_ofNat]
  exact scale_approx (pow_pos ht _) h

/-- The corresponding reduction directly from the hardcore partition function. -/
theorem hardcore_fptas_of_hardcoreZ_zero_free {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    let k := RationalSleeve.index η
    FPTASTime (hardcoreCountAlg d k) ∧
      ∀ α : ℚ, 0 < (α : ℝ) → (α : ℝ) + η ≤ 1 / 2 →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ u : Fin n, G.degree u ≤ d) → ∀ ε : ℚ, 0 < (ε : ℝ) → (ε : ℝ) < 1 →
        (∀ z ∈ complexNbhd (realIccC 0 (α : ℝ)) η, hardcoreZ d G z ≠ 0) →
        let res := (hardcoreCountAlg d k (matrixBits G) α ε : ℝ)
        (1 - (ε : ℝ)) * (hardcoreZ d G ((α : ℝ) : ℂ)).re ≤ res ∧
        res ≤ (1 + (ε : ℝ)) * (hardcoreZ d G ((α : ℝ) : ℂ)).re := by
  intro k
  obtain ⟨ht, hF⟩ := hardcore_fptas_of_zero_free hd hη
  refine ⟨ht, fun α hα0 hαη n G _ hdeg ε hε0 hε1 hZF => ?_⟩
  refine hF α hα0 (by linarith) n G hdeg ε hε0 hε1 fun z hz => ?_
  have hne : (realIccC 0 (α : ℝ)).Nonempty := ⟨(0 : ℂ), 0, ⟨le_rfl, hα0.le⟩, rfl⟩
  rcases (Metric.infDist_lt_iff hne).mp hz with ⟨w, ⟨t, ht, rfl⟩, hzw⟩
  have hre : z.re < 1 / 2 := by
    have habs : |z.re - t| ≤ dist z (t : ℂ) := by
      rw [Complex.dist_eq]; simpa using Complex.abs_re_le_norm (z - (t : ℂ))
    linarith [(abs_le.mp habs).2, ht.2]
  have h1m2 : 1 - 2 * z ≠ 0 := by
    intro h0; have hre0 := congrArg Complex.re h0; simp at hre0; linarith
  rw [hardcoreNormalizedPoly_eval_complex G d h1m2]
  exact mul_ne_zero (pow_ne_zero _ h1m2) (hZF z hz)

/-- Deterministic approximation for all Potts parameters, including the proper colouring case
and the exactly evaluable endpoint `β = 1`. -/
theorem potts_fptas_of_zero_free {d q : ℕ} (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) :
    let k := RationalSleeve.index η
    FPTASTime (pottsCountAlg d q k) ∧
      ∀ β : ℚ, 0 ≤ (β : ℝ) → (β : ℝ) ≤ 1 →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ u : Fin n, G.degree u ≤ d) → ∀ ε : ℚ, 0 < (ε : ℝ) → (ε : ℝ) < 1 →
        (∀ z ∈ complexNbhd (realIccC (β : ℝ) 1) η, pottsPartitionFn G q z ≠ 0) →
        let res := (pottsCountAlg d q k (matrixBits G) β ε : ℝ)
        (1 - (ε : ℝ)) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re ≤ res ∧
        res ≤ (1 + (ε : ℝ)) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re := by
  intro k
  have hp := plan_correct hη
  have hq0 : 0 < q := by omega
  refine ⟨potts_time d hq0 k, fun β hβ0 hβ1 n G _ hdeg ε he he1 hnz => ?_⟩
  have hqp : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  let N := d * n + 1
  let m := BitCounting.degree (degreeFactor k) N (precision ε)
  by_cases h : β = 1 ∨ n ≤ m
  · exact exact_approx he (pottsCountAlg_exact d q k G β ε hβ0 h)
  obtain ⟨hb, hn⟩ := not_or.mp h
  let u : ℚ := 1 - β
  have hu : (u : ℝ) = 1 - (β : ℝ) := by simp [u]
  have hne : (β : ℝ) ≠ 1 := by exact_mod_cast hb
  have hdeg' : (pottsNormalizedPoly G q).natDegree ≤ N := by
    refine (pottsNormalizedPoly_natDegree_le G hdeg q).trans ?_
    rw [Fintype.card_fin]; dsimp only [N]; omega
  have hnz' := pottsNormalizedPoly_zero_free_of_pottsPartitionFn G (q := q) hq0 le_rfl hβ1 hnz
  rw [← hu] at hnz'
  have h := hp N (Nat.succ_pos _) u (by rw [hu]; exact sub_pos.mpr (lt_of_le_of_ne hβ1 hne))
    (by rw [hu]; linarith)
    ε he he1 (pottsNormalizedPoly G q) hdeg' (pottsNormalizedPoly_eval_zero G hq0) hnz'
    (pottsCoeffs q (matrixBits G) m (budget d q m))
    (fun _ hj => pottsCoeffs_spec G hdeg hq0 le_rfl hj)
  rw [hu, pottsNormalizedPoly_eval_real G q _, Fintype.card_fin] at h
  have hres := scale_approx (inv_pos.mpr hqp) h
  rw [inv_inv] at hres
  simp only [pottsCountAlg, pottsAtPrecision, hb, ↓reduceIte, matrixBits_order]
  rw [ite_eq_right hn, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  exact hres

end DeterministicFPTAS

/-! ### 4. High probability over the random regular graph -/

section WhpFPTAS

open BitCounting

/-- The integer reciprocal-width bound fixes a single machine. With probability tending
to one the same graph admits correct answers for every rational parameter and accuracy. -/
@[expose] def HardcoreFPTAS (d : ℕ) (upper : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧
    FPTASTime (hardcoreCountAlg d k) ∧
    Tendsto (fun n => (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | open scoped Classical in
        ∀ α : ℚ, 0 < (α : ℝ) → (α : ℝ) ≤ upper →
        ∀ ε : ℚ, 0 < (ε : ℝ) → (ε : ℝ) < 1 →
          let res := (hardcoreCountAlg d k (matrixBits G) α ε : ℝ)
          (1 - (ε : ℝ)) * (hardcoreZ d G ((α : ℝ) : ℂ)).re ≤ res ∧
          res ≤ (1 + (ε : ℝ)) * (hardcoreZ d G ((α : ℝ) : ℂ)).re})
      (admissibleFilter d) (𝓝 1)

/-- The same bit-complexity and accuracy guarantee for the Potts interval `[lower, 1]`.
Taking `lower = 0` includes proper colourings. Taking `q = 2` gives the Ising model. -/
@[expose] def PottsFPTAS (d q : ℕ) (lower : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧
    FPTASTime (pottsCountAlg d q k) ∧
    Tendsto (fun n => (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | open scoped Classical in
        ∀ β : ℚ, lower ≤ (β : ℝ) → (β : ℝ) ≤ 1 →
        ∀ ε : ℚ, 0 < (ε : ℝ) → (ε : ℝ) < 1 →
          let res := (pottsCountAlg d q k (matrixBits G) β ε : ℝ)
          (1 - (ε : ℝ)) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re ≤ res ∧
          res ≤ (1 + (ε : ℝ)) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re})
      (admissibleFilter d) (𝓝 1)

/-- Corollary 1.3 from Theorem 1.2. -/
theorem hardcore_whp_fptas_of_zero_free_sleeve {d : ℕ} (hd : 3 ≤ d)
    {δ η : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < alphaRSB d) (hη : 0 < η)
    (hZF : Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC 0 (alphaRSB d - δ)) η, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 1)) :
    HardcoreFPTAS d (alphaRSB d - δ) := by
  have hlt_half : alphaRSB d - δ < 1 / 2 := by linarith [alphaRSB_lt_half hd]
  let η' : ℝ := min η ((1 / 2 - (alphaRSB d - δ)) / 2)
  have hη'_pos : 0 < η' := lt_min hη (by linarith)
  obtain ⟨ht, hF⟩ := hardcore_fptas_of_hardcoreZ_zero_free (d := d) (by omega) hη'_pos
  refine ⟨RationalSleeve.index η', Nat.ceil_pos.mpr (by positivity), ht, ?_⟩
  have hinter := tendsto_rrg_biInter_of_finset hd ({true, false} : Finset Bool)
    (A := fun b n ↦ if b then
        SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)
      else
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ complexNbhd (realIccC 0 (alphaRSB d - δ)) η, hardcoreZ d G z ≠ 0})
    (fun b _ ↦ by
      cases b
      · simpa using hZF
      · simpa using rrgMeasure_real_prescribedDegreeSet_ev hd)
  refine tendsto_rrg_of_subset hd (fun n G hG ↦ ?_) hinter
  classical
  simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hG
  have hGdeg : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) :=
    by simpa using hG true (Or.inl rfl)
  have hGzf : ∀ z ∈ complexNbhd (realIccC 0 (alphaRSB d - δ)) η, hardcoreZ d G z ≠ 0 :=
    by simpa using hG false (Or.inr rfl)
  have hdeg : ∀ u : Fin n, G.degree u ≤ d := fun u ↦ by
    have h1 := SimpleGraph.mem_prescribedDegreeSet.mp hGdeg u
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at h1
    exact h1.le
  intro α hα0 hα_le ε hε0 hε1
  have hαη' : (α : ℝ) + η' ≤ 1 / 2 := by
    have : η' ≤ (1 / 2 - (alphaRSB d - δ)) / 2 := min_le_right _ _
    linarith
  refine hF α hα0 hαη' n G hdeg ε hε0 hε1 fun z hz ↦ hGzf z ?_
  have hne : (realIccC 0 (α : ℝ)).Nonempty := ⟨(0 : ℂ), 0, ⟨le_rfl, hα0.le⟩, rfl⟩
  rcases (Metric.infDist_lt_iff hne).mp hz with ⟨w, ⟨t, ht, rfl⟩, hzw⟩
  have hne' : (realIccC 0 (alphaRSB d - δ)).Nonempty := ⟨(0 : ℂ), 0, ⟨le_rfl, by linarith⟩, rfl⟩
  rw [complexNbhd, Set.mem_ofPred_eq, Metric.infDist_lt_iff hne']
  exact ⟨(t : ℂ), ⟨t, ⟨ht.1, ht.2.trans hα_le⟩, rfl⟩, lt_of_lt_of_le hzw (min_le_left _ _)⟩

/-- Corollary 1.5 from Theorem 1.4. -/
theorem potts_whp_fptas_of_zero_free_sleeve {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {β_lo η : ℝ} (hβ_lo0 : 0 ≤ β_lo) (hβ_lo1 : β_lo ≤ 1) (hη : 0 < η)
    (hZF : Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC β_lo 1) η, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1)) :
    PottsFPTAS d q β_lo := by
  obtain ⟨ht, hF⟩ := potts_fptas_of_zero_free (d := d) (q := q) hq hη
  refine ⟨RationalSleeve.index η, Nat.ceil_pos.mpr (by positivity), ht, ?_⟩
  have hinter := tendsto_rrg_biInter_of_finset hd ({true, false} : Finset Bool)
    (A := fun b n ↦ if b then
        SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)
      else
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ complexNbhd (realIccC β_lo 1) η, pottsPartitionFn G q z ≠ 0})
    (fun b _ ↦ by
      cases b
      · simpa using hZF
      · simpa using rrgMeasure_real_prescribedDegreeSet_ev hd)
  refine tendsto_rrg_of_subset hd (fun n G hG ↦ ?_) hinter
  classical
  simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hG
  have hGdeg : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) :=
    by simpa using hG true (Or.inl rfl)
  have hGzf : ∀ z ∈ complexNbhd (realIccC β_lo 1) η, pottsPartitionFn G q z ≠ 0 :=
    by simpa using hG false (Or.inr rfl)
  have hdeg : ∀ u : Fin n, G.degree u ≤ d := fun u ↦ by
    have h1 := SimpleGraph.mem_prescribedDegreeSet.mp hGdeg u
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at h1
    exact h1.le
  intro β hβ_lo hβ1 ε hε0 hε1
  have hβ0 : 0 ≤ (β : ℝ) := hβ_lo0.trans hβ_lo
  refine hF β hβ0 hβ1 n G hdeg ε hε0 hε1 fun z hz ↦ hGzf z ?_
  have hne : (realIccC (β : ℝ) 1).Nonempty := ⟨(1 : ℂ), 1, ⟨hβ1, le_rfl⟩, rfl⟩
  rcases (Metric.infDist_lt_iff hne).mp hz with ⟨w, ⟨t, ht, rfl⟩, hzw⟩
  have hne' : (realIccC β_lo 1).Nonempty := ⟨(1 : ℂ), 1, ⟨hβ_lo1, le_rfl⟩, rfl⟩
  rw [complexNbhd, Set.mem_ofPred_eq, Metric.infDist_lt_iff hne']
  exact ⟨(t : ℂ), ⟨t, ⟨hβ_lo.trans ht.1, ht.2⟩, rfl⟩, hzw⟩

/-- **Corollary 1.5(2) reduction (`cor:potts-counting` for proper `q`-colorings)**: specialization
of `potts_whp_fptas_of_zero_free_sleeve` to `β_lo = 0` (`q ≥ 3`), covering all rational `β ∈ [0, 1]`
and in particular proper `q`-colorings at `β = 0`. -/
theorem coloring_whp_fptas_of_zero_free_sleeve {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    {η : ℝ} (hη : 0 < η)
    (hZF : Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC 0 1) η, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1)) :
    PottsFPTAS d q 0 :=
  potts_whp_fptas_of_zero_free_sleeve hd (by omega) le_rfl zero_le_one hη hZF

/-- **Corollary 1.6 reduction (`cor:ising-zero`)**:
combining `ising_betaRSB_eq` (Eq. 5) with a `q = 2` Potts zero-free sleeve on
`complexNbhd (realIccC (betaRSB d 2 + δ) 1) η` gives zero-freeness of `isingPartitionFn` on
`complexNbhd (realIccC ((√(d - 1) - 1) / (√(d - 1) + 1) + δ) 1) η`. -/
theorem ising_zero_free_sleeve_of_potts {d : ℕ} (hd : 3 ≤ d)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 2 / (Real.sqrt ((d : ℝ) - 1) + 1))
    (hPotts : ∀ δ' : ℝ, 0 < δ' → δ' < 1 - betaRSB d 2 →
      ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ complexNbhd (realIccC (betaRSB d 2 + δ') 1) η, pottsPartitionFn G 2 z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC
          ((Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) + δ) 1) η,
          isingPartitionFn G z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
  have heq := ising_betaRSB_eq hd
  have hden : 0 < Real.sqrt ((d : ℝ) - 1) + 1 := by
    have : 0 ≤ Real.sqrt ((d : ℝ) - 1) := Real.sqrt_nonneg _
    linarith
  have h1m : 1 - betaRSB d 2 = 2 / (Real.sqrt ((d : ℝ) - 1) + 1) := by
    rw [heq]; field_simp [hden.ne']; ring
  obtain ⟨η, hη, hlim⟩ := hPotts δ hδ_pos (by linarith)
  rw [heq] at hlim
  exact ⟨η, hη, hlim⟩

/-- Corollary 1.7 follows by specializing the Potts algorithm to two spins. -/
theorem ising_whp_fptas_of_zero_free_sleeve {d : ℕ} (hd : 3 ≤ d)
    {δ η : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 2 / (Real.sqrt ((d : ℝ) - 1) + 1)) (hη : 0 < η)
    (hZF : Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC (betaRSB d 2 + δ) 1) η, pottsPartitionFn G 2 z ≠ 0})
      (admissibleFilter d) (𝓝 1)) :
    PottsFPTAS d 2 ((Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) + δ) := by
  have heq := ising_betaRSB_eq hd
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hs1 : 1 < Real.sqrt ((d : ℝ) - 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hβ_lo0 : 0 ≤ (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) + δ :=
    add_nonneg (div_nonneg (by linarith) (by linarith)) hδ_pos.le
  have hβ_lo1 : (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) + δ ≤ 1 := by
    have h1 : 1 - (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) =
        2 / (Real.sqrt ((d : ℝ) - 1) + 1) := by
      field_simp [show Real.sqrt ((d : ℝ) - 1) + 1 ≠ 0 by linarith]; ring
    linarith
  rw [heq] at hZF
  exact potts_whp_fptas_of_zero_free_sleeve hd (le_refl 2) hβ_lo0 hβ_lo1 hη hZF

end WhpFPTAS

end Papers.arxiv_2610_40510
