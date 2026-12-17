module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Properties of Replica-Symmetric Measures and Overlap Characterization

Formalizes Section 4.3 (**Lemma 4.18**, `rs_overlap_characterization`) and Appendix A.1
(**Lemma A.1**, `rs_measure_properties`, together with Eq. `state_partition_marginals_bound`) of
Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2), along with bridges to `gibbsProb` and `IsReplicaSymmetric` under
`rrgMeasure d n` from `SpinModels.lean`.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Core Definitions: Spin PMFs, Covariance Matrix, Operator Norm, Overlaps, Marginals -/

section RSMeasureDefs

/-- Predicate asserting that `ν : (V → Ω) → ℝ` is a probability mass function on `V → Ω`. -/
@[expose] def IsSpinPMF {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (ν : (V → Ω) → ℝ) : Prop := (∀ σ, 0 ≤ ν σ) ∧ ∑ σ : V → Ω, ν σ = 1

/-- Expectation `𝔼_ν[f]` of a real-valued observable `f` under a spin PMF `ν`. -/
@[expose] def spinExpect {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (ν : (V → Ω) → ℝ) (f : (V → Ω) → ℝ) : ℝ := ∑ σ : V → Ω, ν σ * f σ

/-- Variance `Var_ν(f) = 𝔼_ν[(f - 𝔼_ν[f])²]` under a spin PMF `ν`. -/
@[expose] def spinVar {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (ν : (V → Ω) → ℝ) (f : (V → Ω) → ℝ) : ℝ := ∑ σ : V → Ω, ν σ * (f σ - spinExpect ν f) ^ 2

/-- Covariance `Cov_ν(f, 1_{σ_v = a})` between an observable `f` and a spin indicator. -/
@[expose] def spinCovFn {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    (ν : (V → Ω) → ℝ) (f : (V → Ω) → ℝ) (x : V × Ω) : ℝ :=
  ∑ σ : V → Ω,
    ν σ * (f σ - spinExpect ν f) * ((if σ x.1 = x.2 then (1 : ℝ) else 0) - marginal1 ν x.1 x.2)

/-- Entry `Σ_ν((u, a), (v, b)) = ν_{u,v}(a, b) - ν_u(a) ν_v(b)` of the indicator covariance matrix
of `ν` on `V × Ω`. -/
@[expose] def spinCov {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    (ν : (V → Ω) → ℝ) (x y : V × Ω) : ℝ :=
  marginal2 ν x.1 y.1 x.2 y.2 - marginal1 ν x.1 x.2 * marginal1 ν y.1 y.2

/-- Squared Frobenius norm `‖Σ_ν‖_F² = ∑_{x, y ∈ V × Ω} Σ_ν(x, y)²`. -/
@[expose] def covFrobSq {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    (ν : (V → Ω) → ℝ) : ℝ := ∑ x : V × Ω, ∑ y : V × Ω, (spinCov ν x y) ^ 2

/-- Variational (Rayleigh-quotient) operator norm `sup_{‖w‖₂ ≤ 1} wᵀ M w` of a real symmetric
positive semidefinite matrix `M : ι → ι → ℝ`. -/
@[expose] noncomputable def psdOpNorm {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ w : ι → ℝ, (∑ x : ι, w x ^ 2) ≤ 1 ∧ r = ∑ x : ι, ∑ y : ι, w x * M x y * w y}

/-- Operator norm `‖Σ_ν‖_op` of the spin-indicator covariance matrix `Σ_ν`. -/
@[expose] noncomputable def covOpNorm {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (ν : (V → Ω) → ℝ) : ℝ := psdOpNorm (spinCov ν)

/-- Average pairwise total-variation correlation `n⁻² ∑_{u < v} d_TV(ν_{u,v}, ν_u ⊗ ν_v)` of a
single spin PMF `ν` on `Fin n → Ω`. -/
@[expose] noncomputable def avgPairTVOf {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : (Fin n → Ω) → ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v),
    pairCorrelationTV ν u v

/-- Empirical two-replica overlap matrix `ρ_{ab}(σ, τ) = |V|⁻¹ ∑_v 1_{σ_v = a ∧ τ_v = b}`. -/
@[expose] noncomputable def empiricalOverlap {V Ω : Type*} [Fintype V] [DecidableEq Ω]
    (σ τ : V → Ω) (a b : Ω) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ v : V, if σ v = a ∧ τ v = b then (1 : ℝ) else 0

/-- Trace of the empirical overlap matrix `tr ρ(σ, τ) = ∑_a ρ_{aa}(σ, τ)`. -/
@[expose] noncomputable def overlapTrace {V Ω : Type*} [Fintype V] [Fintype Ω] [DecidableEq Ω]
    (σ τ : V → Ω) : ℝ := ∑ a : Ω, empiricalOverlap σ τ a a

/-- `k`-vertex joint marginal `ν_{v₁, …, v_k}(a₁, …, a_k)` of `ν` at a tuple `vs : Fin k → V`. -/
@[expose] def marginalK {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    {k : ℕ} (ν : (V → Ω) → ℝ) (vs : Fin k → V) (as : Fin k → Ω) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : V → Ω => ∀ i : Fin k, σ (vs i) = as i), ν σ

/-- Product of single-site marginals `∏_{i=1}^k ν_{v_i}(a_i)` at a tuple `vs : Fin k → V`. -/
@[expose] def prodMarginal1 {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    {k : ℕ} (ν : (V → Ω) → ℝ) (vs : Fin k → V) (as : Fin k → Ω) : ℝ :=
  ∏ i : Fin k, marginal1 ν (vs i) (as i)

/-- Expected `k`-point factorization TV error averaged over independent uniform vertices
`v₁, …, v_k ∈ V`. -/
@[expose] noncomputable def avgKPointTV {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (ν : (V → Ω) → ℝ) (k : ℕ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) ^ k)) *
    ∑ vs : Fin k → V, tvDist (marginalK ν vs) (prodMarginal1 ν vs)

/-- Conditional single-site marginal `ν_v(a | E)` given an event `E : Finset (V → Ω)` (falling
back to `ν_v(a)` when `ν(E) = 0`). -/
@[expose] noncomputable def condMarginal1 {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (ν : (V → Ω) → ℝ) (E : Finset (V → Ω)) (v : V) (a : Ω) : ℝ :=
  if (∑ σ ∈ E, ν σ) = 0 then marginal1 ν v a
  else (∑ σ ∈ E.filter (fun σ : V → Ω => σ v = a), ν σ) / (∑ σ ∈ E, ν σ)

/-- Average single-site total-variation distance `|V|⁻¹ ∑_v d_TV(ν'_v, ν_v)` between two PMFs. -/
@[expose] noncomputable def avgMarginalTV {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (ν' ν : (V → Ω) → ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ v : V, tvDist (marginal1 ν' v) (marginal1 ν v)

/-- Coordinate restriction (pushforward marginal) of a spin PMF `ν` on `V → Ω` along an injection
`e : ι ↪ V`. -/
@[expose] def restrictSpinPMF {ι V Ω : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] [Fintype Ω] [DecidableEq Ω] (e : ι ↪ V) (ν : (V → Ω) → ℝ) (τ : ι → Ω) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : V → Ω => σ ∘ e = τ), ν σ

/-- Pairwise-decorrelation condition Eq. (20) (`eq:measure-pairwise-decorrelation`) for a sequence
of random probability measures `ν n` on `(α n, P n)` along a filter `l`. -/
@[expose] def HasPairwiseDecorrelation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    (P : ∀ n, Measure (α n)) (ν : ∀ n, α n → (Fin n → Ω) → ℝ) (l : Filter ℕ) : Prop :=
  Tendsto (fun n => ∫ ω, avgPairTVOf (ν n ω) ∂P n) l (𝓝 0)

end RSMeasureDefs

/-! ### 2. Deterministic Covariance, Operator-Norm, Overlap, Partition, and Tilt Bounds -/

section DeterministicBounds

private lemma tvDist_le_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) :
    tvDist p q ≤ 1 := by
  simp only [tvDist]
  have hle : ∑ x, |p x - q x| ≤ ∑ x, (p x + q x) :=
    Finset.sum_le_sum fun x _ => abs_le.mpr
      ⟨by linarith [hp0 x, hq0 x], by linarith [hp0 x, hq0 x]⟩
  rw [Finset.sum_add_distrib, hp1, hq1] at hle; linarith
private lemma sum_abs_le_sqrt_card_mul {α : Type*} [Fintype α] (f : α → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hsq : ∑ x, f x ^ 2 ≤ B) :
    ∑ x, |f x| ≤ Real.sqrt ((Fintype.card α : ℝ) * B) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) (fun _ => (1 : ℝ))
    (fun x => |f x|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  exact le_of_sq_le_sq (by
      rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hB)]
      exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))) (Real.sqrt_nonneg _)

section DetHelpers1
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
private lemma covFrobSq_nonneg (ν : (V → Ω) → ℝ) : 0 ≤ covFrobSq ν :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
private lemma marginal1_nonneg {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (u : V) (a : Ω) :
    0 ≤ marginal1 ν u a := Finset.sum_nonneg fun σ _ => hν.1 σ
private lemma sum_marginal1 {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (u : V) :
    (∑ a : Ω, marginal1 ν u a) = 1 := by
  simp only [marginal1]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : V → Ω => σ u) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), hν.2]
private lemma marginal2_nonneg {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (u v : V) (a b : Ω) :
    0 ≤ marginal2 ν u v a b := Finset.sum_nonneg fun σ _ => hν.1 σ
private lemma sum_marginal2 {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (u v : V) :
    (∑ p : Ω × Ω, marginal2 ν u v p.1 p.2) = 1 := by
  have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset (Ω × Ω)))
    (g := fun σ : V → Ω => (σ u, σ v)) (fun _ _ => Finset.mem_univ _) ν
  rw [hν.2] at h; rw [← h]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr (by ext σ; simp [Prod.ext_iff]) fun _ _ => rfl
private lemma abs_spinCov_le_one {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (x y : V × Ω) :
    |spinCov ν x y| ≤ 1 := by
  have h1 := marginal2_nonneg hν x.1 y.1 x.2 y.2
  have h2 : marginal2 ν x.1 y.1 x.2 y.2 ≤ 1 := (Finset.single_le_sum
    (f := fun p : Ω × Ω => marginal2 ν x.1 y.1 p.1 p.2)
    (fun p _ => marginal2_nonneg hν x.1 y.1 p.1 p.2) (Finset.mem_univ (x.2, y.2))).trans_eq
    (sum_marginal2 hν x.1 y.1)
  have hm1 : ∀ z : V × Ω, 0 ≤ marginal1 ν z.1 z.2 ∧ marginal1 ν z.1 z.2 ≤ 1 := fun z =>
    ⟨marginal1_nonneg hν z.1 z.2, (Finset.single_le_sum (fun b _ => marginal1_nonneg hν z.1 b)
      (Finset.mem_univ _)).trans_eq (sum_marginal1 hν z.1)⟩
  rw [spinCov, abs_le]; constructor <;> nlinarith [hm1 x, hm1 y]
private lemma spinCov_symm (ν : (V → Ω) → ℝ) (x y : V × Ω) : spinCov ν x y = spinCov ν y x := by
  simp only [spinCov, marginal2]
  rw [show Finset.univ.filter (fun σ : V → Ω => σ x.1 = x.2 ∧ σ y.1 = y.2) =
      Finset.univ.filter (fun σ : V → Ω => σ y.1 = y.2 ∧ σ x.1 = x.2) by ext σ; simp [and_comm],
    mul_comm]
private lemma pairCorrelationTV_symm (ν : (V → Ω) → ℝ) (u v : V) :
    pairCorrelationTV ν u v = pairCorrelationTV ν v u := by
  simp only [pairCorrelationTV, tvDist, Fintype.sum_prod_type]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    congrArg abs (spinCov_symm ν (u, a) (v, b))
private lemma pairCorrelationTV_nonneg (ν : (V → Ω) → ℝ) (u v : V) : 0 ≤ pairCorrelationTV ν u v :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
private lemma pairCorrelationTV_le_one {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (u v : V) :
    pairCorrelationTV ν u v ≤ 1 :=
  tvDist_le_one (fun p => marginal2_nonneg hν u v p.1 p.2) (sum_marginal2 hν u v)
    (fun p => mul_nonneg (marginal1_nonneg hν u p.1) (marginal1_nonneg hν v p.2))
    (by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, sum_marginal1 hν v, mul_one,
      sum_marginal1 hν u])

end DetHelpers1

private lemma avgPairTVOf_nonneg {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : (Fin n → Ω) → ℝ) : 0 ≤ avgPairTVOf ν :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => pairCorrelationTV_nonneg ν _ _)

private lemma avgPairTVOf_le_one {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ν : (Fin n → Ω) → ℝ} (hν : IsSpinPMF ν) : avgPairTVOf ν ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [avgPairTVOf]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [avgPairTVOf]
    have hsum : ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v),
        pairCorrelationTV ν u v ≤ (n : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun u _ => (Finset.sum_le_sum fun v _ =>
        pairCorrelationTV_le_one hν u v).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => zero_le_one)).trans_eq (by simp [sq])
    rw [one_div, inv_mul_le_iff₀ (sq_pos_of_pos hn_pos)]; linarith

/-- The ordered sum includes both orientations of every distinct pair and the diagonal. -/
theorem sum_pairCorrelationTV_le {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hn : 1 ≤ n) {ν : (Fin n → Ω) → ℝ} (hν : IsSpinPMF ν) :
    ∑ u : Fin n, ∑ v : Fin n, pairCorrelationTV ν u v ≤
      2 * (n : ℝ) ^ 2 * avgPairTVOf ν + n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsplit : ∑ u : Fin n, ∑ v : Fin n, pairCorrelationTV ν u v =
      2 * (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v),
        pairCorrelationTV ν u v) + ∑ u : Fin n, pairCorrelationTV ν u u := by
    simp_rw [show ∀ u : Fin n, ∑ v : Fin n, pairCorrelationTV ν u v =
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v), pairCorrelationTV ν u v) +
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => v < u), pairCorrelationTV ν u v) +
        pairCorrelationTV ν u u from fun u => by
      conv_lhs => arg 2; ext v; rw [show pairCorrelationTV ν u v =
        (if u < v then pairCorrelationTV ν u v else 0) +
        (if v < u then pairCorrelationTV ν u v else 0) +
        (if v = u then pairCorrelationTV ν u v else 0) by
        rcases lt_trichotomy u v with h | rfl | h
        · simp [h, not_lt.mpr h.le, h.ne']
        · simp
        · simp [h, not_lt.mpr h.le, h.ne]]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_filter], Finset.sum_add_distrib]
    rw [show ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => v < u),
        pairCorrelationTV ν u v = ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v),
          pairCorrelationTV ν u v by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
        by_cases h : v < u <;> simp [h, pairCorrelationTV_symm]]; ring
  have hdiag : ∑ u : Fin n, pairCorrelationTV ν u u ≤ (n : ℝ) :=
    (Finset.sum_le_sum fun u _ => pairCorrelationTV_le_one hν u u).trans_eq (by simp)
  rw [hsplit, avgPairTVOf, ← mul_assoc, ← mul_div_assoc, mul_one,
    mul_div_cancel_right₀ _ (sq_pos_of_pos hn_pos).ne']
  exact add_le_add_right hdiag _

/-- Upper bound on the normalized squared Frobenius norm `‖Σ_ν‖_F² / n²` in terms of the average
pairwise TV distance `avgPairTVOf ν` plus the diagonal `2 / n` error. -/
theorem covFrobSq_div_le_avgPairTVOf {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hn : 1 ≤ n) {ν : (Fin n → Ω) → ℝ} (hν : IsSpinPMF ν) :
    covFrobSq ν / ((n : ℝ) ^ 2) ≤ 4 * avgPairTVOf ν + 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle1 : covFrobSq ν ≤ 2 * ∑ u : Fin n, ∑ v : Fin n, pairCorrelationTV ν u v := by
    rw [show covFrobSq ν = ∑ u : Fin n, ∑ v : Fin n, ∑ a : Ω, ∑ b : Ω,
        (spinCov ν (u, a) (v, b)) ^ 2 by
      simp only [covFrobSq, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [show 2 * pairCorrelationTV ν u v = ∑ a : Ω, ∑ b : Ω, |spinCov ν (u, a) (v, b)| by
      simp only [pairCorrelationTV, tvDist, Fintype.sum_prod_type, spinCov]; ring]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      nlinarith [abs_spinCov_le_one hν (u, a) (v, b), sq_abs (spinCov ν (u, a) (v, b)),
        abs_nonneg (spinCov ν (u, a) (v, b))]
  have htotal := sum_pairCorrelationTV_le hn hν
  rw [div_le_iff₀ (sq_pos_of_pos hn_pos), add_mul, div_mul_eq_mul_div, sq,
    ← mul_assoc (2 : ℝ), mul_div_cancel_right₀ _ hn_pos.ne']
  linarith

/-- Upper bound on the average pairwise TV distance `avgPairTVOf ν` from the normalized Frobenius
norm `√(‖Σ_ν‖_F² / n²)`. -/
theorem avgPairTVOf_le_sqrt_covFrobSq {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hn : 1 ≤ n) (ν : (Fin n → Ω) → ℝ) :
    avgPairTVOf ν ≤ ((Fintype.card Ω : ℝ) / 2) * Real.sqrt (covFrobSq ν / ((n : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have habs_le : (∑ p : (Fin n × Ω) × (Fin n × Ω), |spinCov ν p.1 p.2|) ≤
      (n : ℝ) * (Fintype.card Ω : ℝ) * Real.sqrt (covFrobSq ν) :=
    (sum_abs_le_sqrt_card_mul (fun p : (Fin n × Ω) × (Fin n × Ω) => spinCov ν p.1 p.2)
      (covFrobSq_nonneg ν) (by simp only [covFrobSq, Fintype.sum_prod_type]; exact le_rfl)).trans_eq
      (by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
        Real.sqrt_mul (by positivity), ← sq, Real.sqrt_sq (by positivity)])
  have htv_le : ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v),
      pairCorrelationTV ν u v ≤
        (1 / 2 : ℝ) * ∑ p : (Fin n × Ω) × (Fin n × Ω), |spinCov ν p.1 p.2| :=
    (Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun v _ _ => pairCorrelationTV_nonneg ν u v).trans_eq (by
      simp only [pairCorrelationTV, tvDist, Fintype.sum_prod_type, spinCov, ← Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  rw [Real.sqrt_div (covFrobSq_nonneg ν), Real.sqrt_sq hn_pos.le, avgPairTVOf]
  exact (mul_le_mul_of_nonneg_left
    (htv_le.trans (mul_le_mul_of_nonneg_left habs_le (by positivity)))
    (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

section DetHelpers2
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

private lemma spinVar_nonneg {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (f : (V → Ω) → ℝ) :
    0 ≤ spinVar ν f := Finset.sum_nonneg fun σ _ => mul_nonneg (hν.1 σ) (sq_nonneg _)
private lemma spinVar_le_expect_sub_sq {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (f : (V → Ω) → ℝ)
    (c : ℝ) : spinVar ν f ≤ ∑ σ : V → Ω, ν σ * (f σ - c) ^ 2 := by
  have hzero : ∑ σ : V → Ω, ν σ * (f σ - spinExpect ν f) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hν.2, one_mul]; exact sub_self _
  have hid : ∑ σ : V → Ω, ν σ * (f σ - c) ^ 2 = spinVar ν f + (spinExpect ν f - c) ^ 2 := by
    simp_rw [show ∀ σ : V → Ω, ν σ * (f σ - c) ^ 2 = ν σ * (f σ - spinExpect ν f) ^ 2 +
        2 * (spinExpect ν f - c) * (ν σ * (f σ - spinExpect ν f)) +
        ν σ * (spinExpect ν f - c) ^ 2 from fun _ => by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hzero, mul_zero,
      add_zero, hν.2, one_mul, spinVar]
  linarith [sq_nonneg (spinExpect ν f - c)]

variable [DecidableEq Ω]

private lemma spinExpect_indicator (ν : (V → Ω) → ℝ) (x : V × Ω) :
    spinExpect ν (fun σ => if σ x.1 = x.2 then (1 : ℝ) else 0) = marginal1 ν x.1 x.2 := by
  simp only [spinExpect, marginal1, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
private lemma spinExpect_linear_ind (ν : (V → Ω) → ℝ) (w : V × Ω → ℝ) :
    spinExpect ν (fun σ => ∑ x : V × Ω, w x * if σ x.1 = x.2 then (1 : ℝ) else 0) =
      ∑ x : V × Ω, w x * marginal1 ν x.1 x.2 := by
  simp only [spinExpect, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [mul_left_comm (ν _) (w x), ← Finset.mul_sum]
  exact congrArg (w x * ·) (spinExpect_indicator ν x)

/-- Covariance is the expectation of the product of the centered indicators. -/
lemma spinCov_eq_expect {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (x y : V × Ω) :
    spinCov ν x y = ∑ σ : V → Ω, ν σ *
      ((if σ x.1 = x.2 then (1 : ℝ) else 0) - marginal1 ν x.1 x.2) *
      ((if σ y.1 = y.2 then (1 : ℝ) else 0) - marginal1 ν y.1 y.2) := by
  simp_rw [show ∀ σ : V → Ω, ν σ * ((if σ x.1 = x.2 then (1 : ℝ) else 0) - marginal1 ν x.1 x.2) *
      ((if σ y.1 = y.2 then (1 : ℝ) else 0) - marginal1 ν y.1 y.2) =
      (if σ x.1 = x.2 ∧ σ y.1 = y.2 then ν σ else 0) -
      marginal1 ν y.1 y.2 * (if σ x.1 = x.2 then ν σ else 0) -
      marginal1 ν x.1 x.2 * (if σ y.1 = y.2 then ν σ else 0) +
      (marginal1 ν x.1 x.2 * marginal1 ν y.1 y.2) * ν σ from fun σ => by
    by_cases hx : σ x.1 = x.2 <;> by_cases hy : σ y.1 = y.2 <;> simp [hx, hy] <;> ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    hν.2, mul_one]
  change spinCov ν x y = marginal2 ν x.1 y.1 x.2 y.2 - marginal1 ν y.1 y.2 * marginal1 ν x.1 x.2 -
    marginal1 ν x.1 x.2 * marginal1 ν y.1 y.2 + marginal1 ν x.1 x.2 * marginal1 ν y.1 y.2
  rw [spinCov]; ring
private lemma quadForm_spinCov_eq_spinVar {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (w : V × Ω → ℝ) :
    ∑ x : V × Ω, ∑ y : V × Ω, w x * spinCov ν x y * w y =
      spinVar ν (fun σ => ∑ x : V × Ω, w x * if σ x.1 = x.2 then (1 : ℝ) else 0) := by
  let g : (V → Ω) → ℝ := fun σ => ∑ x : V × Ω, w x * if σ x.1 = x.2 then (1 : ℝ) else 0
  have hdiff : ∀ σ : V → Ω, g σ - spinExpect ν g =
      ∑ x : V × Ω, w x * ((if σ x.1 = x.2 then (1 : ℝ) else 0) - marginal1 ν x.1 x.2) := fun σ => by
    rw [spinExpect_linear_ind ν w, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  trans ∑ x : V × Ω, ∑ y : V × Ω, ∑ σ : V → Ω, ν σ *
      (w x * ((if σ x.1 = x.2 then (1 : ℝ) else 0) - marginal1 ν x.1 x.2)) *
      (w y * ((if σ y.1 = y.2 then (1 : ℝ) else 0) - marginal1 ν y.1 y.2))
  · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [spinCov_eq_expect hν x y, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]; conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hdiff σ, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

end DetHelpers2

private lemma psdOpNorm_quad_le_sqrt_frob {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) {w : ι → ℝ}
    (hw : ∑ x : ι, w x ^ 2 ≤ 1) :
    ∑ x : ι, ∑ y : ι, w x * M x y * w y ≤ Real.sqrt (∑ x : ι, ∑ y : ι, (M x y) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => w p.1 * w p.2) (fun p => M p.1 p.2)
  rw [show ∑ p : ι × ι, w p.1 * w p.2 * M p.1 p.2 = ∑ x : ι, ∑ y : ι, w x * M x y * w y by
        simp only [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      show ∑ p : ι × ι, (w p.1 * w p.2) ^ 2 = (∑ x : ι, w x ^ 2) ^ 2 by
        simp only [Fintype.sum_prod_type, mul_pow]; rw [← Finset.sum_mul_sum, sq],
      show ∑ p : ι × ι, (M p.1 p.2) ^ 2 = ∑ x : ι, ∑ y : ι, (M x y) ^ 2 by
        simp only [Fintype.sum_prod_type]] at hcs
  have hM_nn : 0 ≤ ∑ x : ι, ∑ y : ι, (M x y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_of_sq_le_sq (by rw [Real.sq_sqrt hM_nn]; exact hcs.trans (mul_le_of_le_one_left hM_nn
    (by nlinarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg (w x)])))
    (Real.sqrt_nonneg _)
private lemma quadForm_le_psdOpNorm {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) {w : ι → ℝ}
    (hw : ∑ x : ι, w x ^ 2 ≤ 1) : ∑ x : ι, ∑ y : ι, w x * M x y * w y ≤ psdOpNorm M :=
  le_csSup ⟨Real.sqrt (∑ x : ι, ∑ y : ι, (M x y) ^ 2), fun _ ⟨_, h, hr⟩ =>
    hr ▸ psdOpNorm_quad_le_sqrt_frob M h⟩ ⟨w, hw, rfl⟩

/-- Nonnegativity of `covOpNorm ν`. -/
theorem covOpNorm_nonneg {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    (ν : (V → Ω) → ℝ) : 0 ≤ covOpNorm ν := by
  rw [covOpNorm]; simpa using quadForm_le_psdOpNorm (spinCov ν) (w := fun _ => 0) (by simp)

/-- The operator norm is bounded above by the Frobenius norm: `‖Σ_ν‖_op ≤ ‖Σ_ν‖_F`. -/
theorem covOpNorm_le_sqrt_covFrobSq {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (ν : (V → Ω) → ℝ) : covOpNorm ν ≤ Real.sqrt (covFrobSq ν) :=
  csSup_le ⟨0, fun _ => 0, by simp, by simp⟩ fun _ ⟨_, hw, hr⟩ =>
    hr ▸ psdOpNorm_quad_le_sqrt_frob (spinCov ν) hw

/-- Normalized operator norm bound `‖Σ_ν‖_op / n ≤ √(‖Σ_ν‖_F² / n²)`. -/
theorem covOpNorm_div_le_sqrt_covFrobSq_div {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (hV : 1 ≤ Fintype.card V) (ν : (V → Ω) → ℝ) :
    covOpNorm ν / (Fintype.card V : ℝ) ≤ Real.sqrt (covFrobSq ν / ((Fintype.card V : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  rw [Real.sqrt_div (covFrobSq_nonneg ν), Real.sqrt_sq hn_pos.le]
  exact div_le_div_of_nonneg_right (covOpNorm_le_sqrt_covFrobSq ν) hn_pos.le

private lemma continuous_psdOpNorm {ι : Type*} [Fintype ι] :
    Continuous (psdOpNorm : (ι → ι → ℝ) → ℝ) := by
  refine Metric.continuous_iff.mpr fun M ε hε => ⟨ε / ((Fintype.card ι : ℝ) + 1), by positivity, ?_⟩
  have hbound : ∀ A B : ι → ι → ℝ,
      psdOpNorm A - psdOpNorm B ≤ (Fintype.card ι : ℝ) * dist A B := fun A B => by
    rw [sub_le_iff_le_add]
    refine csSup_le ⟨0, fun _ => 0, by simp, by simp⟩ fun _ ⟨w, hw, hr⟩ => hr ▸ ?_
    have hsum_w : (∑ x : ι, |w x|) ^ 2 ≤ (Fintype.card ι : ℝ) :=
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (by simpa only [mul_one] using sum_abs_le_sqrt_card_mul w zero_le_one hw) 2).trans_eq
        (Real.sq_sqrt (Nat.cast_nonneg _))
    have hdiff : ∑ x : ι, ∑ y : ι, w x * A x y * w y - ∑ x : ι, ∑ y : ι, w x * B x y * w y ≤
        (Fintype.card ι : ℝ) * dist A B := by
      rw [show ∑ x : ι, ∑ y : ι, w x * A x y * w y - ∑ x : ι, ∑ y : ι, w x * B x y * w y =
          ∑ x : ι, ∑ y : ι, w x * (A x y - B x y) * w y by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
      have hle_pt : ∀ x y : ι, w x * (A x y - B x y) * w y ≤ |w x| * |w y| * dist A B := by
        intro x y
        have hpt : |A x y - B x y| ≤ dist A B :=
          (Real.dist_eq _ _ ▸ dist_le_pi_dist (A x) (B x) y).trans (dist_le_pi_dist A B x)
        have h1 := le_abs_self (w x * (A x y - B x y) * w y); rw [abs_mul, abs_mul] at h1
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpt (abs_nonneg (w x))) (abs_nonneg (w y))]
      exact ((Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hle_pt x y).trans_eq (by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul, sq])).trans
        (mul_le_mul_of_nonneg_right hsum_w dist_nonneg)
    linarith [quadForm_le_psdOpNorm B hw]
  intro M' hdist; rw [Real.dist_eq, abs_lt]
  have h2 := hbound M M'; rw [dist_comm M M'] at h2
  have hmul := mul_lt_mul_of_pos_right hdist (show (0 : ℝ) < (Fintype.card ι : ℝ) + 1 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at hmul
  exact ⟨by nlinarith [hbound M' M, dist_nonneg (x := M') (y := M)],
    by nlinarith [hbound M' M, dist_nonneg (x := M') (y := M)]⟩

/-- Monotonicity of `covOpNorm` under bounded-density tilts (`ν' ≤ C ν` implies
`‖Σ_{ν'}‖_op ≤ C ‖Σ_ν‖_op`). -/
theorem covOpNorm_le_of_density_le {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] {ν ν' : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (hν' : IsSpinPMF ν') {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ σ, ν' σ ≤ C * ν σ) : covOpNorm ν' ≤ C * covOpNorm ν := by
  refine csSup_le ⟨0, fun _ => 0, by simp, by simp⟩ fun _ ⟨w, hw, hr⟩ => hr ▸ ?_
  rw [quadForm_spinCov_eq_spinVar hν' w]
  let g : (V → Ω) → ℝ := fun σ => ∑ x : V × Ω, w x * if σ x.1 = x.2 then (1 : ℝ) else 0
  calc spinVar ν' g ≤ ∑ σ : V → Ω, ν' σ * (g σ - spinExpect ν g) ^ 2 :=
        spinVar_le_expect_sub_sq hν' g (spinExpect ν g)
    _ ≤ ∑ σ : V → Ω, C * ν σ * (g σ - spinExpect ν g) ^ 2 :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (hle σ) (sq_nonneg _)
    _ = C * spinVar ν g := by simp only [spinVar, mul_assoc, ← Finset.mul_sum]
    _ = C * ∑ x : V × Ω, ∑ y : V × Ω, w x * spinCov ν x y * w y := by
        rw [quadForm_spinCov_eq_spinVar hν w]
    _ ≤ C * covOpNorm ν := mul_le_mul_of_nonneg_left (quadForm_le_psdOpNorm _ hw) hC

/-- Restricting a spin PMF `ν` along an injection `e : ι ↪ V` preserves `IsSpinPMF`. -/
theorem isSpinPMF_restrictSpinPMF {ι V Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] [Fintype Ω] [DecidableEq Ω] (e : ι ↪ V) {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) :
    IsSpinPMF (restrictSpinPMF e ν) := by
  refine ⟨fun _ => Finset.sum_nonneg fun σ _ => hν.1 σ, ?_⟩
  simp only [restrictSpinPMF]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : V → Ω => σ ∘ e) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), hν.2]

private lemma marginal1_restrictSpinPMF {ι V Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] [Fintype Ω] [DecidableEq Ω] (e : ι ↪ V) (ν : (V → Ω) → ℝ) (i : ι) (a : Ω) :
    marginal1 (restrictSpinPMF e ν) i a = marginal1 ν (e i) a := by
  simp only [marginal1, restrictSpinPMF]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : V → Ω => σ ∘ e)
    (s := Finset.univ.filter (fun σ : V → Ω => σ (e i) = a))
    (t := Finset.univ.filter (fun τ : ι → Ω => τ i = a)) (fun _ hσ => by simpa using hσ)]
  exact Finset.sum_congr rfl fun τ hτ => Finset.sum_congr (by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact ⟨fun h => ⟨by rw [← Function.comp_apply (f := σ) (g := e), h, hτ], h⟩, fun h => h.2⟩)
    fun _ _ => rfl
private lemma marginal2_restrictSpinPMF {ι V Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] [Fintype Ω] [DecidableEq Ω] (e : ι ↪ V) (ν : (V → Ω) → ℝ) (i j : ι)
    (a b : Ω) : marginal2 (restrictSpinPMF e ν) i j a b = marginal2 ν (e i) (e j) a b := by
  simp only [marginal2, restrictSpinPMF]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : V → Ω => σ ∘ e)
    (s := Finset.univ.filter (fun σ : V → Ω => σ (e i) = a ∧ σ (e j) = b))
    (t := Finset.univ.filter (fun τ : ι → Ω => τ i = a ∧ τ j = b)) (fun _ hσ => by simpa using hσ)]
  exact Finset.sum_congr rfl fun τ hτ => Finset.sum_congr (by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact ⟨fun h => ⟨⟨by rw [← Function.comp_apply (f := σ) (g := e), h, hτ.1],
      by rw [← Function.comp_apply (f := σ) (g := e), h, hτ.2]⟩, h⟩, fun h => h.2⟩)
    fun _ _ => rfl

/-- Coordinate restriction along an injection `e : ι ↪ V` does not increase `covOpNorm`. -/
theorem covOpNorm_restrict_le {ι V Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] [Fintype Ω] [DecidableEq Ω] (e : ι ↪ V) (ν : (V → Ω) → ℝ) :
    covOpNorm (restrictSpinPMF e ν) ≤ covOpNorm ν := by
  classical
  refine csSup_le ⟨0, fun _ => 0, by simp, by simp⟩ fun _ ⟨w, hw, hr⟩ => hr ▸ ?_
  let w' : V × Ω → ℝ := fun p => if h : ∃ i : ι, e i = p.1 then w (Classical.choose h, p.2) else 0
  have hw'_app : ∀ (i : ι) (a : Ω), w' (e i, a) = w (i, a) := fun i a => by
    have hex : ∃ j : ι, e j = e i := ⟨i, rfl⟩
    simp only [w', hex, ↓reduceDIte, e.injective (Classical.choose_spec hex)]
  have hw'_zero : ∀ (v : V) (a : Ω), (∀ i : ι, e i ≠ v) → w' (v, a) = 0 := fun v a h => by
    simp only [w', show ¬∃ i : ι, e i = v from fun ⟨i, hi⟩ => h i hi, ↓reduceDIte]
  have hsum_eq : ∀ f : V × Ω → ℝ, (∀ v a, (∀ i, e i ≠ v) → f (v, a) = 0) →
      ∑ p : V × Ω, f p = ∑ q : ι × Ω, f (e q.1, q.2) := fun f hf => by
    rw [show ∑ p : V × Ω, f p = ∑ p ∈ Finset.univ.image (fun q : ι × Ω => (e q.1, q.2)), f p from
      (Finset.sum_subset (Finset.subset_univ _) fun p _ hnot => hf p.1 p.2 fun i hi =>
        hnot (Finset.mem_image.mpr ⟨(i, p.2), Finset.mem_univ _, Prod.ext hi rfl⟩)).symm]
    exact Finset.sum_image (f := f) (g := fun q : ι × Ω => (e q.1, q.2))
      fun _ _ _ _ h => Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hw' : ∑ p : V × Ω, w' p ^ 2 ≤ 1 := by
    rw [hsum_eq _ fun v a hv => by rw [hw'_zero v a hv, zero_pow two_ne_zero]]; simpa [hw'_app]
  refine (Eq.trans_le ?_ (quadForm_le_psdOpNorm (spinCov ν) hw'))
  rw [hsum_eq (fun p => ∑ q : V × Ω, w' p * spinCov ν p q * w' q)
    (fun v a hv => Finset.sum_eq_zero fun _ _ => by rw [hw'_zero v a hv, zero_mul, zero_mul])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsum_eq (fun q => w' (e x.1, x.2) * spinCov ν (e x.1, x.2) q * w' q)
    (fun v a hv => by rw [hw'_zero v a hv, mul_zero])]
  exact Finset.sum_congr rfl fun y _ => by
    rw [hw'_app, hw'_app, spinCov, spinCov, marginal2_restrictSpinPMF,
      marginal1_restrictSpinPMF, marginal1_restrictSpinPMF]

/-- Cauchy–Schwarz covariance bound: `‖Cov_ν(f, X)‖₂² ≤ Var_ν(f) ‖Σ_ν‖_op`. -/
theorem sum_sq_spinCovFn_le {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (f : (V → Ω) → ℝ) :
    ∑ x : V × Ω, (spinCovFn ν f x) ^ 2 ≤ spinVar ν f * covOpNorm ν := by
  set W : ℝ := ∑ x : V × Ω, (spinCovFn ν f x) ^ 2
  rcases (Finset.sum_nonneg fun _ (_ : _ ∈ Finset.univ) => sq_nonneg _ : 0 ≤ W).eq_or_lt with
    hW0 | hW_pos
  · dsimp only [W]; rw [← hW0]; exact mul_nonneg (spinVar_nonneg hν f) (covOpNorm_nonneg ν)
  · let w : V × Ω → ℝ := fun x => spinCovFn ν f x / Real.sqrt W
    have hw : ∑ x : V × Ω, w x ^ 2 ≤ 1 := by
      rw [show ∑ x : V × Ω, w x ^ 2 = W / (Real.sqrt W) ^ 2 by
        simp only [w, div_pow, ← Finset.sum_div, W], Real.sq_sqrt hW_pos.le, div_self hW_pos.ne']
    let g : (V → Ω) → ℝ := fun σ => ∑ x : V × Ω, w x * if σ x.1 = x.2 then (1 : ℝ) else 0
    have hcov : ∑ σ : V → Ω, ν σ * (f σ - spinExpect ν f) * (g σ - spinExpect ν g) =
        Real.sqrt W := by
      simp_rw [show ∀ σ : V → Ω, g σ - spinExpect ν g =
          ∑ x : V × Ω, w x * ((if σ x.1 = x.2 then (1 : ℝ) else 0) - marginal1 ν x.1 x.2) from
        fun σ => by
          rw [spinExpect_linear_ind ν w, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [show ∀ x : V × Ω, ∑ σ : V → Ω, ν σ * (f σ - spinExpect ν f) *
          (w x * ((if σ x.1 = x.2 then (1 : ℝ) else 0) - marginal1 ν x.1 x.2)) =
          w x * spinCovFn ν f x from fun x => by
        rw [spinCovFn, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
        w, div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
      change W / Real.sqrt W = Real.sqrt W
      rw [div_eq_iff (Real.sqrt_pos.mpr hW_pos).ne', Real.mul_self_sqrt hW_pos.le]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V → Ω))
      (fun σ => Real.sqrt (ν σ) * (f σ - spinExpect ν f))
      (fun σ => Real.sqrt (ν σ) * (g σ - spinExpect ν g))
    rw [show ∑ σ : V → Ω, (Real.sqrt (ν σ) * (f σ - spinExpect ν f)) *
          (Real.sqrt (ν σ) * (g σ - spinExpect ν g)) = Real.sqrt W by
          rw [← hcov]; exact Finset.sum_congr rfl fun σ _ => by
            linear_combination (f σ - spinExpect ν f) * (g σ - spinExpect ν g) *
              Real.mul_self_sqrt (hν.1 σ),
        show ∑ σ : V → Ω, (Real.sqrt (ν σ) * (f σ - spinExpect ν f)) ^ 2 = spinVar ν f from
          Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (hν.1 σ)],
        show ∑ σ : V → Ω, (Real.sqrt (ν σ) * (g σ - spinExpect ν g)) ^ 2 = spinVar ν g from
          Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (hν.1 σ)],
        Real.sq_sqrt hW_pos.le] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (by rw [← quadForm_spinCov_eq_spinVar hν w]; exact quadForm_le_psdOpNorm (spinCov ν) hw)
      (spinVar_nonneg hν f))

/-- Overlap double-centering lower bound (proof of Lemma 4.18): for any constant `c : ℝ`,
`‖Σ_ν‖_F² / |V|² ≤ 𝔼_{(σ,τ)∼ν⊗ν}[(tr ρ(σ, τ) - c)²]`. -/
theorem covFrobSq_div_le_overlapTrace_sq {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (hV : 1 ≤ Fintype.card V) {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (c : ℝ) :
    covFrobSq ν / ((Fintype.card V : ℝ) ^ 2) ≤
      ∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (overlapTrace σ τ - c) ^ 2 := by
  set n : ℝ := (Fintype.card V : ℝ)
  let X : (V → Ω) → V × Ω → ℝ := fun σ x => if σ x.1 = x.2 then (1 : ℝ) else 0
  let p : V × Ω → ℝ := fun x => marginal1 ν x.1 x.2
  let D : (V → Ω) → (V → Ω) → ℝ := fun σ τ => (1 / n) * ∑ x : V × Ω, (X σ x - p x) * (X τ x - p x)
  let A : (V → Ω) → ℝ := fun σ => (1 / n) * ∑ x : V × Ω, (X σ x - p x) * p x
  let K : ℝ := (1 / n) * ∑ x : V × Ω, p x ^ 2 - c
  have hdecomp : ∀ σ τ : V → Ω, overlapTrace σ τ - c = D σ τ + (A σ + A τ + K) := fun σ τ => by
    rw [show overlapTrace σ τ = (1 / n) * ∑ x : V × Ω, X σ x * X τ x by
      simp only [overlapTrace, empiricalOverlap, ← Finset.mul_sum, Fintype.sum_prod_type]
      congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => by
        by_cases h1 : σ v = a <;> by_cases h2 : τ v = a <;> simp [X, h1, h2]]
    dsimp only [D, A, K]
    rw [show ∑ x : V × Ω, X σ x * X τ x =
        ∑ x : V × Ω, (X σ x - p x) * (X τ x - p x) + ∑ x : V × Ω, (X σ x - p x) * p x +
        ∑ x : V × Ω, (X τ x - p x) * p x + ∑ x : V × Ω, p x ^ 2 by
      simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]; ring
  have hmean0 : ∀ x : V × Ω, ∑ σ : V → Ω, ν σ * (X σ x - p x) = 0 := fun x => by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hν.2, one_mul]
    have h1 : ∑ σ : V → Ω, ν σ * X σ x = p x := spinExpect_indicator ν x; linarith
  have hD_left : ∀ τ : V → Ω, ∑ σ : V → Ω, ν σ * D σ τ = 0 := fun τ => by
    rw [show ∑ σ : V → Ω, ν σ * D σ τ =
        (1 / n) * ∑ x : V × Ω, ∑ σ : V → Ω, ν σ * ((X σ x - p x) * (X τ x - p x)) by
        simp only [D, mul_left_comm (ν _) (1 / n), ← Finset.mul_sum]; congr 1
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm,
      Finset.sum_eq_zero fun x _ => by
        simp_rw [← mul_assoc, ← Finset.sum_mul, hmean0 x, zero_mul], mul_zero]
  have hD_right : ∀ σ : V → Ω, ∑ τ : V → Ω, ν τ * D σ τ = 0 := fun σ => by
    simp_rw [show ∀ τ, D σ τ = D τ σ from fun τ =>
      congrArg (1 / n * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)]; exact hD_left σ
  have horth : ∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (D σ τ * (A σ + A τ + K)) = 0 := by
    have hL : ∀ g : (V → Ω) → ℝ, ∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (D σ τ * g σ) = 0 :=
      fun g => Finset.sum_eq_zero fun σ _ => by
        rw [show ∑ τ : V → Ω, ν σ * ν τ * (D σ τ * g σ) = (ν σ * g σ) * ∑ τ : V → Ω, ν τ * D σ τ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hD_right σ, mul_zero]
    have hR : ∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (D σ τ * A τ) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun τ _ => by
        rw [show ∑ σ : V → Ω, ν σ * ν τ * (D σ τ * A τ) = (ν τ * A τ) * ∑ σ : V → Ω, ν σ * D σ τ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hD_left τ, mul_zero]
    rw [show ∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (D σ τ * (A σ + A τ + K)) =
        (∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (D σ τ * A σ)) +
        (∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (D σ τ * A τ)) +
        (∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (D σ τ * K)) by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      hL A, hR, hL (fun _ => K)]; ring
  have hD2 : ∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (D σ τ) ^ 2 = covFrobSq ν / n ^ 2 := by
    simp_rw [show ∀ σ τ : V → Ω, ν σ * ν τ * (D σ τ) ^ 2 = (1 / n ^ 2) * ∑ x : V × Ω, ∑ y : V × Ω,
        (ν σ * (X σ x - p x) * (X σ y - p y)) * (ν τ * (X τ x - p x) * (X τ y - p y)) from
      fun σ τ => by
        dsimp only [D]
        rw [mul_pow, one_div, inv_pow, ← one_div, pow_two (∑ x : V × Ω, _), Finset.sum_mul_sum,
          mul_left_comm (ν σ * ν τ) (1 / n ^ 2), Finset.mul_sum]
        refine congrArg (1 / n ^ 2 * ·) (Finset.sum_congr rfl fun _ _ => ?_)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, ← Finset.mul_sum]
    rw [show ∑ σ : V → Ω, ∑ τ : V → Ω, ∑ x : V × Ω, ∑ y : V × Ω,
        (ν σ * (X σ x - p x) * (X σ y - p y)) * (ν τ * (X τ x - p x) * (X τ y - p y)) =
        covFrobSq ν by
      conv_lhs =>
        arg 2; ext σ; rw [Finset.sum_comm]; arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [← Finset.sum_mul_sum, ← spinCov_eq_expect hν x y, sq]]; ring
  have hge : ∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (overlapTrace σ τ - c) ^ 2 =
      (∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (D σ τ) ^ 2) +
      2 * (∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (D σ τ * (A σ + A τ + K))) +
      (∑ σ : V → Ω, ∑ τ : V → Ω, ν σ * ν τ * (A σ + A τ + K) ^ 2) := by
    simp_rw [hdecomp, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have _ := hV
  linarith [Finset.sum_nonneg fun σ (_ : σ ∈ Finset.univ) =>
    Finset.sum_nonneg fun τ (_ : τ ∈ Finset.univ) =>
      mul_nonneg (mul_nonneg (hν.1 σ) (hν.1 τ)) (sq_nonneg (A σ + A τ + K))]

private lemma one_div_mul_sqrt_mul {n a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) :
    (1 / n) * Real.sqrt (n * a) = Real.sqrt (a / n) := by
  rw [one_div_mul_eq_div, show Real.sqrt (n * a) / n = Real.sqrt (n * a) / Real.sqrt (n ^ 2) by
    rw [Real.sqrt_sq hn.le], ← Real.sqrt_div (mul_nonneg hn.le ha)]
  congr 1; field_simp [hn.ne']

/-- **State-partition marginal bound** (Eq. `\eqref{eq:state-partition-marginals}` in Appendix A.1):
for any partition `part : (V → Ω) → ι` of the configuration space into `|ι|` classes,
`|V|⁻¹ ∑_v ∑_j ν(E_j) d_TV(ν_v(· | E_j), ν_v) ≤ (1/2) √(|Ω| |ι| ‖Σ_ν‖_op / |V|)`. -/
theorem state_partition_marginals_bound {V Ω ι : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (hV : 1 ≤ Fintype.card V)
    {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (part : (V → Ω) → ι) :
    let E : ι → Finset (V → Ω) := fun j => Finset.univ.filter (fun σ : V → Ω => part σ = j)
    let w : ι → ℝ := fun j => ∑ σ ∈ E j, ν σ
    (1 / (Fintype.card V : ℝ)) * ∑ v : V, ∑ j : ι,
        w j * tvDist (condMarginal1 ν (E j) v) (marginal1 ν v) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Ω : ℝ) * (Fintype.card ι : ℝ) *
        (covOpNorm ν / (Fintype.card V : ℝ))) := by
  intro E w; set n : ℝ := (Fintype.card V : ℝ); have hn_pos : 0 < n := Nat.cast_pos.mpr hV
  let indE : ι → (V → Ω) → ℝ := fun j σ => if σ ∈ E j then (1 : ℝ) else 0
  have hEw : ∀ j : ι, spinExpect ν (indE j) = w j := fun j => by
    simp only [spinExpect, indE, w, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext σ; simp) fun _ _ => rfl
  have hw_nn : ∀ j : ι, 0 ≤ w j := fun j => Finset.sum_nonneg fun σ _ => hν.1 σ
  have hsum_var : ∑ j : ι, spinVar ν (indE j) ≤ 1 := by
    simp_rw [show ∀ j : ι, spinVar ν (indE j) = w j * (1 - w j) from fun j => by
      simp only [spinVar, hEw j]
      simp_rw [show ∀ σ : V → Ω, ν σ * (indE j σ - w j) ^ 2 =
          (1 - 2 * w j) * (if σ ∈ E j then ν σ else 0) + w j ^ 2 * ν σ from fun σ => by
        by_cases h : σ ∈ E j <;> simp [indE, h] <;> ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hν.2, mul_one]
      rw [show Finset.univ.filter (fun σ : V → Ω => σ ∈ E j) = E j by ext σ; simp]
      change (1 - 2 * w j) * w j + w j ^ 2 = w j * (1 - w j); ring]
    exact (Finset.sum_le_sum fun j _ =>
      (by nlinarith [hw_nn j] : w j * (1 - w j) ≤ w j)).trans_eq (by
        simp only [w, E]
        rw [Finset.sum_fiberwise_of_maps_to (g := part) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _), hν.2])
  have hcov_id : ∀ (j : ι) (v : V) (a : Ω),
      w j * (condMarginal1 ν (E j) v a - marginal1 ν v a) = spinCovFn ν (indE j) (v, a) := by
    intro j v a
    rw [show spinCovFn ν (indE j) (v, a) =
        (∑ σ ∈ (E j).filter (fun σ : V → Ω => σ v = a), ν σ) - w j * marginal1 ν v a by
      simp only [spinCovFn, hEw j]
      simp_rw [show ∀ σ : V → Ω,
          ν σ * (indE j σ - w j) * ((if σ v = a then (1 : ℝ) else 0) - marginal1 ν v a) =
          (if σ ∈ E j ∧ σ v = a then ν σ else 0) - marginal1 ν v a * (if σ ∈ E j then ν σ else 0) -
          w j * (if σ v = a then ν σ else 0) + (w j * marginal1 ν v a) * ν σ from fun σ => by
        by_cases h1 : σ ∈ E j <;> by_cases h2 : σ v = a <;> simp [indE, h1, h2] <;> ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        hν.2, mul_one]
      rw [show Finset.univ.filter (fun σ : V → Ω => σ ∈ E j ∧ σ v = a) =
          (E j).filter (fun σ : V → Ω => σ v = a) by ext σ; simp,
        show Finset.univ.filter (fun σ : V → Ω => σ ∈ E j) = E j by ext σ; simp]
      change (∑ σ ∈ (E j).filter (fun σ : V → Ω => σ v = a), ν σ) -
        marginal1 ν v a * w j - w j * marginal1 ν v a + w j * marginal1 ν v a = _; ring]
    unfold condMarginal1
    by_cases hw0 : w j = 0
    · have hsub0 : ∑ σ ∈ (E j).filter (fun σ : V → Ω => σ v = a), ν σ = 0 :=
        le_antisymm ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun σ _ _ => hν.1 σ).trans_eq hw0) (Finset.sum_nonneg fun σ _ => hν.1 σ)
      simp only [w] at hw0 ⊢; simp [hw0, hsub0]
    · simp only [w] at hw0 ⊢; simp only [hw0, ↓reduceIte]; field_simp [hw0]
  have habs := sum_abs_le_sqrt_card_mul (fun p : (V × Ω) × ι => spinCovFn ν (indE p.2) p.1)
    (covOpNorm_nonneg ν) (by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact ((Finset.sum_le_sum fun j _ => sum_sq_spinCovFn_le hν (indE j)).trans_eq
        (Finset.sum_mul _ _ _).symm).trans ((mul_le_mul_of_nonneg_right hsum_var
          (covOpNorm_nonneg ν)).trans_eq (one_mul _)))
  rw [show ∑ v : V, ∑ j : ι, w j * tvDist (condMarginal1 ν (E j) v) (marginal1 ν v) =
      (1 / 2 : ℝ) * ∑ p : (V × Ω) × ι, |spinCovFn ν (indE p.2) p.1| by
    simp only [tvDist, mul_left_comm (w _) (1 / 2 : ℝ), ← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun v _ => ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by
      rw [← abs_of_nonneg (hw_nn j), ← abs_mul, hcov_id j v a],
    ← mul_assoc, mul_comm (1 / n) (1 / 2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq ?_)
    (by positivity)
  rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_assoc n, mul_assoc n,
    one_div_mul_sqrt_mul hn_pos (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (covOpNorm_nonneg ν)), mul_div_assoc]

private lemma tvDist_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  simp only [tvDist, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => abs_sub_le (p x) (q x) (r x))
    (by positivity)
private lemma avgKPointTV_nonneg {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (ν : (V → Ω) → ℝ) (k : ℕ) : 0 ≤ avgKPointTV ν k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
private lemma avgKPointTV_step {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (hV : 1 ≤ Fintype.card V) {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (k : ℕ) :
    avgKPointTV ν (k + 1) ≤ avgKPointTV ν k +
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Ω : ℝ) ^ (k + 1)) *
        Real.sqrt (covOpNorm ν / (Fintype.card V : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ); have hn_pos : 0 < n := Nat.cast_pos.mpr hV
  let eV : (Fin (k + 1) → V) ≃ (Fin k → V) × V :=
    ⟨fun vs => (Fin.init vs, vs (Fin.last k)), fun p => Fin.snoc p.1 p.2,
     Fin.snoc_init_self, fun ⟨_, _⟩ => Prod.ext (by simp) (by simp)⟩
  let eΩ : (Fin (k + 1) → Ω) ≃ (Fin k → Ω) × Ω :=
    ⟨fun as => (Fin.init as, as (Fin.last k)), fun p => Fin.snoc p.1 p.2,
     Fin.snoc_init_self, fun ⟨_, _⟩ => Prod.ext (by simp) (by simp)⟩
  let ev (vs : Fin k → V) (as : Fin k → Ω) : Finset (V → Ω) :=
    Finset.univ.filter fun σ : V → Ω => (fun i : Fin k => σ (vs i)) = as
  have hstep : ∀ (vs : Fin k → V) (v : V),
      tvDist (marginalK ν (Fin.snoc vs v)) (prodMarginal1 ν (Fin.snoc vs v)) ≤
        (∑ as : Fin k → Ω,
          marginalK ν vs as * tvDist (condMarginal1 ν (ev vs as) v) (marginal1 ν v)) +
        tvDist (marginalK ν vs) (prodMarginal1 ν vs) := fun vs v => by
    let mid : (Fin (k + 1) → Ω) → ℝ := fun as =>
      marginalK ν vs (Fin.init as) * marginal1 ν v (as (Fin.last k))
    have h1 : tvDist (marginalK ν (Fin.snoc vs v)) mid = ∑ as : Fin k → Ω,
        marginalK ν vs as * tvDist (condMarginal1 ν (ev vs as) v) (marginal1 ν v) := by
      simp only [tvDist]
      rw [Fintype.sum_equiv eΩ (fun as => |marginalK ν (Fin.snoc vs v) as - mid as|)
        (fun p : (Fin k → Ω) × Ω =>
          |marginalK ν (Fin.snoc vs v) (Fin.snoc p.1 p.2) - mid (Fin.snoc p.1 p.2)|)
        (fun as => by simp [eΩ, Fin.snoc_init_self]), Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun as _ => ?_
      rw [mul_left_comm (marginalK ν vs as) (1 / 2 : ℝ)]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← abs_of_nonneg (show 0 ≤ marginalK ν vs as from Finset.sum_nonneg fun σ _ => hν.1 σ),
        ← abs_mul]; congr 1
      rw [show mid (Fin.snoc as a) = marginalK ν vs as * marginal1 ν v a by
        simp [mid, Fin.init_snoc, Fin.snoc_last]]
      have hE_sum : ∑ σ ∈ ev vs as, ν σ = marginalK ν vs as :=
        Finset.sum_congr (by ext σ; simp [ev, funext_iff]) fun _ _ => rfl
      have hE_filt : ∑ σ ∈ (ev vs as).filter (fun σ : V → Ω => σ v = a), ν σ =
          marginalK ν (Fin.snoc vs v) (Fin.snoc as a) := Finset.sum_congr (by
        ext σ; simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
        exact ⟨fun ⟨hi, hl⟩ i => Fin.lastCases (by simpa [Fin.snoc_last] using hl)
            (fun j => by simpa [Fin.snoc_castSucc] using hi j) i,
          fun h => ⟨fun j => by simpa [Fin.snoc_castSucc] using h j.castSucc,
            by simpa [Fin.snoc_last] using h (Fin.last k)⟩⟩) fun _ _ => rfl
      unfold condMarginal1; rw [hE_sum, hE_filt]
      by_cases h0 : marginalK ν vs as = 0
      · have hsnoc0 : marginalK ν (Fin.snoc vs v) (Fin.snoc as a) = 0 :=
          le_antisymm ((show marginalK ν (Fin.snoc vs v) (Fin.snoc as a) ≤ marginalK ν vs as by
            rw [← hE_filt, ← hE_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun σ _ _ =>
              hν.1 σ).trans_eq h0) (Finset.sum_nonneg fun σ _ => hν.1 σ)
        simp [h0, hsnoc0]
      · simp only [h0, ↓reduceIte]; field_simp [h0]
    have h2 : tvDist mid (prodMarginal1 ν (Fin.snoc vs v)) =
        tvDist (marginalK ν vs) (prodMarginal1 ν vs) := by
      simp only [tvDist]; congr 1
      rw [Fintype.sum_equiv eΩ (fun as => |mid as - prodMarginal1 ν (Fin.snoc vs v) as|)
        (fun p : (Fin k → Ω) × Ω =>
          |mid (Fin.snoc p.1 p.2) - prodMarginal1 ν (Fin.snoc vs v) (Fin.snoc p.1 p.2)|)
        (fun as => by simp [eΩ, Fin.snoc_init_self]), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun as _ => ?_
      simp_rw [show ∀ a : Ω,
          |mid (Fin.snoc as a) - prodMarginal1 ν (Fin.snoc vs v) (Fin.snoc as a)| =
            |marginalK ν vs as - prodMarginal1 ν vs as| * marginal1 ν v a from fun a => by
        rw [show mid (Fin.snoc as a) = marginalK ν vs as * marginal1 ν v a by
            simp [mid, Fin.init_snoc, Fin.snoc_last],
          show prodMarginal1 ν (Fin.snoc vs v) (Fin.snoc as a) =
            prodMarginal1 ν vs as * marginal1 ν v a by
            simp only [prodMarginal1, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last],
          ← sub_mul, abs_mul, abs_of_nonneg (marginal1_nonneg hν v a)],
        ← Finset.mul_sum, sum_marginal1 hν v, mul_one]
    linarith [tvDist_triangle (marginalK ν (Fin.snoc vs v)) mid (prodMarginal1 ν (Fin.snoc vs v))]
  have hpart : ∀ vs : Fin k → V, ∑ v : V, ∑ as : Fin k → Ω,
        marginalK ν vs as * tvDist (condMarginal1 ν (ev vs as) v) (marginal1 ν v) ≤
      n * ((1 / 2 : ℝ) * Real.sqrt ((Fintype.card Ω : ℝ) ^ (k + 1)) *
        Real.sqrt (covOpNorm ν / n)) := fun vs => by
    have hbd := state_partition_marginals_bound hV hν (fun σ : V → Ω => fun i : Fin k => σ (vs i))
    dsimp only at hbd
    rw [show (∑ v : V, ∑ as : Fin k → Ω,
          (∑ σ ∈ ev vs as, ν σ) * tvDist (condMarginal1 ν (ev vs as) v) (marginal1 ν v)) =
          ∑ v : V, ∑ as : Fin k → Ω,
            marginalK ν vs as * tvDist (condMarginal1 ν (ev vs as) v) (marginal1 ν v) from
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          congrArg (· * _) (Finset.sum_congr (by ext σ; simp [ev, funext_iff]) fun _ _ => rfl),
      show (Fintype.card (Fin k → Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ k by simp,
      show (Fintype.card Ω : ℝ) * (Fintype.card Ω : ℝ) ^ k * (covOpNorm ν / n) =
        (Fintype.card Ω : ℝ) ^ (k + 1) * (covOpNorm ν / n) by rw [pow_succ'],
      Real.sqrt_mul (by positivity)] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd hn_pos.le
    rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul; linarith
  have hsum : ∑ vs : Fin (k + 1) → V, tvDist (marginalK ν vs) (prodMarginal1 ν vs) ≤
      n ^ k * (n * ((1 / 2 : ℝ) * Real.sqrt ((Fintype.card Ω : ℝ) ^ (k + 1)) *
        Real.sqrt (covOpNorm ν / n))) +
      n * ∑ vs : Fin k → V, tvDist (marginalK ν vs) (prodMarginal1 ν vs) := by
    rw [Fintype.sum_equiv eV _ (fun p : (Fin k → V) × V =>
      tvDist (marginalK ν (Fin.snoc p.1 p.2)) (prodMarginal1 ν (Fin.snoc p.1 p.2)))
      (fun vs => by simp [eV, Fin.snoc_init_self]), Fintype.sum_prod_type]
    refine ((Finset.sum_le_sum fun vs _ => (Finset.sum_le_sum fun v _ => hstep vs v).trans_eq (by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul])).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum])).trans (add_le_add
      ((Finset.sum_le_sum (s := Finset.univ) fun vs _ => hpart vs).trans_eq
        (by simp [Finset.sum_const, n])) le_rfl)
  rw [avgKPointTV, avgKPointTV]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / n ^ (k + 1))).trans_eq (by
    rw [pow_succ]; field_simp [hn_pos.ne', pow_ne_zero k hn_pos.ne']; ring)

/-- **Deterministic multi-point factorization bound** (proof of Lemma A.1(i)): for every `k`,
the expected `k`-point factorization error averaged over uniform `v₁, …, v_k ∈ V` is bounded by
`(1/2) (∑_{j=2}^k |Ω|^{j/2}) √(‖Σ_ν‖_op / |V|)`. -/
theorem avgKPointTV_le {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    (hV : 1 ≤ Fintype.card V) {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν) (k : ℕ) :
    avgKPointTV ν k ≤
      (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc 2 k, Real.sqrt ((Fintype.card Ω : ℝ) ^ j)) *
        Real.sqrt (covOpNorm ν / (Fintype.card V : ℝ)) := by
  induction k with
  | zero =>
    rw [show avgKPointTV ν 0 = 0 by
      simp only [avgKPointTV, mul_eq_zero]; right; refine Finset.sum_eq_zero fun vs _ => ?_
      simp only [tvDist, mul_eq_zero]; right; refine Finset.sum_eq_zero fun as _ => ?_
      rw [show marginalK ν vs as = 1 by
          rw [marginalK, Finset.filter_true_of_mem (fun _ _ i => Fin.elim0 i), hν.2],
        show prodMarginal1 ν vs as = 1 by simp [prodMarginal1], sub_self, abs_zero]]; simp
  | succ k ih =>
    cases k with
    | zero =>
      rw [show avgKPointTV ν 1 = 0 by
        simp only [avgKPointTV, mul_eq_zero]; right; refine Finset.sum_eq_zero fun vs _ => ?_
        simp only [tvDist, mul_eq_zero]; right; refine Finset.sum_eq_zero fun as _ => ?_
        rw [show marginalK ν vs as = marginal1 ν (vs 0) (as 0) from
            Finset.sum_congr (by ext σ; simp [Fin.forall_fin_one]) fun _ _ => rfl,
          show prodMarginal1 ν vs as = marginal1 ν (vs 0) (as 0) by simp [prodMarginal1],
          sub_self, abs_zero]]; simp
    | succ m =>
      rw [show Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      linarith [avgKPointTV_step hV hν (m + 1)]

/-- **Deterministic tilt-stability bound** (proof of Lemma A.1(ii)): if `ν' ≤ C ν` (`1 ≤ C`), then
`|V|⁻¹ ∑_v d_TV(ν'_v, ν_v) ≤ (1/2) √(|Ω| (C - 1) ‖Σ_ν‖_op / |V|)`. -/
theorem avgMarginalTV_le_of_density_le {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (hV : 1 ≤ Fintype.card V) {ν ν' : (V → Ω) → ℝ} (hν : IsSpinPMF ν)
    (hν' : IsSpinPMF ν') {C : ℝ} (hC : 1 ≤ C) (hle : ∀ σ, ν' σ ≤ C * ν σ) :
    avgMarginalTV ν' ν ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Ω : ℝ) * (C - 1) *
        (covOpNorm ν / (Fintype.card V : ℝ))) := by
  set n : ℝ := (Fintype.card V : ℝ); have hn_pos : 0 < n := Nat.cast_pos.mpr hV
  have hC0 : 0 ≤ C - 1 := sub_nonneg.mpr hC
  let f : (V → Ω) → ℝ := fun σ => if ν σ = 0 then 0 else ν' σ / ν σ
  have hf_mul : ∀ σ : V → Ω, ν σ * f σ = ν' σ := fun σ => by
    by_cases h0 : ν σ = 0
    · simp [f, h0, le_antisymm (by have := hle σ; rw [h0, mul_zero] at this; exact this) (hν'.1 σ)]
    · simp only [f, h0, ↓reduceIte]; exact mul_div_cancel₀ _ h0
  have hf_bd : ∀ σ : V → Ω, 0 ≤ f σ ∧ f σ ≤ C := fun σ => by
    by_cases h0 : ν σ = 0
    · simp only [f, h0, ↓reduceIte]; exact ⟨le_rfl, by linarith⟩
    · simp only [f, h0, ↓reduceIte]
      exact ⟨div_nonneg (hν'.1 σ) (hν.1 σ),
        (div_le_iff₀ ((hν.1 σ).lt_of_ne' h0)).mpr (by linarith [hle σ])⟩
  have hEf : spinExpect ν f = 1 := by simp only [spinExpect, hf_mul]; exact hν'.2
  have hvar : spinVar ν f ≤ C - 1 := by
    have hexp : spinVar ν f = (∑ σ : V → Ω, ν σ * f σ ^ 2) - 1 := by
      simp only [spinVar, hEf]
      simp_rw [show ∀ σ : V → Ω, ν σ * (f σ - 1) ^ 2 = ν σ * f σ ^ 2 - 2 * (ν σ * f σ) + ν σ from
        fun _ => by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hf_mul,
        hν'.2, hν.2]; ring
    have hsq : ∑ σ : V → Ω, ν σ * f σ ^ 2 ≤ C :=
      (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
        (by nlinarith [hf_bd σ] : f σ ^ 2 ≤ C * f σ) (hν.1 σ)).trans_eq (by
          rw [show ∑ σ : V → Ω, ν σ * (C * f σ) = C * ∑ σ : V → Ω, ν σ * f σ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
            Finset.sum_congr rfl fun σ _ => hf_mul σ, hν'.2, mul_one])
    linarith
  have hcov_id : ∀ (v : V) (a : Ω), marginal1 ν' v a - marginal1 ν v a = spinCovFn ν f (v, a) := by
    intro v a; simp only [spinCovFn, hEf]
    simp_rw [show ∀ σ : V → Ω,
        ν σ * (f σ - 1) * ((if σ v = a then (1 : ℝ) else 0) - marginal1 ν v a) =
        (if σ v = a then ν' σ else 0) - (if σ v = a then ν σ else 0) -
        marginal1 ν v a * ν' σ + marginal1 ν v a * ν σ from fun σ => by
      by_cases h : σ v = a
      · simp only [h, ↓reduceIte]; linear_combination (1 - marginal1 ν v a) * hf_mul σ
      · simp only [h, ↓reduceIte]; linear_combination -marginal1 ν v a * hf_mul σ,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      hν'.2, hν.2, mul_one]
    change marginal1 ν' v a - marginal1 ν v a =
      marginal1 ν' v a - marginal1 ν v a - marginal1 ν v a + marginal1 ν v a; ring
  have habs := sum_abs_le_sqrt_card_mul (spinCovFn ν f) (mul_nonneg hC0 (covOpNorm_nonneg ν))
    ((sum_sq_spinCovFn_le hν f).trans (mul_le_mul_of_nonneg_right hvar (covOpNorm_nonneg ν)))
  rw [show avgMarginalTV ν' ν = (1 / 2 : ℝ) * ((1 / n) * ∑ x : V × Ω, |spinCovFn ν f x|) by
    simp only [avgMarginalTV, tvDist, Fintype.sum_prod_type, ← Finset.mul_sum, hcov_id, n]; ring]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq ?_)
    (by positivity)
  rw [Fintype.card_prod, Nat.cast_mul, mul_assoc n,
    one_div_mul_sqrt_mul hn_pos (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hC0 (covOpNorm_nonneg ν))), ← mul_assoc, mul_div_assoc]

end DeterministicBounds

/-! ### 3. Random-Measure Characterization (Lemma 4.18) and Properties (Lemma A.1) -/

section RandomMeasures

private lemma integral_sqrt_le_sqrt_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ)
    (hsqrt : Integrable (fun ω => Real.sqrt (f ω)) μ) :
    ∫ ω, Real.sqrt (f ω) ∂μ ≤ Real.sqrt (∫ ω, f ω ∂μ) := by
  have hI_nn : 0 ≤ ∫ ω, f ω ∂μ := integral_nonneg hf_nn
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · have hae' : (fun ω => Real.sqrt (f ω)) =ᵐ[μ] fun _ => (0 : ℝ) :=
      ((integral_eq_zero_iff_of_nonneg hf_nn hf).mp hI0.symm).mono fun _ hω => by
        simpa using congrArg Real.sqrt hω
    rw [integral_congr_ae hae', integral_zero, ← hI0, Real.sqrt_zero]
  · set t : ℝ := Real.sqrt (∫ ω, f ω ∂μ); have ht_pos : 0 < t := Real.sqrt_pos.mpr hI_pos
    have hint : ∫ ω, Real.sqrt (f ω) ∂μ ≤ ∫ ω, (f ω + t ^ 2) / (2 * t) ∂μ :=
      integral_mono hsqrt ((hf.add (integrable_const (t ^ 2))).div_const (2 * t)) fun ω => by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Real.sqrt (f ω) - t), Real.sq_sqrt (hf_nn ω)]
    rw [integral_div, integral_add hf (integrable_const (t ^ 2)), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hint
    exact hint.trans_eq (by rw [← Real.sq_sqrt hI_pos.le]; field_simp [ht_pos.ne']; ring)
private lemma measureReal_ge_le_integral_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hmeas : Measurable f)
    (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ f ω} ≤ (∫ ω, f ω ∂μ) / ε := by
  have hS : MeasurableSet {ω | ε ≤ f ω} := measurableSet_le measurable_const hmeas
  have hint := integral_mono ((integrable_const ε).indicator hS) hf fun ω => by
    by_cases h : ε ≤ f ω <;> simp [Set.indicator, h, hf_nn ω]
  rw [integral_indicator_const _ hS, smul_eq_mul] at hint; rw [le_div_iff₀ hε]; linarith
private lemma integrable_nonneg_of_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hm : Measurable f) {B : ℝ}
    (h0 : ∀ ω, 0 ≤ f ω) (hB : ∀ ω, f ω ≤ B) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (h0 ω)]; exact hB ω)

section MeasHelpers
variable {α V Ω : Type*} [MeasurableSpace α] [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
private lemma measurable_marginal1 {ν : α → (V → Ω) → ℝ} (hν : ∀ σ, Measurable (fun ω => ν ω σ))
    (u : V) (a : Ω) : Measurable (fun ω => marginal1 (ν ω) u a) :=
  Finset.measurable_sum _ fun σ _ => hν σ
private lemma measurable_spinCov {ν : α → (V → Ω) → ℝ} (hν : ∀ σ, Measurable (fun ω => ν ω σ))
    (x y : V × Ω) : Measurable (fun ω => spinCov (ν ω) x y) :=
  (Finset.measurable_sum _ fun σ _ => hν σ).sub
    ((measurable_marginal1 hν x.1 x.2).mul (measurable_marginal1 hν y.1 y.2))
private lemma measurable_avgPairTVOf {n : ℕ} {ν : α → (Fin n → Ω) → ℝ}
    (hν : ∀ σ, Measurable (fun ω => ν ω σ)) : Measurable (fun ω => avgPairTVOf (ν ω)) :=
  measurable_const.mul (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ =>
    measurable_const.mul (Finset.measurable_sum _ fun p _ =>
      continuous_abs.measurable.comp (measurable_spinCov hν (u, p.1) (v, p.2))))
private lemma measurable_covFrobSq {ν : α → (V → Ω) → ℝ} (hν : ∀ σ, Measurable (fun ω => ν ω σ)) :
    Measurable (fun ω => covFrobSq (ν ω)) :=
  Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (measurable_spinCov hν x y).pow_const 2
private lemma measurable_covOpNorm {ν : α → (V → Ω) → ℝ} (hν : ∀ σ, Measurable (fun ω => ν ω σ)) :
    Measurable (fun ω => covOpNorm (ν ω)) :=
  continuous_psdOpNorm.measurable.comp
    (measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y => measurable_spinCov hν x y)
private lemma measurable_avgKPointTV {ν : α → (V → Ω) → ℝ} (hν : ∀ σ, Measurable (fun ω => ν ω σ))
    (k : ℕ) : Measurable (fun ω => avgKPointTV (ν ω) k) :=
  measurable_const.mul (Finset.measurable_sum _ fun vs _ =>
    measurable_const.mul (Finset.measurable_sum _ fun as _ =>
      continuous_abs.measurable.comp ((Finset.measurable_sum _ fun σ _ => hν σ).sub
        (Finset.measurable_prod _ fun i _ => measurable_marginal1 hν (vs i) (as i)))))
private lemma measurable_avgMarginalTV {ν' ν : α → (V → Ω) → ℝ}
    (hν' : ∀ σ, Measurable (fun ω => ν' ω σ)) (hν : ∀ σ, Measurable (fun ω => ν ω σ)) :
    Measurable (fun ω => avgMarginalTV (ν' ω) (ν ω)) :=
  measurable_const.mul (Finset.measurable_sum _ fun v _ =>
    measurable_const.mul (Finset.measurable_sum _ fun a _ =>
      continuous_abs.measurable.comp ((measurable_marginal1 hν' v a).sub
        (measurable_marginal1 hν v a))))
end MeasHelpers

section BoundHelpers
variable {V Ω : Type*} [Fintype V] [Fintype Ω] [DecidableEq Ω]
private lemma overlapTrace_nonneg (σ τ : V → Ω) : 0 ≤ overlapTrace σ τ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
private lemma overlapTrace_le_one (hV : 1 ≤ Fintype.card V) (σ τ : V → Ω) :
    overlapTrace σ τ ≤ 1 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  simp only [overlapTrace, empiricalOverlap, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum : ∑ v : V, ∑ a : Ω, (if σ v = a ∧ τ v = a then (1 : ℝ) else 0) ≤
      (Fintype.card V : ℝ) :=
    (Finset.sum_le_sum fun v _ => (Finset.sum_le_sum fun a _ =>
      by by_cases h1 : σ v = a <;> by_cases h2 : τ v = a <;> simp [h1, h2] :
      (∑ a : Ω, if σ v = a ∧ τ v = a then (1 : ℝ) else 0) ≤
        ∑ a : Ω, if σ v = a then (1 : ℝ) else 0).trans_eq
      (by simp : (∑ a : Ω, if σ v = a then (1 : ℝ) else 0) = 1)).trans_eq (by simp)
  rw [one_div, inv_mul_le_iff₀ hn_pos]; linarith
variable [DecidableEq V]
private lemma covFrobSq_div_le_six {n : ℕ} (hn : 1 ≤ n) {ν : (Fin n → Ω) → ℝ} (hν : IsSpinPMF ν) :
    covFrobSq ν / ((n : ℝ) ^ 2) ≤ 6 := by
  have h3 : (2 : ℝ) / (n : ℝ) ≤ 2 := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith)
  linarith [covFrobSq_div_le_avgPairTVOf hn hν, avgPairTVOf_le_one hν]
private lemma covOpNorm_div_le_sqrt_six {n : ℕ} (hn : 1 ≤ n) {ν : (Fin n → Ω) → ℝ}
    (hν : IsSpinPMF ν) : covOpNorm ν / (n : ℝ) ≤ Real.sqrt 6 :=
  (by simpa [Fintype.card_fin] using
    covOpNorm_div_le_sqrt_covFrobSq_div (by simpa using hn) ν :
    covOpNorm ν / (n : ℝ) ≤ Real.sqrt (covFrobSq ν / ((n : ℝ) ^ 2))).trans
    (Real.sqrt_le_sqrt (covFrobSq_div_le_six hn hν))
private lemma avgKPointTV_le_one (hV : 1 ≤ Fintype.card V) {ν : (V → Ω) → ℝ} (hν : IsSpinPMF ν)
    (k : ℕ) : avgKPointTV ν k ≤ 1 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  simp only [avgKPointTV]
  have hsum : ∑ vs : Fin k → V, tvDist (marginalK ν vs) (prodMarginal1 ν vs) ≤
      (Fintype.card V : ℝ) ^ k := (Finset.sum_le_sum fun vs _ => tvDist_le_one
    (fun _ => Finset.sum_nonneg fun σ _ => hν.1 σ) (by
      have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin k → Ω)))
        (g := fun σ : V → Ω => fun i : Fin k => σ (vs i)) (fun _ _ => Finset.mem_univ _) ν
      rw [hν.2] at h; rw [← h]
      exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr (by ext σ; simp [funext_iff]) fun _ _ => rfl)
    (fun _ => Finset.prod_nonneg fun _ _ => marginal1_nonneg hν _ _)
    (by simp only [← Fintype.prod_sum, sum_marginal1 hν, Finset.prod_const_one])).trans_eq (by simp)
  rw [one_div, inv_mul_le_iff₀ (pow_pos hn_pos k)]; linarith
private lemma avgMarginalTV_nonneg (ν' ν : (V → Ω) → ℝ) : 0 ≤ avgMarginalTV ν' ν :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
private lemma avgMarginalTV_le_one (hV : 1 ≤ Fintype.card V) {ν' ν : (V → Ω) → ℝ}
    (hν' : IsSpinPMF ν') (hν : IsSpinPMF ν) : avgMarginalTV ν' ν ≤ 1 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  simp only [avgMarginalTV]
  have hsum : ∑ v : V, tvDist (marginal1 ν' v) (marginal1 ν v) ≤ (Fintype.card V : ℝ) :=
    (Finset.sum_le_sum fun v _ => tvDist_le_one (marginal1_nonneg hν' v) (sum_marginal1 hν' v)
      (marginal1_nonneg hν v) (sum_marginal1 hν v)).trans_eq (by simp)
  rw [one_div, inv_mul_le_iff₀ hn_pos]; linarith
end BoundHelpers

section IntHelpers
variable {α Ω : Type*} [MeasurableSpace α] [Fintype Ω] [DecidableEq Ω] {n : ℕ}
variable (μ : Measure α) [IsProbabilityMeasure μ] {ν : α → (Fin n → Ω) → ℝ}
private lemma int_covFrobSq_div (hn : 1 ≤ n) (hm : ∀ σ, Measurable (fun ω => ν ω σ))
    (hpmf : ∀ ω, IsSpinPMF (ν ω)) : Integrable (fun ω => covFrobSq (ν ω) / ((n : ℝ) ^ 2)) μ :=
  integrable_nonneg_of_le μ ((measurable_covFrobSq hm).div_const _)
    (fun _ => div_nonneg (covFrobSq_nonneg _) (sq_nonneg _))
    (fun ω => covFrobSq_div_le_six hn (hpmf ω))
private lemma int_sqrt_covFrobSq_div (hn : 1 ≤ n) (hm : ∀ σ, Measurable (fun ω => ν ω σ))
    (hpmf : ∀ ω, IsSpinPMF (ν ω)) :
    Integrable (fun ω => Real.sqrt (covFrobSq (ν ω) / ((n : ℝ) ^ 2))) μ :=
  integrable_nonneg_of_le μ (((measurable_covFrobSq hm).div_const _).sqrt)
    (fun _ => Real.sqrt_nonneg _) (fun ω => Real.sqrt_le_sqrt (covFrobSq_div_le_six hn (hpmf ω)))
private lemma int_covOpNorm_div (hn : 1 ≤ n) (hm : ∀ σ, Measurable (fun ω => ν ω σ))
    (hpmf : ∀ ω, IsSpinPMF (ν ω)) : Integrable (fun ω => covOpNorm (ν ω) / (n : ℝ)) μ :=
  integrable_nonneg_of_le μ ((measurable_covOpNorm hm).div_const _)
    (fun _ => div_nonneg (covOpNorm_nonneg _) (Nat.cast_nonneg _))
    (fun ω => covOpNorm_div_le_sqrt_six hn (hpmf ω))
private lemma int_sqrt_covOpNorm_div (hn : 1 ≤ n) (hm : ∀ σ, Measurable (fun ω => ν ω σ))
    (hpmf : ∀ ω, IsSpinPMF (ν ω)) :
    Integrable (fun ω => Real.sqrt (covOpNorm (ν ω) / (n : ℝ))) μ :=
  integrable_nonneg_of_le μ (((measurable_covOpNorm hm).div_const _).sqrt)
    (fun _ => Real.sqrt_nonneg _)
    (fun ω => Real.sqrt_le_sqrt (covOpNorm_div_le_sqrt_six hn (hpmf ω)))
end IntHelpers

/-- **Lemma 4.18 (`lem:rs-overlap-characterization`)**: for random probability measures `ν n` on
`Ω^n` along any filter `l ≤ atTop`:
1. Pairwise TV decorrelation holds iff `𝔼[‖Σ_{ν_n}‖_F² / n²] → 0`.
2. Pairwise TV decorrelation implies `𝔼[‖Σ_{ν_n}‖_op / n] → 0`.
3. Pairwise TV decorrelation holds whenever the two-replica overlap `ρ(σ, τ)` under `ν_n ⊗ ν_n`
   concentrates in probability around a deterministic matrix `R : Ω → Ω → ℝ`. -/
theorem rs_overlap_characterization {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    (P : ∀ n, Measure (α n)) (ν : ∀ n, α n → (Fin n → Ω) → ℝ)
    {l : Filter ℕ} (hl : l ≤ Filter.atTop)
    (hP : ∀ᶠ n in l, IsProbabilityMeasure (P n))
    (hν_meas : ∀ᶠ n in l, ∀ σ : Fin n → Ω, Measurable (fun ω => ν n ω σ))
    (hν_pmf : ∀ᶠ n in l, ∀ ω, IsSpinPMF (ν n ω)) :
    (HasPairwiseDecorrelation P ν l ↔
      Tendsto (fun n => ∫ ω, covFrobSq (ν n ω) / ((n : ℝ) ^ 2) ∂P n) l (𝓝 0)) ∧
    (HasPairwiseDecorrelation P ν l →
      Tendsto (fun n => ∫ ω, covOpNorm (ν n ω) / (n : ℝ) ∂P n) l (𝓝 0)) ∧
    (∀ R : Ω → Ω → ℝ,
      (∀ ε > 0, Tendsto (fun n => ∫ ω, (∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
        if ∃ a b : Ω, ε ≤ |empiricalOverlap σ τ a b - R a b| then ν n ω σ * ν n ω τ else 0)
        ∂P n) l (𝓝 0)) →
      HasPairwiseDecorrelation P ν l) := by
  have h1_ev : ∀ᶠ n in l, 1 ≤ n := hl (Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩)
  have hiff : HasPairwiseDecorrelation P ν l ↔
      Tendsto (fun n => ∫ ω, covFrobSq (ν n ω) / ((n : ℝ) ^ 2) ∂P n) l (𝓝 0) := by
    constructor
    · intro hpair
      refine squeeze_zero' (h1_ev.mono fun _ _ => integral_nonneg fun _ =>
          div_nonneg (covFrobSq_nonneg _) (sq_nonneg _)) ?_
        (by
          simpa only [mul_zero, zero_add] using (hpair.const_mul 4).add
            ((tendsto_const_div_atTop_nhds_zero_nat 2).mono_left hl))
      filter_upwards [h1_ev, hP, hν_meas, hν_pmf] with n hn hPn hm hpmf
      have := hPn
      have hintA := integrable_nonneg_of_le (P n) (measurable_avgPairTVOf hm)
        (fun _ => avgPairTVOf_nonneg _) (fun ω => avgPairTVOf_le_one (hpmf ω))
      have hmono := integral_mono (int_covFrobSq_div (P n) hn hm hpmf)
        ((hintA.const_mul 4).add (integrable_const (2 / (n : ℝ))))
        (fun ω => covFrobSq_div_le_avgPairTVOf hn (hpmf ω))
      dsimp only [Pi.add_apply] at hmono
      rwa [integral_add (hintA.const_mul 4) (integrable_const _), integral_const_mul,
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hmono
    · intro hfrob
      have hsq : Tendsto (fun n => Real.sqrt (∫ ω, covFrobSq (ν n ω) / ((n : ℝ) ^ 2) ∂P n)) l
          (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hfrob
      refine squeeze_zero' (h1_ev.mono fun _ _ => integral_nonneg fun _ => avgPairTVOf_nonneg _)
        ?_ (by simpa only [mul_zero] using hsq.const_mul ((Fintype.card Ω : ℝ) / 2))
      filter_upwards [h1_ev, hP, hν_meas, hν_pmf] with n hn hPn hm hpmf
      have := hPn; have hintS := int_sqrt_covFrobSq_div (P n) hn hm hpmf
      have hmono := integral_mono (integrable_nonneg_of_le (P n) (measurable_avgPairTVOf hm)
          (fun _ => avgPairTVOf_nonneg _) (fun ω => avgPairTVOf_le_one (hpmf ω)))
        (hintS.const_mul ((Fintype.card Ω : ℝ) / 2))
        (fun ω => avgPairTVOf_le_sqrt_covFrobSq hn (ν n ω))
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (integral_sqrt_le_sqrt_integral
        (fun _ => div_nonneg (covFrobSq_nonneg _) (sq_nonneg _))
        (int_covFrobSq_div (P n) hn hm hpmf) hintS) (by positivity))
  refine ⟨hiff, ?_, ?_⟩
  · intro hpair; have hfrob := hiff.mp hpair
    refine squeeze_zero' (h1_ev.mono fun _ _ => integral_nonneg fun _ =>
        div_nonneg (covOpNorm_nonneg _) (Nat.cast_nonneg _)) ?_
      (by simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hfrob)
    filter_upwards [h1_ev, hP, hν_meas, hν_pmf] with n hn hPn hm hpmf
    have := hPn
    exact (integral_mono (int_covOpNorm_div (P n) hn hm hpmf)
        (int_sqrt_covFrobSq_div (P n) hn hm hpmf) fun ω => by
        simpa [Fintype.card_fin] using
          covOpNorm_div_le_sqrt_covFrobSq_div (by simpa using hn) (ν n ω)).trans
      (integral_sqrt_le_sqrt_integral (fun _ => div_nonneg (covFrobSq_nonneg _) (sq_nonneg _))
        (int_covFrobSq_div (P n) hn hm hpmf) (int_sqrt_covFrobSq_div (P n) hn hm hpmf))
  · intro R hconc; rw [hiff, Metric.tendsto_nhds]; intro η hη
    set c : ℝ := ∑ a : Ω, R a a; set s : ℝ := (Fintype.card Ω : ℝ)
    have hs_pos : 0 < s := Nat.cast_pos.mpr Fintype.card_pos
    set δ : ℝ := Real.sqrt (η / 2) / s; have hM_pos : 0 < (1 + |c|) ^ 2 := by positivity
    have hbad_ev := (Metric.tendsto_nhds.mp (hconc δ (by positivity))) (η / (2 * (1 + |c|) ^ 2))
      (by positivity)
    filter_upwards [h1_ev, hP, hν_meas, hν_pmf, hbad_ev] with n hn hPn hm hpmf hbad
    have := hPn
    let bad : α n → ℝ := fun ω => ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
      if ∃ a b : Ω, δ ≤ |empiricalOverlap σ τ a b - R a b| then ν n ω σ * ν n ω τ else 0
    have hbad_nn : ∀ ω, 0 ≤ bad ω := fun ω => Finset.sum_nonneg fun σ _ =>
      Finset.sum_nonneg fun τ _ => by
        split_ifs <;> first | exact le_rfl | exact mul_nonneg ((hpmf ω).1 σ) ((hpmf ω).1 τ)
    have hpt : ∀ ω, covFrobSq (ν n ω) / ((n : ℝ) ^ 2) ≤ η / 2 + (1 + |c|) ^ 2 * bad ω := by
      intro ω; have h1 := covFrobSq_div_le_overlapTrace_sq (by simpa using hn) (hpmf ω) c
      simp only [Fintype.card_fin] at h1
      refine h1.trans ((Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_).trans_eq (by
        rw [show ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω, ((η / 2) * (ν n ω σ * ν n ω τ) +
            (1 + |c|) ^ 2 * (if ∃ a b : Ω, δ ≤ |empiricalOverlap σ τ a b - R a b| then
              ν n ω σ * ν n ω τ else 0)) =
            (η / 2) * ((∑ σ : Fin n → Ω, ν n ω σ) * (∑ τ : Fin n → Ω, ν n ω τ)) +
            (1 + |c|) ^ 2 * bad ω by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [← Finset.sum_mul],
          (hpmf ω).2, mul_one, mul_one]))
      have hnn := mul_nonneg ((hpmf ω).1 σ) ((hpmf ω).1 τ)
      by_cases hcond : ∃ a b : Ω, δ ≤ |empiricalOverlap σ τ a b - R a b|
      · simp only [hcond, ↓reduceIte]
        have hsq : (overlapTrace σ τ - c) ^ 2 ≤ (1 + |c|) ^ 2 := by
          rw [← sq_abs (overlapTrace σ τ - c)]
          refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
          rw [abs_of_nonneg (overlapTrace_nonneg σ τ)]
          linarith [overlapTrace_le_one (by simpa using hn) σ τ]
        nlinarith [mul_nonneg (show 0 ≤ η / 2 by positivity) hnn]
      · simp only [hcond, ↓reduceIte, mul_zero, add_zero]; push Not at hcond
        have htr : |overlapTrace σ τ - c| ≤ Real.sqrt (η / 2) := by
          rw [show overlapTrace σ τ - c = ∑ a : Ω, (empiricalOverlap σ τ a a - R a a) by
            simp only [overlapTrace, c, Finset.sum_sub_distrib]]
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun a _ => (hcond a a).le).trans_eq ?_)
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change s * (Real.sqrt (η / 2) / s) = Real.sqrt (η / 2); field_simp [hs_pos.ne']
        have hsq : (overlapTrace σ τ - c) ^ 2 ≤ η / 2 := by
          rw [← sq_abs (overlapTrace σ τ - c)]
          exact (pow_le_pow_left₀ (abs_nonneg _) htr 2).trans_eq (Real.sq_sqrt (by positivity))
        nlinarith
    have hintB := integrable_nonneg_of_le (P n) (Finset.measurable_sum _ fun σ _ =>
      Finset.measurable_sum _ fun τ _ => by
        by_cases h : ∃ a b : Ω, δ ≤ |empiricalOverlap σ τ a b - R a b|
        · simp only [h, ↓reduceIte]; exact (hm σ).mul (hm τ)
        · simp only [h, ↓reduceIte]; exact measurable_const) hbad_nn fun ω =>
      (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => by
        split_ifs <;> first | exact le_rfl |
          exact mul_nonneg ((hpmf ω).1 σ) ((hpmf ω).1 τ)).trans_eq
        (by rw [← Finset.sum_mul_sum, (hpmf ω).2, mul_one])
    have hmono := integral_mono (int_covFrobSq_div (P n) hn hm hpmf)
      ((integrable_const (η / 2)).add (hintB.const_mul ((1 + |c|) ^ 2))) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (integrable_const _) (hintB.const_mul _), integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul] at hmono
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
      div_nonneg (covFrobSq_nonneg _) (sq_nonneg _))]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg hbad_nn)] at hbad
    have hmul : (1 + |c|) ^ 2 * ∫ ω, bad ω ∂P n < η / 2 :=
      (mul_lt_mul_of_pos_left hbad hM_pos).trans_eq (by field_simp [hM_pos.ne'])
    linarith

/-- **Lemma A.1 (`lem:rs-measure-properties`)**: if random probability measures `ν n` on `Ω^n`
satisfy pairwise decorrelation along a filter `l ≤ atTop`, then:
1. *(Multi-point factorization)* For every fixed `k ≥ 1`, `𝔼[avgKPointTV (ν n) k] → 0`.
2. *(Stability under bounded-density tilts)* For any random probability measures `ν' n` with
   `ν' n ω σ ≤ C * ν n ω σ` (`1 ≤ C`), `𝔼[avgMarginalTV (ν' n) (ν n)] → 0` and
   `avgMarginalTV (ν' n) (ν n) → 0` in probability. -/
theorem rs_measure_properties {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    (P : ∀ n, Measure (α n)) (ν : ∀ n, α n → (Fin n → Ω) → ℝ)
    {l : Filter ℕ} (hl : l ≤ Filter.atTop)
    (hP : ∀ᶠ n in l, IsProbabilityMeasure (P n))
    (hν_meas : ∀ᶠ n in l, ∀ σ : Fin n → Ω, Measurable (fun ω => ν n ω σ))
    (hν_pmf : ∀ᶠ n in l, ∀ ω, IsSpinPMF (ν n ω))
    (hpair : HasPairwiseDecorrelation P ν l) :
    (∀ k : ℕ, 1 ≤ k → Tendsto (fun n => ∫ ω, avgKPointTV (ν n ω) k ∂P n) l (𝓝 0)) ∧
    (∀ (C : ℝ) (ν' : ∀ n, α n → (Fin n → Ω) → ℝ), 1 ≤ C →
      (∀ᶠ n in l, ∀ σ : Fin n → Ω, Measurable (fun ω => ν' n ω σ)) →
      (∀ᶠ n in l, ∀ ω, IsSpinPMF (ν' n ω)) →
      (∀ᶠ n in l, ∀ ω σ, ν' n ω σ ≤ C * ν n ω σ) →
      Tendsto (fun n => ∫ ω, avgMarginalTV (ν' n ω) (ν n ω) ∂P n) l (𝓝 0) ∧
      ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε ≤ avgMarginalTV (ν' n ω) (ν n ω)}) l (𝓝 0)) := by
  have h1_ev : ∀ᶠ n in l, 1 ≤ n := hl (Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩)
  have hsqrt_op : Tendsto (fun n => ∫ ω, Real.sqrt (covOpNorm (ν n ω) / (n : ℝ)) ∂P n) l (𝓝 0) :=
    squeeze_zero' (h1_ev.mono fun _ _ => integral_nonneg fun _ => Real.sqrt_nonneg _)
      (by
        filter_upwards [h1_ev, hP, hν_meas, hν_pmf] with n hn hPn hm hpmf
        have := hPn
        exact integral_sqrt_le_sqrt_integral
          (fun _ => div_nonneg (covOpNorm_nonneg _) (Nat.cast_nonneg _))
          (int_covOpNorm_div (P n) hn hm hpmf) (int_sqrt_covOpNorm_div (P n) hn hm hpmf))
      (by
        simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
          ((rs_overlap_characterization P ν hl hP hν_meas hν_pmf).2.1 hpair))
  constructor
  · intro k _hk
    set K : ℝ := (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 2 k, Real.sqrt ((Fintype.card Ω : ℝ) ^ j)
    refine squeeze_zero' (h1_ev.mono fun _ _ => integral_nonneg fun _ => avgKPointTV_nonneg _ _) ?_
      (by simpa only [mul_zero] using hsqrt_op.const_mul K)
    filter_upwards [h1_ev, hP, hν_meas, hν_pmf] with n hn hPn hm hpmf
    have := hPn; rw [← integral_const_mul]
    exact integral_mono (integrable_nonneg_of_le (P n) (measurable_avgKPointTV hm k)
        (fun _ => avgKPointTV_nonneg _ _)
        (fun ω => avgKPointTV_le_one (by simpa using hn) (hpmf ω) k))
      ((int_sqrt_covOpNorm_div (P n) hn hm hpmf).const_mul K) fun ω => by
        simpa [Fintype.card_fin, K] using avgKPointTV_le (by simpa using hn) (hpmf ω) k
  · intro C ν' hC hν'_meas hν'_pmf hle_dens
    set K : ℝ := (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Ω : ℝ) * (C - 1))
    have hmean : Tendsto (fun n => ∫ ω, avgMarginalTV (ν' n ω) (ν n ω) ∂P n) l (𝓝 0) := by
      refine squeeze_zero' (h1_ev.mono fun _ _ => integral_nonneg fun _ => avgMarginalTV_nonneg _ _)
        ?_ (by simpa only [mul_zero] using hsqrt_op.const_mul K)
      filter_upwards [h1_ev, hP, hν_meas, hν_pmf, hν'_meas, hν'_pmf, hle_dens] with
        n hn hPn hm hpmf hm' hpmf' hdens
      have := hPn; rw [← integral_const_mul]
      refine integral_mono (integrable_nonneg_of_le (P n) (measurable_avgMarginalTV hm' hm)
          (fun _ => avgMarginalTV_nonneg _ _)
          (fun ω => avgMarginalTV_le_one (by simpa using hn) (hpmf' ω) (hpmf ω)))
        ((int_sqrt_covOpNorm_div (P n) hn hm hpmf).const_mul K) fun ω => ?_
      have hbd := avgMarginalTV_le_of_density_le (by simpa using hn) (hpmf ω) (hpmf' ω) hC (hdens ω)
      rw [Fintype.card_fin, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (by linarith))] at hbd
      simpa [K, mul_assoc] using hbd
    refine ⟨hmean, fun ε hε => squeeze_zero'
      (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_
      (by simpa only [zero_div] using hmean.div_const ε)⟩
    filter_upwards [h1_ev, hP, hν_meas, hν_pmf, hν'_meas, hν'_pmf] with n hn hPn hm hpmf hm' hpmf'
    have := hPn
    exact measureReal_ge_le_integral_div (fun _ => avgMarginalTV_nonneg _ _)
      (measurable_avgMarginalTV hm' hm) (integrable_nonneg_of_le (P n)
        (measurable_avgMarginalTV hm' hm) (fun _ => avgMarginalTV_nonneg _ _)
        (fun ω => avgMarginalTV_le_one (by simpa using hn) (hpmf' ω) (hpmf ω))) hε

end RandomMeasures

/-! ### 4. Bridges to Gibbs Distributions on Random `d`-Regular Graphs (`rrgMeasure`) -/

section GibbsBridges

/-- Whenever all configuration weights at real `t` have nonnegative real parts on a nonempty spin
space `Ω`, `gibbsProb bk G t` is a valid spin PMF (`IsSpinPMF`). -/
theorem isSpinPMF_gibbsProb {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω]
    (bk : BetheKernel Ω) (G : SimpleGraph V) (t : ℝ)
    (hw : ∀ σ : V → Ω, 0 ≤ (normConfigWeight bk G (t : ℂ) σ).re) :
    IsSpinPMF (gibbsProb bk G t) := ⟨gibbsProb_nonneg bk G t hw, sum_gibbsProb bk G t⟩

/-- Eventually along `admissibleFilter d` (`d ≥ 3`), the uniform `d`-regular graph measure
`rrgMeasure d n` is a probability measure. -/
theorem eventually_isProbabilityMeasure_rrgMeasure {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n in admissibleFilter d, IsProbabilityMeasure (rrgMeasure d n) := by
  obtain ⟨c, hc_pos, hsimp⟩ := simplicity_prob_lower hd
  rw [admissibleFilter, Filter.eventually_inf_principal]
  filter_upwards [hsimp] with n hn hadm
  have := isProbabilityMeasure_cmMeasure hadm
  have : IsProbabilityMeasure ((cmMeasure d n)[|{σ | SimpleGraph.IsSimplePairing σ}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure fun h0 => by
      have hpos := lt_of_lt_of_le hc_pos (hn hadm)
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  rw [← map_cond_isSimplePairing_cmMeasure d n]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

private lemma isFiniteMeasure_rrgMeasure (d n : ℕ) : IsFiniteMeasure (rrgMeasure d n) := by
  by_cases hne : (SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d)).Nonempty
  · have := SimpleGraph.isProbabilityMeasure_uniformPrescribedDegreeMeasure hne; infer_instance
  · rw [rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def,
      Set.not_nonempty_iff_eq_empty.mp hne, ProbabilityTheory.uniformOn_empty_meas]; infer_instance

/-- `avgPairTV bk d n t` is the `rrgMeasure d n`-expectation of `avgPairTVOf (gibbsProb bk G t)`. -/
theorem avgPairTV_eq_integral_avgPairTVOf {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (d n : ℕ) (t : ℝ) :
    avgPairTV bk d n t = ∫ G, avgPairTVOf (gibbsProb bk G t) ∂rrgMeasure d n := by
  have : IsFiniteMeasure (rrgMeasure d n) := isFiniteMeasure_rrgMeasure d n
  simp only [avgPairTV, avgPairTVOf, integral_const_mul]; congr 1
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  exact Finset.sum_congr rfl fun _ _ => (integral_finsetSum _ fun _ _ => Integrable.of_finite).symm

/-- If `Re 𝒵_G(t) > 0` for every graph, eventually along `admissibleFilter d`, then
`PartitionFnPosWHP bk d t`. -/
theorem partitionFnPosWHP_of_eventually_forall {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    {d : ℕ} (t : ℝ)
    (hpos : ∀ᶠ n in admissibleFilter d, ∀ G : SimpleGraph (Fin n),
      0 < (normPartitionFn bk G (t : ℂ)).re) :
    PartitionFnPosWHP bk d t := by
  by_cases hd : 3 ≤ d
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos, eventually_isProbabilityMeasure_rrgMeasure hd] with n hn _
    rw [show {G : SimpleGraph (Fin n) | 0 < (normPartitionFn bk G (t : ℂ)).re} = Set.univ from
      Set.eq_univ_of_forall hn, probReal_univ]
  · have hadm : ∀ᶠ n in admissibleFilter d, AdmissibleN d n :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    rw [PartitionFnPosWHP, Filter.eventually_false_iff_eq_bot.mp (hadm.mono fun _ h => hd h.1)]
    exact Filter.tendsto_bot

/-- `IsReplicaSymmetric` is equivalent to `PartitionFnPosWHP` together with
`HasPairwiseDecorrelation` for `gibbsProb` under `rrgMeasure d n` along `admissibleFilter d`. -/
theorem isReplicaSymmetric_iff_hasPairwiseDecorrelation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (d : ℕ) (t : ℝ) :
    IsReplicaSymmetric bk d t ↔ PartitionFnPosWHP bk d t ∧
      HasPairwiseDecorrelation (fun n => rrgMeasure d n) (fun _ G => gibbsProb bk G t)
        (admissibleFilter d) := by
  simp only [IsReplicaSymmetric, HasPairwiseDecorrelation, avgPairTV_eq_integral_avgPairTVOf]

section GibbsRS
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- **Lemma 4.18 (Gibbs specialization, Frobenius equivalence)**: `IsReplicaSymmetric bk d t` holds
iff `PartitionFnPosWHP bk d t` and `𝔼_{G ∼ 𝒢_{n,d}}[‖Σ_{μ_G}‖_F² / n²] → 0` along
`admissibleFilter d`. -/
theorem isReplicaSymmetric_iff_covFrobSq (bk : BetheKernel Ω) {d : ℕ} (hd : 3 ≤ d) (t : ℝ)
    (hw : ∀ᶠ n in admissibleFilter d, ∀ (G : SimpleGraph (Fin n)) (σ : Fin n → Ω),
      0 ≤ (normConfigWeight bk G (t : ℂ) σ).re) :
    IsReplicaSymmetric bk d t ↔ PartitionFnPosWHP bk d t ∧
      Tendsto (fun n => ∫ G, covFrobSq (gibbsProb bk G t) / ((n : ℝ) ^ 2) ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 0) :=
  (isReplicaSymmetric_iff_hasPairwiseDecorrelation bk d t).trans <| and_congr_right fun _ =>
    (rs_overlap_characterization (fun n => rrgMeasure d n) (fun _ G => gibbsProb bk G t)
      inf_le_left (eventually_isProbabilityMeasure_rrgMeasure hd)
      (Filter.Eventually.of_forall fun _ _ => measurable_of_countable _)
      (hw.mono fun _ h G => isSpinPMF_gibbsProb bk G t (h G))).1

/-- **Lemma 4.18 (Gibbs specialization, operator norm)**: `IsReplicaSymmetric bk d t` implies
`𝔼_{G ∼ 𝒢_{n,d}}[‖Σ_{μ_G}‖_op / n] → 0` along `admissibleFilter d`. -/
theorem isReplicaSymmetric_implies_covOpNorm (bk : BetheKernel Ω) {d : ℕ} (hd : 3 ≤ d) (t : ℝ)
    (hw : ∀ᶠ n in admissibleFilter d, ∀ (G : SimpleGraph (Fin n)) (σ : Fin n → Ω),
      0 ≤ (normConfigWeight bk G (t : ℂ) σ).re) (hrs : IsReplicaSymmetric bk d t) :
    Tendsto (fun n => ∫ G, covOpNorm (gibbsProb bk G t) / (n : ℝ) ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) :=
  (rs_overlap_characterization (fun n => rrgMeasure d n) (fun _ G => gibbsProb bk G t)
    inf_le_left (eventually_isProbabilityMeasure_rrgMeasure hd)
    (Filter.Eventually.of_forall fun _ _ => measurable_of_countable _)
    (hw.mono fun _ h G => isSpinPMF_gibbsProb bk G t (h G))).2.1
    ((isReplicaSymmetric_iff_hasPairwiseDecorrelation bk d t).mp hrs).2

/-- **Lemma 4.18 (Gibbs specialization, overlap concentration ⇒ RS)**: if `Re 𝒵_G(t) > 0` w.h.p.
and the two-replica Gibbs overlap concentrates in probability around a deterministic matrix `R`
under `rrgMeasure d n`, then `IsReplicaSymmetric bk d t`. -/
theorem isReplicaSymmetric_of_overlap_concentration (bk : BetheKernel Ω) {d : ℕ} (hd : 3 ≤ d)
    (t : ℝ) (hw : ∀ᶠ n in admissibleFilter d, ∀ (G : SimpleGraph (Fin n)) (σ : Fin n → Ω),
      0 ≤ (normConfigWeight bk G (t : ℂ) σ).re) (hpos : PartitionFnPosWHP bk d t)
    (R : Ω → Ω → ℝ)
    (hconc : ∀ ε > 0, Tendsto (fun n => ∫ G, (∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
      if ∃ a b : Ω, ε ≤ |empiricalOverlap σ τ a b - R a b| then
        gibbsProb bk G t σ * gibbsProb bk G t τ else 0) ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0)) : IsReplicaSymmetric bk d t :=
  (isReplicaSymmetric_iff_hasPairwiseDecorrelation bk d t).mpr ⟨hpos,
    (rs_overlap_characterization (fun n => rrgMeasure d n) (fun _ G => gibbsProb bk G t)
      inf_le_left (eventually_isProbabilityMeasure_rrgMeasure hd)
      (Filter.Eventually.of_forall fun _ _ => measurable_of_countable _)
      (hw.mono fun _ h G => isSpinPMF_gibbsProb bk G t (h G))).2.2 R hconc⟩

/-- **Lemma A.1(i) (Gibbs specialization)**: `IsReplicaSymmetric bk d t` implies `k`-point
factorization `𝔼_{G ∼ 𝒢_{n,d}}[avgKPointTV (gibbsProb bk G t) k] → 0` for every `k ≥ 1`. -/
theorem isReplicaSymmetric_kPoint_factorization (bk : BetheKernel Ω) {d : ℕ} (hd : 3 ≤ d) (t : ℝ)
    (hw : ∀ᶠ n in admissibleFilter d, ∀ (G : SimpleGraph (Fin n)) (σ : Fin n → Ω),
      0 ≤ (normConfigWeight bk G (t : ℂ) σ).re)
    (hrs : IsReplicaSymmetric bk d t) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n => ∫ G, avgKPointTV (gibbsProb bk G t) k ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) :=
  (rs_measure_properties (fun n => rrgMeasure d n) (fun _ G => gibbsProb bk G t)
    inf_le_left (eventually_isProbabilityMeasure_rrgMeasure hd)
    (Filter.Eventually.of_forall fun _ _ => measurable_of_countable _)
    (hw.mono fun _ h G => isSpinPMF_gibbsProb bk G t (h G))
    ((isReplicaSymmetric_iff_hasPairwiseDecorrelation bk d t).mp hrs).2).1 k hk

/-- **Lemma A.1(ii) (Gibbs specialization)**: under `IsReplicaSymmetric bk d t`, any random spin PMF
`ν' n G` with bounded density `ν' n G σ ≤ C * gibbsProb bk G t σ` (`1 ≤ C`) has single-site
marginals converging to those of `gibbsProb bk G t` in both `L¹` expectation and probability. -/
theorem isReplicaSymmetric_tilt_stability (bk : BetheKernel Ω) {d : ℕ} (hd : 3 ≤ d) (t : ℝ)
    (hw : ∀ᶠ n in admissibleFilter d, ∀ (G : SimpleGraph (Fin n)) (σ : Fin n → Ω),
      0 ≤ (normConfigWeight bk G (t : ℂ) σ).re)
    (hrs : IsReplicaSymmetric bk d t) {C : ℝ} (hC : 1 ≤ C)
    (ν' : ∀ n, SimpleGraph (Fin n) → (Fin n → Ω) → ℝ)
    (hν'_pmf : ∀ᶠ n in admissibleFilter d, ∀ G, IsSpinPMF (ν' n G))
    (hle : ∀ᶠ n in admissibleFilter d, ∀ G σ, ν' n G σ ≤ C * gibbsProb bk G t σ) :
    Tendsto (fun n => ∫ G, avgMarginalTV (ν' n G) (gibbsProb bk G t) ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) ∧
    ∀ ε > 0, Tendsto (fun n => (rrgMeasure d n).real
      {G | ε ≤ avgMarginalTV (ν' n G) (gibbsProb bk G t)}) (admissibleFilter d) (𝓝 0) :=
  (rs_measure_properties (fun n => rrgMeasure d n) (fun _ G => gibbsProb bk G t)
    inf_le_left (eventually_isProbabilityMeasure_rrgMeasure hd)
    (Filter.Eventually.of_forall fun _ _ => measurable_of_countable _)
    (hw.mono fun _ h G => isSpinPMF_gibbsProb bk G t (h G))
    ((isReplicaSymmetric_iff_hasPairwiseDecorrelation bk d t).mp hrs).2).2 C ν' hC
    (Filter.Eventually.of_forall fun _ _ => measurable_of_countable _) hν'_pmf hle

end GibbsRS

end GibbsBridges

end Papers.arxiv_2610_40510
