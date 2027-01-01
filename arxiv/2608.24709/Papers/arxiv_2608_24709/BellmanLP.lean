module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Lucia Pezzetti, Niklas
   Schmid, Florian Dorfler, John Lygeros, "Bounded Linear Programs for Data-Driven Optimal
   Control via Moment-Matching", arXiv:2608.24709 (v1), https://arxiv.org/abs/2608.24709, DOI:
   https://doi.org/10.1109/LCSYS.2026.3706924. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24709.WeightedSpace
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact Bellman Operators and Linear Programming Reformulation for Optimal Control

This module formalizes Section II of Martinelli et al. (`arXiv:2608.24709v1`), establishing the
discounted infinite-horizon optimal control problem, stationary feedback policies, value and
$Q$-functions, the weighted sup-norm Banach space $\mathcal{S}(\mathbf{Z})$ and weighted total
variation measures $\mathcal{M}_+(\mathbf{Z})$ (Hernández-Lerma & Lasserre, Lemma 2.20 and
Assumptions 4.2.1–4.2.2), the Bellman operator $\mathcal{F}$ on $Q$-functions, Banach contraction
and unique fixed point $q^\star$, greedy policy extraction, and the exact linear programming
reformulation of the Bellman inequality.

## Main declarations

- `policyTrajectory`, `policyValue`, `optimalValue`, `policyQValue`, `bellmanOp`.
- `WeightFunction`, `WeightedBoundedFun`, `WeightedMeasurableFun`, `IsFiniteWeightedTV`.
- `bellmanOpWeighted`, `contractingWith_bellmanOpWeighted`, `optimalQWeighted`,
  `optimalQWeighted_fixedPoint`, `eq_optimalQWeighted_of_fixedPoint`,
  `le_optimalQWeighted_of_le_bellmanOp`, `optimalQWeighted_le_policyQValue`,
  `greedyPolicyWeighted_isOptimal`, `optimalValue_eq_sInf_optimalQWeighted`,
  `ae_eq_optimalQWeighted_of_le_bellmanOp_of_integral_ge`.
- `bellmanOpMeasurable`, `contractingWith_bellmanOpMeasurable`, `optimalQMeasurable`,
  `optimalQMeasurable_fixedPoint`, `le_optimalQMeasurable_of_le_bellmanOp`,
  `ae_eq_optimalQMeasurable_of_le_bellmanOp_of_integral_ge`, `measurable_bellmanOp_of_countable`,
  `measurable_optimalQWeighted_of_iterate`.
- `bellmanOp_mono`, `le_bellmanOp_iff_forall_le`, and the unweighted `w ≡ 1` specialization
  (`bellmanOpBounded`, `contractingWith_bellmanOpBounded`, `optimalQ`, `optimalQ_fixedPoint`,
  `le_optimalQ_of_le_bellmanOp`, `optimalValue_eq_sInf_optimalQ`, `greedyPolicy_isOptimal`).

## Source correspondence

In `L-CSS_Final_Version.tex` (Section II):
- Section II (lines 129–159): `policyTrajectory`, `policyValue`, `optimalValue`, `policyQValue`,
  `bellmanOp`, `WeightFunction`, `WeightedBoundedFun`, `WeightedMeasurableFun`,
  `IsFiniteWeightedTV`, `contractingWith_bellmanOpWeighted`, `contractingWith_bellmanOpMeasurable`,
  `optimalQWeighted`, `optimalQMeasurable`, `optimalValue_eq_sInf_optimalQWeighted`,
  and Eq. (2) (`greedyPolicyWeighted_isOptimal`).
- Section II (lines 163–179), Eq. (3) and Eq. (4):
  `le_optimalQWeighted_of_le_bellmanOp`, `ae_eq_optimalQWeighted_of_le_bellmanOp_of_integral_ge`,
  and `le_bellmanOp_iff_forall_le` (exact equivalence between the nonlinear Bellman inequality
  $q(z) \le \mathcal{F}q(z)$ and the relaxed linear constraint
  $q(z) \le \ell(z) + \gamma q(f(z), w)$ for all $(z, w) \in \mathbf{Z} \times \mathbf{U}$).
-/

public section

open Filter BoundedContinuousFunction PaperLib
open scoped Topology NNReal

namespace Papers.arxiv_2608_24709

section CoreDefinitions

variable {X U : Type*}

/-- Closed-loop state trajectory `x_0 = x`, `x_{k+1} = f x_k (π x_k)` induced by a stationary
feedback policy `π : X → U` under discrete-time dynamics `f : X → U → X`. -/
@[expose] def policyTrajectory (f : X → U → X) (π : X → U) (x : X) : ℕ → X
  | 0 => x
  | k + 1 => f (policyTrajectory f π x k) (π (policyTrajectory f π x k))

/-- Definitional recursion for `policyTrajectory`. -/
lemma policyTrajectory_def (f : X → U → X) (π : X → U) (x : X) :
    policyTrajectory f π x = Nat.rec x (fun _ xk ↦ f xk (π xk)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [policyTrajectory, ih]

@[simp, grind =]
lemma policyTrajectory_zero (f : X → U → X) (π : X → U) (x : X) :
    policyTrajectory f π x 0 = x := rfl

@[simp, grind =]
lemma policyTrajectory_succ (f : X → U → X) (π : X → U) (x : X) (k : ℕ) :
    policyTrajectory f π x (k + 1) =
      f (policyTrajectory f π x k) (π (policyTrajectory f π x k)) := rfl

/-- Connection between `policyTrajectory` and `Dynamics.stateRollout`. -/
theorem policyTrajectory_eq_stateRollout (f : X → U → X) (π : X → U) (x : X) :
    policyTrajectory f π x =
      Dynamics.stateRollout (fun _ s u ↦ f s u) x
        (fun k ↦ π (policyTrajectory f π x k)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [policyTrajectory_succ, Dynamics.stateRollout_succ, ih]

/-- Time-shift property of `policyTrajectory`: stepping once from `x` to `f x (π x)` shifts the
closed-loop trajectory by one time step. -/
theorem policyTrajectory_succ_zero (f : X → U → X) (π : X → U) (x : X) (k : ℕ) :
    policyTrajectory f π (f x (π x)) k = policyTrajectory f π x (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [policyTrajectory_succ, ih]

/-- Infinite-horizon discounted cost `v_π(x) = ∑_{k=0}^∞ γ^k ℓ(x_k, π(x_k))` associated to a
stationary feedback policy `π : X → U`. -/
@[expose] noncomputable def policyValue (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    (π : X → U) (x : X) : ℝ :=
  ∑' k : ℕ, γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k))

/-- Definitional equation for `policyValue`. -/
lemma policyValue_def (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) (π : X → U) (x : X) :
    policyValue f ℓ γ π x =
      ∑' k : ℕ, γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k)) := rfl

/-- A stationary policy `π` has a summable discounted cost series from initial state `x`. -/
@[expose] def PolicySummable (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    (π : X → U) (x : X) : Prop :=
  Summable fun k : ℕ ↦ γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k))

/-- Optimal value function `v⋆(x) = inf_π v_π(x)` over stationary feedback policies with summable
discounted cost from `x`, preventing divergent policies (`tsum = 0` in `ℝ`) from undercutting
finite-cost policies. -/
@[expose] noncomputable def optimalValue (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) (x : X) : ℝ :=
  sInf {v : ℝ | ∃ π : X → U, PolicySummable f ℓ γ π x ∧ policyValue f ℓ γ π x = v}

/-- Definitional equation for `optimalValue`. -/
lemma optimalValue_def (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) (x : X) :
    optimalValue f ℓ γ x =
      sInf {v : ℝ | ∃ π : X → U, PolicySummable f ℓ γ π x ∧ policyValue f ℓ γ π x = v} := rfl

/-- Extended-nonnegative-real discounted cost assigning `⊤` to divergent nonnegative cost series. -/
@[expose] noncomputable def extendedPolicyValue (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    (π : X → U) (x : X) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal (γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k)))

/-- Extended-nonnegative-real optimal value over all stationary feedback policies. -/
@[expose] noncomputable def extendedOptimalValue (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    (x : X) : ENNReal :=
  ⨅ π : X → U, extendedPolicyValue f ℓ γ π x

/-- For a summable nonnegative discounted cost series, `extendedPolicyValue` agrees with
`ENNReal.ofReal (policyValue ...)`. -/
theorem extendedPolicyValue_eq_ofReal (f : X → U → X) {ℓ : X → U → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hℓ : ∀ x u, 0 ≤ ℓ x u) {π : X → U} {x : X}
    (hs : PolicySummable f ℓ γ π x) :
    extendedPolicyValue f ℓ γ π x = ENNReal.ofReal (policyValue f ℓ γ π x) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) (hℓ _ _)) hs).symm

/-- For a divergent nonnegative discounted cost series, `extendedPolicyValue` equals `⊤`. -/
theorem extendedPolicyValue_eq_top_of_not_summable (f : X → U → X) {ℓ : X → U → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hℓ : ∀ x u, 0 ≤ ℓ x u) {π : X → U} {x : X}
    (hns : ¬ PolicySummable f ℓ γ π x) :
    extendedPolicyValue f ℓ γ π x = ⊤ := by
  by_contra hne
  exact hns ((ENNReal.summable_toReal hne).congr fun k ↦
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hγ₀ k) (hℓ _ _)))

/-- Policy $Q$-function `q_π(x, u) = ℓ(x, u) + γ v_π(f(x, u))` representing the discounted cost of
applying action `u` at state `x` and following `π` thereafter. -/
@[expose] noncomputable def policyQValue (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    (π : X → U) (z : X × U) : ℝ :=
  ℓ z.1 z.2 + γ * policyValue f ℓ γ π (f z.1 z.2)

/-- Definitional equation for `policyQValue`. -/
lemma policyQValue_def (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) (π : X → U) (z : X × U) :
    policyQValue f ℓ γ π z = ℓ z.1 z.2 + γ * policyValue f ℓ γ π (f z.1 z.2) := rfl

/-- Bellman operator `ℱ q (x, u) = ℓ(x, u) + γ inf_{w ∈ U} q(f(x, u), w)` for $Q$-functions. -/
@[expose] noncomputable def bellmanOp (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    (q : X × U → ℝ) (z : X × U) : ℝ :=
  ℓ z.1 z.2 + γ * sInf (Set.range fun w : U ↦ q (f z.1 z.2, w))

/-- Definitional equation for `bellmanOp`. -/
lemma bellmanOp_def (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) (q : X × U → ℝ) (z : X × U) :
    bellmanOp f ℓ γ q z = ℓ z.1 z.2 + γ * sInf (Set.range fun w : U ↦ q (f z.1 z.2, w)) := rfl

end CoreDefinitions

section ValueAndBellmanProperties

variable {X U : Type*}

/-- Uniform upper bound and summability of the discounted trajectory cost when `0 ≤ ℓ ≤ C` and
`0 ≤ γ < 1`. -/
theorem summable_policyTrajectory_cost (f : X → U → X) {ℓ : X → U → ℝ} {γ C : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (π : X → U) (x : X) :
    Summable fun k : ℕ ↦ γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k)) := by
  have hC : 0 ≤ C := (hℓ_nonneg x (π x)).trans (hℓ_bdd x (π x))
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) (hℓ_nonneg _ _))
    (fun k ↦ mul_le_mul_of_nonneg_left (hℓ_bdd _ _) (pow_nonneg hγ₀ k))
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right C)

/-- Nonnegativity of `policyValue` when the stage cost is nonnegative. -/
theorem policyValue_nonneg (f : X → U → X) {ℓ : X → U → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (π : X → U) (x : X) :
    0 ≤ policyValue f ℓ γ π x :=
  tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) (hℓ_nonneg _ _)

/-- Uniform upper bound `v_π(x) ≤ C / (1 - γ)` when `0 ≤ ℓ ≤ C` and `0 ≤ γ < 1`. -/
theorem policyValue_le_div (f : X → U → X) {ℓ : X → U → ℝ} {γ C : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (π : X → U) (x : X) :
    policyValue f ℓ γ π x ≤ C / (1 - γ) := by
  have hsum := summable_policyTrajectory_cost f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π x
  have hgeom : Summable fun k : ℕ ↦ γ ^ k * C :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right C
  calc policyValue f ℓ γ π x
      ≤ ∑' k : ℕ, γ ^ k * C :=
        hsum.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hℓ_bdd _ _) (pow_nonneg hγ₀ k)) hgeom
    _ = (∑' k : ℕ, γ ^ k) * C := tsum_mul_right
    _ = (1 - γ)⁻¹ * C := by rw [tsum_geometric_of_lt_one hγ₀ hγ₁]
    _ = C / (1 - γ) := by rw [div_eq_inv_mul]

/-- One-step Bellman recursion for the policy value function:
`v_π(x) = ℓ(x, π(x)) + γ v_π(f(x, π(x)))`. -/
theorem policyValue_eq_add_succ (f : X → U → X) {ℓ : X → U → ℝ} {γ C : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (π : X → U) (x : X) :
    policyValue f ℓ γ π x = ℓ x (π x) + γ * policyValue f ℓ γ π (f x (π x)) := by
  have hsum := summable_policyTrajectory_cost f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π x
  rw [policyValue_def, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, policyTrajectory_zero]
  congr 1
  simp_rw [← policyTrajectory_succ_zero f π x, pow_succ', mul_assoc]
  rw [tsum_mul_left, ← policyValue_def]

/-- Policy $Q$-function recursion: `q_π(z) = ℓ(z) + γ q_π(f(z), π(f(z)))`. -/
theorem policyQValue_eq_add_policyQValue_apply (f : X → U → X) {ℓ : X → U → ℝ} {γ C : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (π : X → U) (z : X × U) :
    policyQValue f ℓ γ π z =
      ℓ z.1 z.2 + γ * policyQValue f ℓ γ π (f z.1 z.2, π (f z.1 z.2)) := by
  rw [policyQValue_def, policyValue_eq_add_succ f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π (f z.1 z.2),
    policyQValue_def]

/-- Monotonicity of the Bellman operator `ℱ`: if `q₁ ≤ q₂` pointwise, then `ℱ q₁ ≤ ℱ q₂`. -/
theorem bellmanOp_mono [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) {q₁ q₂ : X × U → ℝ}
    (hbdd : ∀ z : X × U, BddBelow (Set.range fun w : U ↦ q₁ (f z.1 z.2, w)))
    (hle : ∀ z : X × U, q₁ z ≤ q₂ z) (z : X × U) :
    bellmanOp f ℓ γ q₁ z ≤ bellmanOp f ℓ γ q₂ z := by
  simp only [bellmanOp_def]
  have hinf : sInf (Set.range fun w : U ↦ q₁ (f z.1 z.2, w)) ≤
      sInf (Set.range fun w : U ↦ q₂ (f z.1 z.2, w)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    exact (csInf_le (hbdd z) ⟨w, rfl⟩).trans (hle (f z.1 z.2, w))
  exact add_le_add_right (mul_le_mul_of_nonneg_left hinf hγ₀) (ℓ z.1 z.2)

/-- **Exact LP reformulation of the Bellman inequality** (Eq. (3) ↔ Eq. (4)): for any function `q`
whose next-state action values are bounded below, `q(z) ≤ ℱ q(z)` holds for all `z ∈ X × U` if
and only if `q(z) ≤ ℓ(z) + γ q(f(z), w)` holds for all `(z, w) ∈ (X × U) × U`. -/
theorem le_bellmanOp_iff_forall_le [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) {γ : ℝ}
    (hγ : 0 < γ) {q : X × U → ℝ}
    (hbdd : ∀ z : X × U, BddBelow (Set.range fun w : U ↦ q (f z.1 z.2, w))) :
    (∀ z : X × U, q z ≤ bellmanOp f ℓ γ q z) ↔
      ∀ (z : X × U) (w : U), q z ≤ ℓ z.1 z.2 + γ * q (f z.1 z.2, w) := by
  constructor
  · intro hle z w
    have hinf : sInf (Set.range fun u : U ↦ q (f z.1 z.2, u)) ≤ q (f z.1 z.2, w) :=
      csInf_le (hbdd z) ⟨w, rfl⟩
    calc q z ≤ bellmanOp f ℓ γ q z := hle z
      _ = ℓ z.1 z.2 + γ * sInf (Set.range fun u : U ↦ q (f z.1 z.2, u)) := rfl
      _ ≤ ℓ z.1 z.2 + γ * q (f z.1 z.2, w) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hinf hγ.le) (ℓ z.1 z.2)
  · intro hforall z
    rw [bellmanOp_def, ← sub_le_iff_le_add', ← div_le_iff₀' hγ]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    rw [div_le_iff₀' hγ, sub_le_iff_le_add']
    exact hforall z w

end ValueAndBellmanProperties

section WeightedSupNormBanachSpace

section WeightedValueAndBellman

variable {X U : Type*}

/-- Uniform weighted summability of the discounted trajectory cost when `0 ≤ ℓ ≤ C · w`,
`w(f(x, u), u') ≤ α · w(x, u)`, `0 ≤ γ`, `0 ≤ α`, and `γ · α < 1`. -/
theorem summable_policyTrajectory_cost_weighted (f : X → U → X) {ℓ : X → U → ℝ}
    {w : WeightFunction (X × U)} {γ α C : ℝ}
    (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (π : X → U) (x : X) :
    Summable fun k : ℕ ↦ γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k)) := by
  have hw_traj : ∀ k : ℕ, w (policyTrajectory f π x k, π (policyTrajectory f π x k)) ≤
      α ^ k * w (x, π x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [policyTrajectory_succ, pow_succ']
      calc w (f (policyTrajectory f π x k) (π (policyTrajectory f π x k)),
              π (f (policyTrajectory f π x k) (π (policyTrajectory f π x k))))
          ≤ α * w (policyTrajectory f π x k, π (policyTrajectory f π x k)) :=
            hw_drift _ _ _
        _ ≤ α * (α ^ k * w (x, π x)) := mul_le_mul_of_nonneg_left ih hα₀
        _ = α * α ^ k * w (x, π x) := by ring
  have hgeom : Summable fun k : ℕ ↦ (C * w (x, π x)) * (γ * α) ^ k :=
    (summable_geometric_of_lt_one (mul_nonneg hγ₀ hα₀) hγα).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) (hℓ_nonneg _ _)) (fun k ↦ ?_) hgeom
  have hC₀ : 0 ≤ C := by
    have h0 := (hℓ_nonneg x (π x)).trans (hℓ_bdd x (π x))
    exact nonneg_of_mul_nonneg_left h0 (w.pos (x, π x))
  calc γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k))
      ≤ γ ^ k * (C * w (policyTrajectory f π x k, π (policyTrajectory f π x k))) :=
        mul_le_mul_of_nonneg_left (hℓ_bdd _ _) (pow_nonneg hγ₀ k)
    _ ≤ γ ^ k * (C * (α ^ k * w (x, π x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw_traj k) hC₀) (pow_nonneg hγ₀ k)
    _ = (C * w (x, π x)) * (γ * α) ^ k := by rw [mul_pow]; ring

/-- Weighted upper bound `v_π(x) ≤ C · w(x, π(x)) / (1 - γ α)`. -/
theorem policyValue_le_div_weighted (f : X → U → X) {ℓ : X → U → ℝ}
    {w : WeightFunction (X × U)} {γ α C : ℝ}
    (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (π : X → U) (x : X) :
    policyValue f ℓ γ π x ≤ (C * w (x, π x)) / (1 - γ * α) := by
  have hw_traj : ∀ k : ℕ, w (policyTrajectory f π x k, π (policyTrajectory f π x k)) ≤
      α ^ k * w (x, π x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [policyTrajectory_succ, pow_succ']
      exact (hw_drift _ _ _).trans
        ((mul_le_mul_of_nonneg_left ih hα₀).trans_eq (by ring))
  have hC₀ : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((hℓ_nonneg x (π x)).trans (hℓ_bdd x (π x))) (w.pos (x, π x))
  have hsum_term := summable_policyTrajectory_cost_weighted f hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd
    hw_drift π x
  have hsum_geom : Summable fun k : ℕ ↦ (C * w (x, π x)) * (γ * α) ^ k :=
    (summable_geometric_of_lt_one (mul_nonneg hγ₀ hα₀) hγα).mul_left _
  calc policyValue f ℓ γ π x
      ≤ ∑' k : ℕ, (C * w (x, π x)) * (γ * α) ^ k := by
        refine hsum_term.tsum_le_tsum (fun k ↦ ?_) hsum_geom
        calc γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k))
            ≤ γ ^ k * (C * w (policyTrajectory f π x k, π (policyTrajectory f π x k))) :=
              mul_le_mul_of_nonneg_left (hℓ_bdd _ _) (pow_nonneg hγ₀ k)
          _ ≤ γ ^ k * (C * (α ^ k * w (x, π x))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw_traj k) hC₀)
                (pow_nonneg hγ₀ k)
          _ = (C * w (x, π x)) * (γ * α) ^ k := by rw [mul_pow]; ring
    _ = (C * w (x, π x)) * ∑' k : ℕ, (γ * α) ^ k := tsum_mul_left
    _ = (C * w (x, π x)) / (1 - γ * α) := by
        rw [tsum_geometric_of_lt_one (mul_nonneg hγ₀ hα₀) hγα, div_eq_mul_inv]

/-- One-step Bellman recursion for `v_π` under weighted stage costs. -/
theorem policyValue_eq_add_succ_weighted (f : X → U → X) {ℓ : X → U → ℝ}
    {w : WeightFunction (X × U)} {γ α C : ℝ}
    (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (π : X → U) (x : X) :
    policyValue f ℓ γ π x = ℓ x (π x) + γ * policyValue f ℓ γ π (f x (π x)) := by
  rw [policyValue_def,
    (summable_policyTrajectory_cost_weighted f hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd
      hw_drift π x).tsum_eq_zero_add]
  simp only [pow_zero, policyTrajectory_zero, one_mul, pow_succ', mul_assoc, tsum_mul_left,
    ← policyTrajectory_succ_zero]
  rfl

/-- Policy $Q$-function recursion under weighted stage costs. -/
theorem policyQValue_eq_add_policyQValue_apply_weighted (f : X → U → X) {ℓ : X → U → ℝ}
    {w : WeightFunction (X × U)} {γ α C : ℝ}
    (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (π : X → U) (z : X × U) :
    policyQValue f ℓ γ π z =
      ℓ z.1 z.2 + γ * policyQValue f ℓ γ π (f z.1 z.2, π (f z.1 z.2)) := by
  rw [policyQValue_def,
    policyValue_eq_add_succ_weighted f hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift π (f z.1 z.2)]
  rfl

lemma bellmanOp_weighted_bound [Nonempty U]
    {f : X → U → X} {ℓ : X → U → ℝ} {w : WeightFunction (X × U)} {γ α C : ℝ}
    (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (q : WeightedBoundedFun w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : X × U, |bellmanOp f ℓ γ q z| ≤ M * w z := by
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hℓ_bdd₀ : ∀ x u, ℓ x u ≤ C₀ * w (x, u) := fun x u ↦
    (hℓ_bdd x u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (w.pos (x, u)).le)
  refine ⟨C₀ + γ * α * ‖q‖, add_nonneg hC₀ (mul_nonneg (mul_nonneg hγ₀ hα₀) (norm_nonneg _)),
    fun z ↦ ?_⟩
  rw [bellmanOp_def]
  have hbdd : BddBelow (Set.range fun u' : U ↦ q (f z.1 z.2, u')) := by
    refine ⟨-(‖q‖ * (α * w z)), ?_⟩
    rintro _ ⟨u', rfl⟩
    have hq := (abs_le.mp (q.abs_apply_le_norm_mul (f z.1 z.2, u'))).1
    have hw := mul_le_mul_of_nonneg_left (hw_drift z.1 z.2 u') (norm_nonneg q)
    linarith
  have hinf_le : |sInf (Set.range fun u' : U ↦ q (f z.1 z.2, u'))| ≤ α * ‖q‖ * w z := by
    rw [abs_le]
    constructor
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u', rfl⟩
      have hq := (abs_le.mp (q.abs_apply_le_norm_mul (f z.1 z.2, u'))).1
      have hw := mul_le_mul_of_nonneg_left (hw_drift z.1 z.2 u') (norm_nonneg q)
      linarith
    · obtain ⟨u₀⟩ := ‹Nonempty U›
      have hq := (abs_le.mp (q.abs_apply_le_norm_mul (f z.1 z.2, u₀))).2
      have hw := mul_le_mul_of_nonneg_left (hw_drift z.1 z.2 u₀) (norm_nonneg q)
      exact (csInf_le hbdd ⟨u₀, rfl⟩).trans (by linarith)
  calc |ℓ z.1 z.2 + γ * sInf (Set.range fun u' : U ↦ q (f z.1 z.2, u'))|
      ≤ |ℓ z.1 z.2| + |γ * sInf (Set.range fun u' : U ↦ q (f z.1 z.2, u'))| := abs_add_le _ _
    _ = ℓ z.1 z.2 + γ * |sInf (Set.range fun u' : U ↦ q (f z.1 z.2, u'))| := by
      rw [abs_of_nonneg (hℓ_nonneg z.1 z.2), abs_mul, abs_of_nonneg hγ₀]
    _ ≤ C₀ * w z + γ * (α * ‖q‖ * w z) :=
      add_le_add (hℓ_bdd₀ z.1 z.2) (mul_le_mul_of_nonneg_left hinf_le hγ₀)
    _ = (C₀ + γ * α * ‖q‖) * w z := by ring

/-- The Bellman operator acting on the weighted sup-norm Banach space `WeightedBoundedFun w`
(without any `[DiscreteTopology]` assumption). -/
@[expose] noncomputable def bellmanOpWeighted [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (q : WeightedBoundedFun w) : WeightedBoundedFun w :=
  ⟨bellmanOp f ℓ γ q, bellmanOp_weighted_bound hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift q⟩

@[simp, grind =]
lemma bellmanOpWeighted_apply [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (q : WeightedBoundedFun w) (z : X × U) :
    bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift q z = bellmanOp f ℓ γ q z := rfl

/-- **Weighted Bellman contraction**: for `0 ≤ γ`, `0 ≤ α`, `γ · α < 1`, `bellmanOpWeighted` is
a `(γ · α)`-contraction on `WeightedBoundedFun w` (specializing to a `γ`-contraction when
`α = 1`). -/
theorem contractingWith_bellmanOpWeighted [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u)) :
    ContractingWith (⟨γ * α, mul_nonneg hγ₀ hα₀⟩ : ℝ≥0)
      (bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift) := by
  refine ⟨hγα, fun q₁ q₂ ↦ ?_⟩
  let k : ℝ≥0 := ⟨γ * α, mul_nonneg hγ₀ hα₀⟩
  have hk_eq : (k : ENNReal) = ENNReal.ofReal (γ * α) := by
    simp only [k, ENNReal.ofReal, Real.toNNReal_of_nonneg (mul_nonneg hγ₀ hα₀)]
    rfl
  rw [edist_dist, edist_dist, hk_eq, ← ENNReal.ofReal_mul (mul_nonneg hγ₀ hα₀)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [WeightedBoundedFun.dist_le_iff _ _ (mul_nonneg (mul_nonneg hγ₀ hα₀) dist_nonneg)]
  intro z
  simp only [bellmanOpWeighted_apply, bellmanOp_def, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg hγ₀]
  have hbdd₁ : BddBelow (Set.range fun u' : U ↦ q₁ (f z.1 z.2, u')) := by
    refine ⟨-(‖q₁‖ * (α * w z)), ?_⟩
    rintro _ ⟨u', rfl⟩
    have hq := (abs_le.mp (q₁.abs_apply_le_norm_mul (f z.1 z.2, u'))).1
    have hw := mul_le_mul_of_nonneg_left (hw_drift z.1 z.2 u') (norm_nonneg q₁)
    linarith
  have hbdd₂ : BddBelow (Set.range fun u' : U ↦ q₂ (f z.1 z.2, u')) := by
    refine ⟨-(‖q₂‖ * (α * w z)), ?_⟩
    rintro _ ⟨u', rfl⟩
    have hq := (abs_le.mp (q₂.abs_apply_le_norm_mul (f z.1 z.2, u'))).1
    have hw := mul_le_mul_of_nonneg_left (hw_drift z.1 z.2 u') (norm_nonneg q₂)
    linarith
  have hinf : |sInf (Set.range fun u' : U ↦ q₁ (f z.1 z.2, u')) -
      sInf (Set.range fun u' : U ↦ q₂ (f z.1 z.2, u'))| ≤ α * dist q₁ q₂ * w z := by
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u', rfl⟩
      dsimp only
      have h1 : sInf (Set.range fun u'' : U ↦ q₂ (f z.1 z.2, u'')) ≤ q₂ (f z.1 z.2, u') :=
        csInf_le hbdd₂ ⟨u', rfl⟩
      have h2 : q₂ (f z.1 z.2, u') - q₁ (f z.1 z.2, u') ≤ dist q₁ q₂ * (α * w z) := by
        have hd := (abs_le.mp (WeightedBoundedFun.dist_apply_le_dist_mul q₂ q₁
          (f z.1 z.2, u'))).2
        rw [dist_comm] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (hw_drift z.1 z.2 u') dist_nonneg)
      linarith
    · rw [sub_le_comm]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u', rfl⟩
      dsimp only
      have h1 : sInf (Set.range fun u'' : U ↦ q₁ (f z.1 z.2, u'')) ≤ q₁ (f z.1 z.2, u') :=
        csInf_le hbdd₁ ⟨u', rfl⟩
      have h2 : q₁ (f z.1 z.2, u') - q₂ (f z.1 z.2, u') ≤ dist q₁ q₂ * (α * w z) := by
        have hd := (abs_le.mp (WeightedBoundedFun.dist_apply_le_dist_mul q₁ q₂
          (f z.1 z.2, u'))).2
        exact hd.trans (mul_le_mul_of_nonneg_left (hw_drift z.1 z.2 u') dist_nonneg)
      linarith
  calc γ * |sInf (Set.range fun u' : U ↦ q₁ (f z.1 z.2, u')) -
          sInf (Set.range fun u' : U ↦ q₂ (f z.1 z.2, u'))|
      ≤ γ * (α * dist q₁ q₂ * w z) := mul_le_mul_of_nonneg_left hinf hγ₀
    _ = γ * α * dist q₁ q₂ * w z := by ring

/-- Unique weighted-sup-norm fixed point `qOpt` of `ℱ` obtained via Banach's contraction mapping
theorem on `WeightedBoundedFun w`. -/
@[expose] noncomputable def optimalQWeighted [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u)) : WeightedBoundedFun w :=
  ContractingWith.efixedPoint
    (bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift)
    (contractingWith_bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift)
    0 (edist_ne_top 0 _)

/-- Fixed-point equation `ℱ qOpt = qOpt` for `optimalQWeighted`. -/
theorem optimalQWeighted_fixedPoint [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u)) (z : X × U) :
    bellmanOp f ℓ γ (optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift) z =
      optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z := by
  have hCW := contractingWith_bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
  have hfp := ContractingWith.efixedPoint_isFixedPt hCW (x := (0 : WeightedBoundedFun w))
    (edist_ne_top 0 _)
  rw [← bellmanOpWeighted_apply f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift]
  exact DFunLike.congr_fun hfp z

/-- Uniqueness of the weighted fixed point of `ℱ` in `WeightedBoundedFun w`. -/
theorem eq_optimalQWeighted_of_fixedPoint [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (q : WeightedBoundedFun w) (hq : ∀ z : X × U, bellmanOp f ℓ γ q z = q z) :
    q = optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift := by
  have hCW := contractingWith_bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
  have hfp : Function.IsFixedPt
      (bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift) q := by
    ext z
    exact hq z
  exact (hCW.eq_or_edist_eq_top_of_fixedPoints hfp
    (ContractingWith.efixedPoint_isFixedPt hCW (x := (0 : WeightedBoundedFun w))
      (edist_ne_top 0 _))).resolve_right (edist_ne_top q _)

/-- **Weighted Bellman sub-solution bound** (`q ≤ ℱ q ⟹ q ≤ q⋆`). -/
theorem le_optimalQWeighted_of_le_bellmanOp [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (q : WeightedBoundedFun w) (hq : ∀ z : X × U, q z ≤ bellmanOp f ℓ γ q z) :
    ∀ z : X × U, q z ≤ optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z := by
  let F := bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift
  have hiter_mono : ∀ k : ℕ, ∀ z : X × U, q z ≤ (F^[k] q) z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply']
      refine (hq z).trans ?_
      have hbdd : ∀ z' : X × U, BddBelow (Set.range fun u' : U ↦ q (f z'.1 z'.2, u')) :=
        fun z' ↦ ⟨-(‖q‖ * (α * w z')), by
          rintro _ ⟨u', rfl⟩
          have h1 := (abs_le.mp (q.abs_apply_le_norm_mul (f z'.1 z'.2, u'))).1
          have h2 := mul_le_mul_of_nonneg_left (hw_drift z'.1 z'.2 u') (norm_nonneg q)
          linarith⟩
      exact bellmanOp_mono f ℓ hγ₀ hbdd ih z
  intro z
  have hCW := contractingWith_bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
  have hfp_eq : ContractingWith.efixedPoint F hCW q (edist_ne_top q _) =
      optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift :=
    ContractingWith.efixedPoint_eq_of_edist_lt_top hCW (edist_ne_top q _) (edist_ne_top 0 _)
      (edist_ne_top q 0)
  have htend := ContractingWith.tendsto_iterate_efixedPoint hCW (x := q) (edist_ne_top q _)
  rw [hfp_eq] at htend
  have htend_z : Tendsto (fun k : ℕ ↦ (F^[k] q) z) atTop
      (𝓝 (optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (by simpa using (tendsto_iff_dist_tendsto_zero.mp htend).mul_const (w z))
    rw [Real.dist_eq]
    exact WeightedBoundedFun.dist_apply_le_dist_mul _ _ z
  exact ge_of_tendsto htend_z (Eventually.of_forall fun k ↦ hiter_mono k z)

/-- Nonnegativity `0 ≤ optimalQWeighted` when stage costs are nonnegative. -/
theorem optimalQWeighted_nonneg [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u)) (z : X × U) :
    0 ≤ optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z := by
  refine le_optimalQWeighted_of_le_bellmanOp f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift 0
    (fun z' ↦ ?_) z
  simp only [WeightedBoundedFun.zero_apply, bellmanOp_def, Set.range_const, csInf_singleton,
    mul_zero, add_zero]
  exact hℓ_nonneg z'.1 z'.2

/-- Every policy $Q$-function `q_π` satisfies `qOpt ≤ q_π` pointwise in the weighted setting. -/
theorem optimalQWeighted_le_policyQValue [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (π : X → U) (z : X × U) :
    optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z ≤
      policyQValue f ℓ γ π z := by
  let qOpt := optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
  have hqOpt_nonneg : ∀ w', 0 ≤ qOpt w' :=
    optimalQWeighted_nonneg f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
  have hw_traj : ∀ (x : X) (k : ℕ),
      w (policyTrajectory f π x k, π (policyTrajectory f π x k)) ≤ α ^ k * w (x, π x) := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [policyTrajectory_succ, pow_succ']
      exact (hw_drift _ _ _).trans ((mul_le_mul_of_nonneg_left ih hα₀).trans_eq (by ring))
  have hstep : ∀ (k : ℕ) (x : X),
      sInf (Set.range fun u : U ↦ qOpt (x, u)) ≤
        (∑ i ∈ Finset.range k,
          γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
        γ ^ k * sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f π x k, u)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      let xk := policyTrajectory f π x k
      have hbdd_xk : BddBelow (Set.range fun u : U ↦ qOpt (xk, u)) :=
        ⟨0, by rintro _ ⟨u, rfl⟩; exact hqOpt_nonneg _⟩
      have h1 : sInf (Set.range fun u : U ↦ qOpt (xk, u)) ≤ qOpt (xk, π xk) :=
        csInf_le hbdd_xk ⟨π xk, rfl⟩
      have h2 : qOpt (xk, π xk) =
          ℓ xk (π xk) + γ * sInf (Set.range fun u : U ↦ qOpt (f xk (π xk), u)) := by
        rw [← optimalQWeighted_fixedPoint f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
          (xk, π xk), bellmanOp_def]
      calc sInf (Set.range fun u : U ↦ qOpt (x, u))
          ≤ (∑ i ∈ Finset.range k,
              γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
            γ ^ k * sInf (Set.range fun u : U ↦ qOpt (xk, u)) := ih x
        _ ≤ (∑ i ∈ Finset.range k,
              γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
            γ ^ k * (ℓ xk (π xk) + γ * sInf (Set.range fun u : U ↦ qOpt (f xk (π xk), u))) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (h1.trans h2.le) (pow_nonneg hγ₀ k)) _
        _ = (∑ i ∈ Finset.range (k + 1),
              γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
            γ ^ (k + 1) *
              sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f π x (k + 1), u)) := by
          rw [Finset.sum_range_succ, policyTrajectory_succ, pow_succ']
          ring
  have htend_sum : Tendsto
      (fun k : ℕ ↦ ∑ i ∈ Finset.range k,
        γ ^ i * ℓ (policyTrajectory f π (f z.1 z.2) i)
          (π (policyTrajectory f π (f z.1 z.2) i)))
      atTop (𝓝 (policyValue f ℓ γ π (f z.1 z.2))) :=
    (summable_policyTrajectory_cost_weighted f hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift π
      (f z.1 z.2)).hasSum.tendsto_sum_nat
  have htend_rem : Tendsto
      (fun k : ℕ ↦ γ ^ k * sInf (Set.range fun u : U ↦
        qOpt (policyTrajectory f π (f z.1 z.2) k, u)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (mul_nonneg hγ₀ hα₀) hγα).mul_const (‖qOpt‖ * (α * w z)))
    have hinf_nonneg :
        0 ≤ sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f π (f z.1 z.2) k, u)) :=
      le_csInf (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hqOpt_nonneg _)
    have hbdd_k : BddBelow
        (Set.range fun u : U ↦ qOpt (policyTrajectory f π (f z.1 z.2) k, u)) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact hqOpt_nonneg _⟩
    have hinf_le : sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f π (f z.1 z.2) k, u)) ≤
        ‖qOpt‖ * α ^ k * (α * w z) := by
      have hmem := csInf_le hbdd_k ⟨π (policyTrajectory f π (f z.1 z.2) k), rfl⟩
      have hq := (abs_le.mp (qOpt.abs_apply_le_norm_mul
        (policyTrajectory f π (f z.1 z.2) k, π (policyTrajectory f π (f z.1 z.2) k)))).2
      have hw1 := hw_traj (f z.1 z.2) k
      have hw2 := hw_drift z.1 z.2 (π (f z.1 z.2))
      calc sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f π (f z.1 z.2) k, u))
          ≤ qOpt (policyTrajectory f π (f z.1 z.2) k,
              π (policyTrajectory f π (f z.1 z.2) k)) := hmem
        _ ≤ ‖qOpt‖ * w (policyTrajectory f π (f z.1 z.2) k,
              π (policyTrajectory f π (f z.1 z.2) k)) := hq
        _ ≤ ‖qOpt‖ * (α ^ k * w (f z.1 z.2, π (f z.1 z.2))) :=
          mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)
        _ ≤ ‖qOpt‖ * (α ^ k * (α * w z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw2 (pow_nonneg hα₀ k))
            (norm_nonneg _)
        _ = ‖qOpt‖ * α ^ k * (α * w z) := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hγ₀ k) hinf_nonneg)]
    calc γ ^ k * sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f π (f z.1 z.2) k, u))
        ≤ γ ^ k * (‖qOpt‖ * α ^ k * (α * w z)) :=
          mul_le_mul_of_nonneg_left hinf_le (pow_nonneg hγ₀ k)
      _ = (γ * α) ^ k * (‖qOpt‖ * (α * w z)) := by rw [mul_pow]; ring
  have hlim : sInf (Set.range fun u : U ↦ qOpt (f z.1 z.2, u)) ≤
      policyValue f ℓ γ π (f z.1 z.2) := by
    have htot := htend_sum.add htend_rem
    rw [add_zero] at htot
    exact ge_of_tendsto' htot fun k ↦ hstep k (f z.1 z.2)
  calc qOpt z = bellmanOp f ℓ γ qOpt z :=
        (optimalQWeighted_fixedPoint f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z).symm
    _ = ℓ z.1 z.2 + γ * sInf (Set.range fun u : U ↦ qOpt (f z.1 z.2, u)) := rfl
    _ ≤ ℓ z.1 z.2 + γ * policyValue f ℓ γ π (f z.1 z.2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hlim hγ₀) _
    _ = policyQValue f ℓ γ π z := rfl

/-- **Weighted greedy policy optimality** (Eq. (2)): if `πOpt : X → U` attains
`qOpt(x, πOpt(x)) = inf_{u ∈ U} qOpt(x, u)` for every `x : X`, then `q_{πOpt} = qOpt` and
`v_{πOpt}(x) = inf_{u ∈ U} qOpt(x, u) = v⋆(x)`. -/
theorem greedyPolicyWeighted_isOptimal [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (πOpt : X → U)
    (hgreedy : ∀ x : X,
      optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift (x, πOpt x) =
        sInf (Set.range fun u : U ↦
          optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift (x, u))) :
    (∀ z : X × U, policyQValue f ℓ γ πOpt z =
        optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z) ∧
      (∀ x : X, policyValue f ℓ γ πOpt x =
        sInf (Set.range fun u : U ↦
          optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift (x, u))) ∧
      (∀ x : X, policyValue f ℓ γ πOpt x = optimalValue f ℓ γ x) := by
  let qOpt := optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
  have hqOpt_nonneg : ∀ w', 0 ≤ qOpt w' :=
    optimalQWeighted_nonneg f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
  have hw_traj : ∀ (x : X) (k : ℕ),
      w (policyTrajectory f πOpt x k, πOpt (policyTrajectory f πOpt x k)) ≤
        α ^ k * w (x, πOpt x) := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [policyTrajectory_succ, pow_succ']
      exact (hw_drift _ _ _).trans ((mul_le_mul_of_nonneg_left ih hα₀).trans_eq (by ring))
  have hv_eq : ∀ x : X, policyValue f ℓ γ πOpt x = sInf (Set.range fun u : U ↦ qOpt (x, u)) := by
    intro x
    have hstep : ∀ (k : ℕ) (y : X),
        sInf (Set.range fun u : U ↦ qOpt (y, u)) =
          (∑ i ∈ Finset.range k,
            γ ^ i * ℓ (policyTrajectory f πOpt y i) (πOpt (policyTrajectory f πOpt y i))) +
          γ ^ k * sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f πOpt y k, u)) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        let yk := policyTrajectory f πOpt y k
        have h1 : sInf (Set.range fun u : U ↦ qOpt (yk, u)) =
            ℓ yk (πOpt yk) + γ * sInf (Set.range fun u : U ↦ qOpt (f yk (πOpt yk), u)) := by
          rw [← hgreedy yk,
            ← optimalQWeighted_fixedPoint f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
              (yk, πOpt yk), bellmanOp_def]
        rw [ih y, h1, Finset.sum_range_succ, policyTrajectory_succ, pow_succ']
        ring
    have htend_sum : Tendsto
        (fun k : ℕ ↦ ∑ i ∈ Finset.range k,
          γ ^ i * ℓ (policyTrajectory f πOpt x i) (πOpt (policyTrajectory f πOpt x i)))
        atTop (𝓝 (policyValue f ℓ γ πOpt x)) :=
      (summable_policyTrajectory_cost_weighted f hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
        πOpt x).hasSum.tendsto_sum_nat
    have htend_rem : Tendsto
        (fun k : ℕ ↦ γ ^ k * sInf (Set.range fun u : U ↦
          qOpt (policyTrajectory f πOpt x k, u)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (mul_nonneg hγ₀ hα₀) hγα).mul_const (‖qOpt‖ * w (x, πOpt x)))
      have hinf_nonneg :
          0 ≤ sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f πOpt x k, u)) :=
        le_csInf (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hqOpt_nonneg _)
      have hbdd_k : BddBelow (Set.range fun u : U ↦ qOpt (policyTrajectory f πOpt x k, u)) :=
        ⟨0, by rintro _ ⟨u, rfl⟩; exact hqOpt_nonneg _⟩
      have hinf_le : sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f πOpt x k, u)) ≤
          ‖qOpt‖ * α ^ k * w (x, πOpt x) := by
        have hmem := csInf_le hbdd_k ⟨πOpt (policyTrajectory f πOpt x k), rfl⟩
        have hq := (abs_le.mp (qOpt.abs_apply_le_norm_mul
          (policyTrajectory f πOpt x k, πOpt (policyTrajectory f πOpt x k)))).2
        calc sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f πOpt x k, u))
            ≤ qOpt (policyTrajectory f πOpt x k, πOpt (policyTrajectory f πOpt x k)) := hmem
          _ ≤ ‖qOpt‖ * w (policyTrajectory f πOpt x k, πOpt (policyTrajectory f πOpt x k)) := hq
          _ ≤ ‖qOpt‖ * (α ^ k * w (x, πOpt x)) := mul_le_mul_of_nonneg_left (hw_traj x k)
            (norm_nonneg _)
          _ = ‖qOpt‖ * α ^ k * w (x, πOpt x) := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hγ₀ k) hinf_nonneg)]
      calc γ ^ k * sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f πOpt x k, u))
          ≤ γ ^ k * (‖qOpt‖ * α ^ k * w (x, πOpt x)) :=
            mul_le_mul_of_nonneg_left hinf_le (pow_nonneg hγ₀ k)
        _ = (γ * α) ^ k * (‖qOpt‖ * w (x, πOpt x)) := by rw [mul_pow]; ring
    have htot := htend_sum.add htend_rem
    rw [add_zero] at htot
    have hconst : Tendsto (fun _ : ℕ ↦ sInf (Set.range fun u : U ↦ qOpt (x, u))) atTop
        (𝓝 (sInf (Set.range fun u : U ↦ qOpt (x, u)))) := tendsto_const_nhds
    exact tendsto_nhds_unique htot (hconst.congr fun k ↦ hstep k x)
  have hq_eq : ∀ z : X × U, policyQValue f ℓ γ πOpt z = qOpt z := by
    intro z
    rw [policyQValue_def, hv_eq (f z.1 z.2), ← bellmanOp_def,
      optimalQWeighted_fixedPoint f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z]
  refine ⟨hq_eq, hv_eq, fun x ↦ ?_⟩
  rw [optimalValue_def]
  have hS : ∀ π : X → U, PolicySummable f ℓ γ π x := fun π ↦
    summable_policyTrajectory_cost_weighted f hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift π x
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨policyValue f ℓ γ πOpt x, πOpt, hS πOpt, rfl⟩ ?_
    rintro _ ⟨π, -, rfl⟩
    rw [hv_eq x]
    have hbdd : BddBelow (Set.range fun u : U ↦ qOpt (x, u)) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact hqOpt_nonneg _⟩
    calc sInf (Set.range fun u : U ↦ qOpt (x, u))
        ≤ qOpt (x, π x) := csInf_le hbdd ⟨π x, rfl⟩
      _ ≤ policyQValue f ℓ γ π (x, π x) :=
        optimalQWeighted_le_policyQValue f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
          π (x, π x)
      _ = policyValue f ℓ γ π x :=
        (policyValue_eq_add_succ_weighted f hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift π x).symm
  · exact csInf_le ⟨0, by rintro _ ⟨π, -, rfl⟩; exact policyValue_nonneg f hγ₀ hℓ_nonneg π x⟩
      ⟨πOpt, hS πOpt, rfl⟩

/-- **Weighted link between optimal value and $Q$-function** (`v⋆(x) = inf_{u ∈ U} qOpt(x, u)`). -/
theorem optimalValue_eq_sInf_optimalQWeighted [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (πOpt : X → U)
    (hgreedy : ∀ x : X,
      optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift (x, πOpt x) =
        sInf (Set.range fun u : U ↦
          optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift (x, u)))
    (x : X) :
    optimalValue f ℓ γ x =
      sInf (Set.range fun u : U ↦
        optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift (x, u)) := by
  have ⟨_, hv1, hv2⟩ :=
    greedyPolicyWeighted_isOptimal f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift πOpt hgreedy
  exact (hv2 x).symm.trans (hv1 x)

/-- **Almost-everywhere optimality of the exact LP solution over `ℳ_+(Z)`**: for any measure `c`
with finite weighted total variation (`IsFiniteWeightedTV c w`) and measurable `q, qOpt ∈ 𝒮(Z)`,
`q ≤ ℱ q` and `∫ q dc ≥ ∫ qOpt dc` imply `q = qOpt` `c`-almost everywhere (Section II, line 172). -/
theorem ae_eq_optimalQWeighted_of_le_bellmanOp_of_integral_ge [Nonempty U]
    [MeasurableSpace (X × U)] (c : MeasureTheory.Measure (X × U))
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (hc : IsFiniteWeightedTV c w)
    (q : WeightedMeasurableFun w)
    (hq : ∀ z : X × U, q z ≤ bellmanOp f ℓ γ q z)
    (hopt_meas : Measurable (optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift))
    (hint_ge :
      ∫ z : X × U, optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z ∂c ≤
        ∫ z : X × U, q z ∂c) :
    (fun z : X × U ↦ q z) =ᵐ[c]
      fun z : X × U ↦ optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z := by
  let qOptM : WeightedMeasurableFun w :=
    ⟨optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift, hopt_meas⟩
  have hint_q : MeasureTheory.Integrable (fun z : X × U ↦ q z) c := q.integrable hc.1
  have hint_opt : MeasureTheory.Integrable (fun z : X × U ↦ qOptM z) c := qOptM.integrable hc.1
  have hle : ∀ z : X × U, q z ≤ qOptM z :=
    le_optimalQWeighted_of_le_bellmanOp f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
      q.toWeightedBoundedFun hq
  have hint_le : ∫ z : X × U, q z ∂c ≤ ∫ z : X × U, qOptM z ∂c :=
    MeasureTheory.integral_mono hint_q hint_opt hle
  exact (MeasureTheory.integral_eq_iff_of_ae_le hint_q hint_opt (Eventually.of_forall hle)).mp
    (le_antisymm hint_le hint_ge)

/-- Measurability of `bellmanOp` on `WeightedMeasurableFun w` whenever `U` is countable and `f, ℓ`
are measurable. -/
theorem measurable_bellmanOp_of_countable [Countable U]
    [MeasurableSpace X] [MeasurableSpace U]
    {f : X → U → X} {ℓ : X → U → ℝ} {w : WeightFunction (X × U)} {γ : ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (q : WeightedMeasurableFun w) :
    Measurable (bellmanOp f ℓ γ q) := by
  have hinf : Measurable fun z : X × U ↦ ⨅ u' : U, q (f z.1 z.2, u') :=
    Measurable.iInf fun u' ↦ q.measurable_toFun.comp (hf_meas.prodMk measurable_const)
  have hbell : (bellmanOp f ℓ γ q) =
      fun z : X × U ↦ Function.uncurry ℓ z + γ * ⨅ u' : U, q (f z.1 z.2, u') := by
    ext z
    rfl
  rw [hbell]
  exact hℓ_meas.add (measurable_const.mul hinf)

/-- The Bellman operator acting directly on the measurable weighted sup-norm Banach space
`𝒮(Z) = WeightedMeasurableFun w` when `ℱ` preserves measurability. -/
@[expose] noncomputable def bellmanOpMeasurable [Nonempty U] [MeasurableSpace (X × U)]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (hF_meas : ∀ q : WeightedMeasurableFun w, Measurable (bellmanOp f ℓ γ q))
    (q : WeightedMeasurableFun w) : WeightedMeasurableFun w :=
  ⟨bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift q.toWeightedBoundedFun,
    hF_meas q⟩

/-- **Weighted Bellman contraction on `𝒮(Z)`** (`WeightedMeasurableFun w`). -/
theorem contractingWith_bellmanOpMeasurable [Nonempty U] [MeasurableSpace (X × U)]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (hF_meas : ∀ q : WeightedMeasurableFun w, Measurable (bellmanOp f ℓ γ q)) :
    ContractingWith (⟨γ * α, mul_nonneg hγ₀ hα₀⟩ : ℝ≥0)
      (bellmanOpMeasurable f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift hF_meas) := by
  refine ⟨hγα, fun q₁ q₂ ↦ ?_⟩
  exact (contractingWith_bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd
    hw_drift).2 q₁.toWeightedBoundedFun q₂.toWeightedBoundedFun

/-- Unique measurable fixed point `qOpt ∈ 𝒮(Z)` of `bellmanOpMeasurable`. -/
@[expose] noncomputable def optimalQMeasurable [Nonempty U] [MeasurableSpace (X × U)]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (hF_meas : ∀ q : WeightedMeasurableFun w, Measurable (bellmanOp f ℓ γ q)) :
    WeightedMeasurableFun w :=
  ContractingWith.efixedPoint
    (bellmanOpMeasurable f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift hF_meas)
    (contractingWith_bellmanOpMeasurable f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift hF_meas)
    0 (edist_ne_top 0 _)

/-- Fixed-point equation `ℱ qOpt = qOpt` in `𝒮(Z)`. -/
theorem optimalQMeasurable_fixedPoint [Nonempty U] [MeasurableSpace (X × U)]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (hF_meas : ∀ q : WeightedMeasurableFun w, Measurable (bellmanOp f ℓ γ q)) (z : X × U) :
    bellmanOp f ℓ γ
        (optimalQMeasurable f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift hF_meas) z =
      optimalQMeasurable f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift hF_meas z := by
  have hCW := contractingWith_bellmanOpMeasurable f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd
    hw_drift hF_meas
  have hfp := ContractingWith.efixedPoint_isFixedPt hCW (x := (0 : WeightedMeasurableFun w))
    (edist_ne_top 0 _)
  exact DFunLike.congr_fun hfp z

/-- **Weighted Bellman sub-solution bound in `𝒮(Z)`** (`q ≤ ℱ q ⟹ q ≤ q⋆`). -/
theorem le_optimalQMeasurable_of_le_bellmanOp [Nonempty U] [MeasurableSpace (X × U)]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (hF_meas : ∀ q : WeightedMeasurableFun w, Measurable (bellmanOp f ℓ γ q))
    (q : WeightedMeasurableFun w) (hq : ∀ z : X × U, q z ≤ bellmanOp f ℓ γ q z) :
    ∀ z : X × U, q z ≤
      optimalQMeasurable f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift hF_meas z := by
  let F := bellmanOpMeasurable f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift hF_meas
  have hiter_mono : ∀ k : ℕ, ∀ z : X × U, q z ≤ (F^[k] q) z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply']
      refine (hq z).trans ?_
      have hbdd : ∀ z' : X × U, BddBelow (Set.range fun u' : U ↦ q (f z'.1 z'.2, u')) :=
        fun z' ↦ ⟨-(‖q‖ * (α * w z')), by
          rintro _ ⟨u', rfl⟩
          have h1 := (abs_le.mp (q.abs_apply_le_norm_mul (f z'.1 z'.2, u'))).1
          have h2 := mul_le_mul_of_nonneg_left (hw_drift z'.1 z'.2 u') (norm_nonneg q)
          linarith⟩
      exact bellmanOp_mono f ℓ hγ₀ hbdd ih z
  intro z
  have hCW := contractingWith_bellmanOpMeasurable f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd
    hw_drift hF_meas
  have hfp_eq : ContractingWith.efixedPoint F hCW q (edist_ne_top q _) =
      optimalQMeasurable f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift hF_meas :=
    ContractingWith.efixedPoint_eq_of_edist_lt_top hCW (edist_ne_top q _) (edist_ne_top 0 _)
      (edist_ne_top q 0)
  have htend := ContractingWith.tendsto_iterate_efixedPoint hCW (x := q) (edist_ne_top q _)
  rw [hfp_eq] at htend
  have htend_z : Tendsto (fun k : ℕ ↦ (F^[k] q) z) atTop (𝓝 (optimalQMeasurable
      f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift hF_meas z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (by simpa using (tendsto_iff_dist_tendsto_zero.mp htend).mul_const (w z))
    rw [Real.dist_eq]
    exact WeightedMeasurableFun.dist_apply_le_dist_mul _ _ z
  exact ge_of_tendsto htend_z (Eventually.of_forall fun k ↦ hiter_mono k z)

/-- **Almost-everywhere optimality of the exact LP solution directly in `𝒮(Z)`**
(Section II, line 172). -/
theorem ae_eq_optimalQMeasurable_of_le_bellmanOp_of_integral_ge [Nonempty U]
    [MeasurableSpace (X × U)] (c : MeasureTheory.Measure (X × U))
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (hF_meas : ∀ q : WeightedMeasurableFun w, Measurable (bellmanOp f ℓ γ q))
    (hc : IsFiniteWeightedTV c w)
    (q : WeightedMeasurableFun w) (hq : ∀ z : X × U, q z ≤ bellmanOp f ℓ γ q z)
    (hint_ge :
      ∫ z : X × U,
          optimalQMeasurable f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift hF_meas z ∂c ≤
        ∫ z : X × U, q z ∂c) :
    (fun z : X × U ↦ q z) =ᵐ[c] fun z : X × U ↦
      optimalQMeasurable f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift hF_meas z := by
  let qOpt := optimalQMeasurable f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift hF_meas
  have hint_q : MeasureTheory.Integrable (fun z : X × U ↦ q z) c := q.integrable hc.1
  have hint_opt : MeasureTheory.Integrable (fun z : X × U ↦ qOpt z) c := qOpt.integrable hc.1
  have hle : ∀ z : X × U, q z ≤ qOpt z :=
    le_optimalQMeasurable_of_le_bellmanOp f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd
      hw_drift hF_meas q hq
  have hint_le : ∫ z : X × U, q z ∂c ≤ ∫ z : X × U, qOpt z ∂c :=
    MeasureTheory.integral_mono hint_q hint_opt hle
  exact (MeasureTheory.integral_eq_iff_of_ae_le hint_q hint_opt
    (Eventually.of_forall hle)).mp (le_antisymm hint_le hint_ge)

/-- Measurability of `optimalQWeighted` whenever all Bellman iterates starting at `0` are
measurable (e.g. countable `U`, or continuous/LSC iterates under Assumptions 4.2.1–4.2.2). -/
theorem measurable_optimalQWeighted_of_iterate [Nonempty U] [MeasurableSpace (X × U)]
    (f : X → U → X) (ℓ : X → U → ℝ) (w : WeightFunction (X × U)) (γ α : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hγα : γ * α < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C * w (x, u))
    (hw_drift : ∀ x u u', w (f x u, u') ≤ α * w (x, u))
    (hiter : ∀ k : ℕ, Measurable
      ((bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift)^[k] 0)) :
    Measurable (optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift) := by
  have hCW := contractingWith_bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift
  have htend := ContractingWith.tendsto_iterate_efixedPoint hCW
    (x := (0 : WeightedBoundedFun w)) (edist_ne_top 0 _)
  have hpt : ∀ z : X × U, Tendsto
      (fun k : ℕ ↦ ((bellmanOpWeighted f ℓ w γ α hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift)^[k] 0) z)
      atTop (𝓝 (optimalQWeighted f ℓ w γ α hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd hw_drift z)) := by
    intro z
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (by simpa using (tendsto_iff_dist_tendsto_zero.mp htend).mul_const (w z))
    rw [Real.dist_eq]
    exact WeightedBoundedFun.dist_apply_le_dist_mul _ _ z
  exact measurable_of_tendsto_metrizable hiter (tendsto_pi_nhds.mpr hpt)

end WeightedValueAndBellman

/-- Non-vacuity witness for the measurable weighted sup-norm Banach space `𝒮(Z)` and `ℳ_+(Z)`
with unbounded quadratic stage cost `ℓ(x, u) = x^2 + u` on `X = ℝ`, `U = Fin 2`
(no discrete topology). -/
example :
    let w : WeightFunction (ℝ × Fin 2) :=
      ⟨fun z ↦ 1 + z.1 ^ 2, fun z ↦ by nlinarith [sq_nonneg z.1]⟩
    let f : ℝ → Fin 2 → ℝ := fun x _ ↦ x / 2
    let ℓ : ℝ → Fin 2 → ℝ := fun x u ↦ x ^ 2 + (u : ℕ)
    have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hα₀ : (0 : ℝ) ≤ 1 := by norm_num
    have hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u := fun x u ↦ by positivity
    have hℓ_bdd : ∀ x u, ℓ x u ≤ 2 * w (x, u) := fun x u ↦ by
      have hu : ((u : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp u.isLt
      change x ^ 2 + ((u : ℕ) : ℝ) ≤ 2 * (1 + x ^ 2)
      nlinarith [sq_nonneg x]
    have hw_drift : ∀ x u u', w (f x u, u') ≤ 1 * w (x, u) := fun x _ _ ↦ by
      change 1 + (x / 2) ^ 2 ≤ 1 * (1 + x ^ 2)
      nlinarith [sq_nonneg x]
    have hf_meas : Measurable (Function.uncurry f) :=
      measurable_fst.div_const 2
    have hℓ_meas : Measurable (Function.uncurry ℓ) := by
      dsimp [Function.uncurry, ℓ]
      exact (measurable_fst.pow_const 2).add
        ((measurable_from_top (f := fun u : Fin 2 ↦ ((u : ℕ) : ℝ))).comp measurable_snd)
    have hF_meas : ∀ q : WeightedMeasurableFun w, Measurable (bellmanOp f ℓ (1 / 2) q) :=
      measurable_bellmanOp_of_countable hf_meas hℓ_meas
    IsFiniteWeightedTV (MeasureTheory.Measure.dirac ((0 : ℝ), (0 : Fin 2))) w ∧
      ContractingWith (⟨(1 / 2 : ℝ) * 1, mul_nonneg hγ₀ hα₀⟩ : ℝ≥0)
        (bellmanOpMeasurable f ℓ w (1 / 2) 1 hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift hF_meas) := by
  intro w f ℓ hγ₀ hα₀ hℓ_nonneg hℓ_bdd hw_drift hf_meas hℓ_meas hF_meas
  have hγα : (1 / 2 : ℝ) * 1 < 1 := by norm_num
  refine ⟨⟨MeasureTheory.integrable_dirac (eNorm_lt_top), by simp⟩, ?_⟩
  exact contractingWith_bellmanOpMeasurable f ℓ w (1 / 2) 1 hγ₀ hα₀ hγα hℓ_nonneg hℓ_bdd
    hw_drift hF_meas

end WeightedSupNormBanachSpace

section BellmanContractionAndFixedPoint

variable {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
  [DiscreteTopology X] [DiscreteTopology U]

omit [DiscreteTopology X] [DiscreteTopology U] in
/-- Sup-norm bound on `bellmanOp` applied to a bounded function `q : (X × U) →ᵇ ℝ`. -/
lemma bellmanOp_bounded_aux [Nonempty U]
    {f : X → U → X} {ℓ : X → U → ℝ} {γ C : ℝ}
    (hγ₀ : 0 ≤ γ) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) :
    ∃ B : ℝ, ∀ z₁ z₂ : X × U, dist (bellmanOp f ℓ γ q z₁) (bellmanOp f ℓ γ q z₂) ≤ B := by
  have hq_bdd : ∀ z : X × U, |q z| ≤ ‖q‖ := fun z ↦ by
    simpa [Real.norm_eq_abs] using norm_coe_le_norm q z
  have hF_bound : ∀ z : X × U, |bellmanOp f ℓ γ q z| ≤ C + γ * ‖q‖ := by
    intro z
    rw [bellmanOp_def]
    have hinf_le : |sInf (Set.range fun w : U ↦ q (f z.1 z.2, w))| ≤ ‖q‖ := by
      rw [abs_le]
      constructor
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨w, rfl⟩
        exact (abs_le.mp (hq_bdd (f z.1 z.2, w))).1
      · obtain ⟨w₀⟩ := ‹Nonempty U›
        have hbdd : BddBelow (Set.range fun w : U ↦ q (f z.1 z.2, w)) :=
          ⟨-‖q‖, by rintro _ ⟨w, rfl⟩; exact (abs_le.mp (hq_bdd _)).1⟩
        exact (csInf_le hbdd ⟨w₀, rfl⟩).trans (abs_le.mp (hq_bdd _)).2
    calc |ℓ z.1 z.2 + γ * sInf (Set.range fun w : U ↦ q (f z.1 z.2, w))|
        ≤ |ℓ z.1 z.2| + |γ * sInf (Set.range fun w : U ↦ q (f z.1 z.2, w))| := abs_add_le _ _
      _ = ℓ z.1 z.2 + γ * |sInf (Set.range fun w : U ↦ q (f z.1 z.2, w))| := by
        rw [abs_of_nonneg (hℓ_nonneg z.1 z.2), abs_mul, abs_of_nonneg hγ₀]
      _ ≤ C + γ * ‖q‖ := add_le_add (hℓ_bdd z.1 z.2) (mul_le_mul_of_nonneg_left hinf_le hγ₀)
  refine ⟨2 * (C + γ * ‖q‖), fun z₁ z₂ ↦ ?_⟩
  rw [Real.dist_eq]
  calc |bellmanOp f ℓ γ q z₁ - bellmanOp f ℓ γ q z₂|
      ≤ |bellmanOp f ℓ γ q z₁| + |bellmanOp f ℓ γ q z₂| := abs_sub _ _
    _ ≤ (C + γ * ‖q‖) + (C + γ * ‖q‖) := add_le_add (hF_bound z₁) (hF_bound z₂)
    _ = 2 * (C + γ * ‖q‖) := by ring

/-- The Bellman operator acting on the Banach space `(X × U) →ᵇ ℝ` of bounded functions on
`X × U`. -/
@[expose] noncomputable def bellmanOpBounded [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) : (X × U) →ᵇ ℝ :=
  mkOfBound ⟨bellmanOp f ℓ γ q, continuous_of_discreteTopology⟩ _
    (bellmanOp_bounded_aux hγ₀ hℓ_nonneg hℓ_bdd q).choose_spec

@[simp, grind =]
lemma bellmanOpBounded_apply [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) (z : X × U) :
    bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd q z = bellmanOp f ℓ γ q z := rfl

/-- **Contraction property of the Bellman operator**: for `0 ≤ γ < 1`, `bellmanOpBounded` is a
`γ`-contraction on `(X × U) →ᵇ ℝ`. -/
theorem contractingWith_bellmanOpBounded [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd) := by
  refine ⟨hγ₁, fun q₁ q₂ ↦ ?_⟩
  let g : ℝ≥0 := ⟨γ, hγ₀⟩
  have hγ_eq : (g : ENNReal) = ENNReal.ofReal γ := by
    simp only [g, ENNReal.ofReal, Real.toNNReal_of_nonneg hγ₀]
    rfl
  rw [edist_dist, edist_dist, hγ_eq, ← ENNReal.ofReal_mul hγ₀]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_le (mul_nonneg hγ₀ dist_nonneg)]
  intro z
  simp only [bellmanOpBounded_apply, bellmanOp_def, Real.dist_eq, add_sub_add_left_eq_sub,
    ← mul_sub, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  have hbdd₁ : BddBelow (Set.range fun w : U ↦ q₁ (f z.1 z.2, w)) :=
    ⟨-‖q₁‖, by rintro _ ⟨w, rfl⟩; exact (abs_le.mp (by simpa using norm_coe_le_norm q₁ _)).1⟩
  have hbdd₂ : BddBelow (Set.range fun w : U ↦ q₂ (f z.1 z.2, w)) :=
    ⟨-‖q₂‖, by rintro _ ⟨w, rfl⟩; exact (abs_le.mp (by simpa using norm_coe_le_norm q₂ _)).1⟩
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    have h1 : sInf (Set.range fun u : U ↦ q₂ (f z.1 z.2, u)) ≤ q₂ (f z.1 z.2, w) :=
      csInf_le hbdd₂ ⟨w, rfl⟩
    have h2 : q₂ (f z.1 z.2, w) - q₁ (f z.1 z.2, w) ≤ dist q₁ q₂ := by
      have hdist : dist (q₂ (f z.1 z.2, w)) (q₁ (f z.1 z.2, w)) ≤ dist q₂ q₁ :=
        dist_coe_le_dist (f z.1 z.2, w)
      rw [Real.dist_eq, dist_comm] at hdist
      exact (le_abs_self _).trans hdist
    linarith
  · rw [sub_le_comm]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    have h1 : sInf (Set.range fun u : U ↦ q₁ (f z.1 z.2, u)) ≤ q₁ (f z.1 z.2, w) :=
      csInf_le hbdd₁ ⟨w, rfl⟩
    have h2 : q₁ (f z.1 z.2, w) - q₂ (f z.1 z.2, w) ≤ dist q₁ q₂ := by
      have hdist : dist (q₁ (f z.1 z.2, w)) (q₂ (f z.1 z.2, w)) ≤ dist q₁ q₂ :=
        dist_coe_le_dist (f z.1 z.2, w)
      rw [Real.dist_eq] at hdist
      exact (le_abs_self _).trans hdist
    linarith

/-- Unique bounded fixed point `qOpt` of the Bellman operator `ℱ` obtained via Banach's
contraction mapping theorem. -/
@[expose] noncomputable def optimalQ [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C) : (X × U) →ᵇ ℝ :=
  ContractingWith.efixedPoint (bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd)
    (contractingWith_bellmanOpBounded f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd) 0 (edist_ne_top 0 _)

/-- Fixed-point equation `ℱ qOpt = qOpt` for `optimalQ`. -/
theorem optimalQ_fixedPoint [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C) (z : X × U) :
    bellmanOp f ℓ γ (optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd) z =
      optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z := by
  have hCW := contractingWith_bellmanOpBounded f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd
  have hfp := ContractingWith.efixedPoint_isFixedPt hCW (x := (0 : (X × U) →ᵇ ℝ))
    (edist_ne_top 0 _)
  rw [← bellmanOpBounded_apply f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd]
  exact DFunLike.congr_fun hfp z

/-- Uniqueness of the bounded fixed point of the Bellman operator `ℱ`. -/
theorem eq_optimalQ_of_fixedPoint [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) (hq : ∀ z : X × U, bellmanOp f ℓ γ q z = q z) :
    q = optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd := by
  have hCW := contractingWith_bellmanOpBounded f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd
  have hfp : Function.IsFixedPt (bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd) q := by
    ext z
    exact hq z
  exact (hCW.eq_or_edist_eq_top_of_fixedPoints hfp
    (ContractingWith.efixedPoint_isFixedPt hCW (x := (0 : (X × U) →ᵇ ℝ))
      (edist_ne_top 0 _))).resolve_right (edist_ne_top q _)

/-- **Bellman sub-solution bound** (Section II, line 163): any bounded function `q` satisfying the
Bellman inequality `q ≤ ℱ q` is bounded above by the optimal $Q$-function `qOpt`. -/
theorem le_optimalQ_of_le_bellmanOp [Nonempty U] (f : X → U → X)
    (ℓ : X → U → ℝ) (γ : ℝ) {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) (hq : ∀ z : X × U, q z ≤ bellmanOp f ℓ γ q z) :
    ∀ z : X × U, q z ≤ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z := by
  have hiter_mono : ∀ k : ℕ, ∀ z : X × U,
      q z ≤ ((bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd)^[k] q) z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', bellmanOpBounded_apply]
      refine (hq z).trans ?_
      have hbdd : ∀ w : X × U, BddBelow (Set.range fun u : U ↦ q (f w.1 w.2, u)) :=
        fun w ↦ ⟨-‖q‖, by
          rintro _ ⟨u, rfl⟩
          exact (abs_le.mp (by simpa [Real.norm_eq_abs] using norm_coe_le_norm q _)).1⟩
      exact bellmanOp_mono f ℓ hγ₀ hbdd ih z
  intro z
  have hCW := contractingWith_bellmanOpBounded f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd
  have hfp_eq : ContractingWith.efixedPoint (bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd)
      hCW q (edist_ne_top q _) = optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd :=
    ContractingWith.efixedPoint_eq_of_edist_lt_top hCW (edist_ne_top q _) (edist_ne_top 0 _)
      (edist_ne_top q 0)
  have htend := ContractingWith.tendsto_iterate_efixedPoint hCW (x := q) (edist_ne_top q _)
  rw [hfp_eq] at htend
  have htend_z : Tendsto (fun k : ℕ ↦ ((bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd)^[k] q) z)
      atTop (𝓝 (optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ dist_coe_le_dist z)
      (tendsto_iff_dist_tendsto_zero.mp htend)
  exact ge_of_tendsto htend_z (Eventually.of_forall fun k ↦ hiter_mono k z)

/-- Every policy $Q$-function `q_π` satisfies `qOpt ≤ q_π` pointwise. -/
theorem optimalQ_le_policyQValue [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (π : X → U) (z : X × U) :
    optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z ≤ policyQValue f ℓ γ π z := by
  let qOpt := optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd
  have hqOpt_bdd : ∀ w : X × U, |qOpt w| ≤ ‖qOpt‖ := fun w ↦ by
    simpa [Real.norm_eq_abs] using norm_coe_le_norm qOpt w
  have hstep : ∀ (k : ℕ) (x : X),
      sInf (Set.range fun u : U ↦ qOpt (x, u)) ≤
        (∑ i ∈ Finset.range k,
          γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
        γ ^ k * sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f π x k, u)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      let xk := policyTrajectory f π x k
      have hbdd_xk : BddBelow (Set.range fun u : U ↦ qOpt (xk, u)) :=
        ⟨-‖qOpt‖, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hqOpt_bdd _)).1⟩
      have h1 : sInf (Set.range fun u : U ↦ qOpt (xk, u)) ≤ qOpt (xk, π xk) :=
        csInf_le hbdd_xk ⟨π xk, rfl⟩
      have h2 : qOpt (xk, π xk) =
          ℓ xk (π xk) + γ * sInf (Set.range fun u : U ↦ qOpt (f xk (π xk), u)) := by
        rw [← optimalQ_fixedPoint f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (xk, π xk), bellmanOp_def]
      calc sInf (Set.range fun u : U ↦ qOpt (x, u))
          ≤ (∑ i ∈ Finset.range k,
              γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
            γ ^ k * sInf (Set.range fun u : U ↦ qOpt (xk, u)) := ih x
        _ ≤ (∑ i ∈ Finset.range k,
              γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
            γ ^ k * (ℓ xk (π xk) + γ * sInf (Set.range fun u : U ↦ qOpt (f xk (π xk), u))) := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ k)) _
          linarith
        _ = (∑ i ∈ Finset.range (k + 1),
              γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
            γ ^ (k + 1) *
              sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f π x (k + 1), u)) := by
          rw [Finset.sum_range_succ, policyTrajectory_succ, pow_succ']
          ring
  have htend_sum : Tendsto
      (fun k : ℕ ↦ ∑ i ∈ Finset.range k,
        γ ^ i * ℓ (policyTrajectory f π (f z.1 z.2) i)
          (π (policyTrajectory f π (f z.1 z.2) i)))
      atTop (𝓝 (policyValue f ℓ γ π (f z.1 z.2))) :=
    (summable_policyTrajectory_cost f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π (f z.1 z.2)).hasSum.tendsto_sum_nat
  have htend_rem : Tendsto
      (fun k : ℕ ↦ γ ^ k * sInf (Set.range fun u : U ↦
        qOpt (policyTrajectory f π (f z.1 z.2) k, u)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖qOpt‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ k)
    rw [abs_le]
    constructor
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      exact (abs_le.mp (hqOpt_bdd _)).1
    · obtain ⟨u₀⟩ := ‹Nonempty U›
      have hbdd : BddBelow (Set.range fun u : U ↦
          qOpt (policyTrajectory f π (f z.1 z.2) k, u)) :=
        ⟨-‖qOpt‖, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hqOpt_bdd _)).1⟩
      exact (csInf_le hbdd ⟨u₀, rfl⟩).trans (abs_le.mp (hqOpt_bdd _)).2
  have hlim : sInf (Set.range fun u : U ↦ qOpt (f z.1 z.2, u)) ≤
      policyValue f ℓ γ π (f z.1 z.2) := by
    have htot := htend_sum.add htend_rem
    rw [add_zero] at htot
    exact ge_of_tendsto' htot fun k ↦ hstep k (f z.1 z.2)
  calc qOpt z = bellmanOp f ℓ γ qOpt z :=
        (optimalQ_fixedPoint f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z).symm
    _ = ℓ z.1 z.2 + γ * sInf (Set.range fun u : U ↦ qOpt (f z.1 z.2, u)) := rfl
    _ ≤ ℓ z.1 z.2 + γ * policyValue f ℓ γ π (f z.1 z.2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hlim hγ₀) _
    _ = policyQValue f ℓ γ π z := rfl

/-- **Greedy policy optimality** (Eq. (2)): if `πOpt : X → U` attains the
action minimum `qOpt(x, πOpt(x)) = inf_{u ∈ U} qOpt(x, u)` for every `x : X`, then
`q_{πOpt} = qOpt` and `v_{πOpt}(x) = inf_{u ∈ U} qOpt(x, u) = v⋆(x)`. -/
theorem greedyPolicy_isOptimal [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (πOpt : X → U)
    (hgreedy : ∀ x : X,
      optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, πOpt x) =
        sInf (Set.range fun u : U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, u))) :
    (∀ z : X × U, policyQValue f ℓ γ πOpt z = optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z) ∧
      (∀ x : X, policyValue f ℓ γ πOpt x =
        sInf (Set.range fun u : U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, u))) ∧
      (∀ x : X, policyValue f ℓ γ πOpt x = optimalValue f ℓ γ x) := by
  let qOpt := optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd
  have hqOpt_bdd : ∀ w : X × U, |qOpt w| ≤ ‖qOpt‖ := fun w ↦ by
    simpa [Real.norm_eq_abs] using norm_coe_le_norm qOpt w
  have hv_eq : ∀ x : X, policyValue f ℓ γ πOpt x = sInf (Set.range fun u : U ↦ qOpt (x, u)) := by
    intro x
    have hstep : ∀ (k : ℕ) (y : X),
        sInf (Set.range fun u : U ↦ qOpt (y, u)) =
          (∑ i ∈ Finset.range k,
            γ ^ i * ℓ (policyTrajectory f πOpt y i) (πOpt (policyTrajectory f πOpt y i))) +
          γ ^ k * sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f πOpt y k, u)) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        let yk := policyTrajectory f πOpt y k
        have h1 : sInf (Set.range fun u : U ↦ qOpt (yk, u)) =
            ℓ yk (πOpt yk) + γ * sInf (Set.range fun u : U ↦ qOpt (f yk (πOpt yk), u)) := by
          rw [← hgreedy yk, ← optimalQ_fixedPoint f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (yk, πOpt yk),
            bellmanOp_def]
        rw [ih y, h1, Finset.sum_range_succ, policyTrajectory_succ, pow_succ']
        ring
    have htend_sum : Tendsto
        (fun k : ℕ ↦ ∑ i ∈ Finset.range k,
          γ ^ i * ℓ (policyTrajectory f πOpt x i) (πOpt (policyTrajectory f πOpt x i)))
        atTop (𝓝 (policyValue f ℓ γ πOpt x)) :=
      (summable_policyTrajectory_cost f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd πOpt x).hasSum.tendsto_sum_nat
    have htend_rem : Tendsto
        (fun k : ℕ ↦ γ ^ k * sInf (Set.range fun u : U ↦
          qOpt (policyTrajectory f πOpt x k, u)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖qOpt‖)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ k)
      rw [abs_le]
      constructor
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩
        exact (abs_le.mp (hqOpt_bdd _)).1
      · obtain ⟨u₀⟩ := ‹Nonempty U›
        have hbdd : BddBelow (Set.range fun u : U ↦
            qOpt (policyTrajectory f πOpt x k, u)) :=
          ⟨-‖qOpt‖, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hqOpt_bdd _)).1⟩
        exact (csInf_le hbdd ⟨u₀, rfl⟩).trans (abs_le.mp (hqOpt_bdd _)).2
    have htot := htend_sum.add htend_rem
    rw [add_zero] at htot
    have hconst : Tendsto (fun _ : ℕ ↦ sInf (Set.range fun u : U ↦ qOpt (x, u))) atTop
        (𝓝 (sInf (Set.range fun u : U ↦ qOpt (x, u)))) := tendsto_const_nhds
    have hconst' := hconst.congr fun k ↦ hstep k x
    exact tendsto_nhds_unique htot hconst'
  have hq_eq : ∀ z : X × U, policyQValue f ℓ γ πOpt z = qOpt z := by
    intro z
    rw [policyQValue_def, hv_eq (f z.1 z.2), ← bellmanOp_def,
      optimalQ_fixedPoint f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z]
  refine ⟨hq_eq, hv_eq, fun x ↦ ?_⟩
  rw [optimalValue_def]
  have hS : ∀ π : X → U, PolicySummable f ℓ γ π x := fun π ↦
    summable_policyTrajectory_cost f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π x
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨policyValue f ℓ γ πOpt x, πOpt, hS πOpt, rfl⟩ ?_
    rintro _ ⟨π, -, rfl⟩
    rw [hv_eq x]
    have hbdd : BddBelow (Set.range fun u : U ↦ qOpt (x, u)) :=
      ⟨-‖qOpt‖, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hqOpt_bdd _)).1⟩
    calc sInf (Set.range fun u : U ↦ qOpt (x, u))
        ≤ qOpt (x, π x) := csInf_le hbdd ⟨π x, rfl⟩
      _ ≤ policyQValue f ℓ γ π (x, π x) :=
        optimalQ_le_policyQValue f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π (x, π x)
      _ = policyValue f ℓ γ π x :=
        (policyValue_eq_add_succ f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π x).symm
  · exact csInf_le ⟨0, by rintro _ ⟨π, -, rfl⟩; exact policyValue_nonneg f hγ₀ hℓ_nonneg π x⟩
      ⟨πOpt, hS πOpt, rfl⟩

/-- **Link between optimal value function and optimal $Q$-function** (Section II, line 154):
whenever a greedy optimal policy exists, `v⋆(x) = inf_{u ∈ U} qOpt(x, u)`. -/
theorem optimalValue_eq_sInf_optimalQ [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ)
    (γ : ℝ) {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (πOpt : X → U)
    (hgreedy : ∀ x : X,
      optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, πOpt x) =
        sInf (Set.range fun u : U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, u)))
    (x : X) :
    optimalValue f ℓ γ x =
      sInf (Set.range fun u : U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, u)) := by
  have ⟨_, hv1, hv2⟩ := greedyPolicy_isOptimal f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd πOpt hgreedy
  exact (hv2 x).symm.trans (hv1 x)

/-- **Almost-everywhere optimality of the exact LP solution** (Section II, line 172): if a
bounded sub-solution `q ≤ ℱ q` achieves an integral `∫ z, q(z) c(dz) ≥ ∫ z, qOpt(z) c(dz)` for a
measure `c` on `X × U`, then `q(z) = qOpt(z)` for `c`-almost all `z ∈ X × U`. -/
theorem ae_eq_optimalQ_of_le_bellmanOp_of_integral_ge [Nonempty U]
    [MeasurableSpace (X × U)] (c : MeasureTheory.Measure (X × U))
    (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) (hq : ∀ z : X × U, q z ≤ bellmanOp f ℓ γ q z)
    (hint_q : MeasureTheory.Integrable (fun z : X × U ↦ q z) c)
    (hint_opt : MeasureTheory.Integrable
      (fun z : X × U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z) c)
    (hint_ge : ∫ z : X × U, optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z ∂c ≤
      ∫ z : X × U, q z ∂c) :
    (fun z : X × U ↦ q z) =ᵐ[c]
      fun z : X × U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z := by
  have hle : ∀ z : X × U, q z ≤ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z :=
    le_optimalQ_of_le_bellmanOp f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd q hq
  have hint_le : ∫ z : X × U, q z ∂c ≤
      ∫ z : X × U, optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z ∂c :=
    MeasureTheory.integral_mono hint_q hint_opt hle
  exact (MeasureTheory.integral_eq_iff_of_ae_le hint_q hint_opt (Eventually.of_forall hle)).mp
    (le_antisymm hint_le hint_ge)

end BellmanContractionAndFixedPoint

end Papers.arxiv_2608_24709
