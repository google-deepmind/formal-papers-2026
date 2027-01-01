module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2606_23841.BezierDistribution

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Maximum Likelihood Estimation and Relative Smoothness over the Probability Simplex

Formalization of the negative log-likelihood (NLL) objective, simplex change of variables
$w_i = \Delta z_i$, closed-form gradient and Hessian, convexity on the positive orthant and
simplex, failure of global Euclidean $L$-smoothness, Definition 1 (relative smoothness), and
Proposition 2 ($m$-relative smoothness of the simplex NLL with respect to the Burg barrier) from
Section 4, Section 4.1, and Appendix B of Leiva, Medaglia, and Zuluaga (`arXiv:2606.23841v1`)
under standard Lean axioms.

## Main declarations

- `bezierNllObj`, `bezierNllObj_eq_sum_log_diff`: full parametric Bézier negative log-likelihood
  and log-difference decomposition.
- `probSimplex`, `posSimplex`, `posOrthant`, `controlDiffVec`, `cumSumEndpoint`,
  `cumSumEndpoint_controlDiffVec`, `controlDiffVec_cumSumEndpoint`,
  `controlDiffVec_mem_probSimplex_iff`, `mleCoeffVec`, `sum_mleCoeffVec`,
  `inner_mleCoeffVec_pos`, `bezierNllObj_eq_bezierSimplexNllObj_add_const`: simplex
  reparametrization $w_i = \Delta z_i$ and Bernstein coefficient vectors $\mathbf{a}_j$.
- `bezierSimplexNllObj`, `bezierSimplexNllGrad`, `hasGradientAt_bezierSimplexNllObj`,
  `gradient_bezierSimplexNllObj`, `bezierSimplexNllHessian`,
  `hasFDerivAt_bezierSimplexNllGrad`, `inner_bezierSimplexNllHessian_eq`,
  `convexOn_posOrthant_bezierSimplexNllObj`, `convexOn_posSimplex_bezierSimplexNllObj`,
  `not_lipschitz_bezierSimplexNllGrad`: simplex NLL calculus, convexity, and failure of global
  Euclidean gradient Lipschitz continuity.
- `IsRelativelySmoothOn`, `bregmanDivergence_le_of_isRelativelySmoothOn`, `burgBarrier`,
  `burgBarrierGrad`, `hasGradientAt_burgBarrier`, `gradient_burgBarrier`, `burgBarrierHessian`,
  `hasFDerivAt_burgBarrierGrad`, `inner_burgBarrierHessian_eq`,
  `strictConvexOn_posOrthant_burgBarrier`, `bregmanDivergence_burgBarrier_eq`,
  `inner_bezierSimplexNllHessian_le_mul_burgBarrierHessian`,
  `isRelativelySmoothOn_posOrthant_bezierSimplexNllObj`,
  `isRelativelySmoothOn_posSimplex_bezierSimplexNllObj`,
  `bregmanDivergence_bezierSimplexNllObj_le`: relative smoothness, Burg barrier properties, and
  Proposition 2.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`, Section 4,
Section 4.1, and Appendix B):
- Section 4 (`main.tex:396-407`, Eq. (13)): `bezierNllObj`, `bezierNllObj_eq_sum_log_diff`.
- Eq. (14) (`main.tex:415-417`): `probSimplex`, `posSimplex`, `posOrthant`, `controlDiffVec`,
  `cumSumEndpoint`, `mleCoeffVec`, `bezierNllObj_eq_bezierSimplexNllObj_add_const`,
  `bezierSimplexNllObj`, `bezierSimplexNllGrad`, `bezierSimplexNllHessian`,
  `not_lipschitz_bezierSimplexNllGrad`.
- Definition 1 (`main.tex:419-424`) and Proposition 2 (`main.tex:428-430`, Appendix B
  `main.tex:1020-1029`): `IsRelativelySmoothOn`,
  `bregmanDivergence_le_of_isRelativelySmoothOn`, `burgBarrier`,
  `inner_bezierSimplexNllHessian_le_mul_burgBarrierHessian`,
  `isRelativelySmoothOn_posOrthant_bezierSimplexNllObj`,
  `isRelativelySmoothOn_posSimplex_bezierSimplexNllObj`,
  `bregmanDivergence_bezierSimplexNllObj_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open Polynomial Set InnerProductSpace
open scoped InnerProductSpace Topology

/-! ### Full negative log-likelihood objective and simplex change of variables -/

section SimplexReduction

/-- Full negative log-likelihood objective
$\mathcal{L}(\mathbf{x}, \mathbf{z}) = -\sum_{j=1}^m \ln f_X(t_{(j)}; n, \mathbf{x}, \mathbf{z})$
for sample parameters $t : \mathrm{Fin}\, m \to \mathbb{R}$. -/
@[expose]
noncomputable def bezierNllObj (n : ℕ) {m : ℕ} (x z : Fin (n + 1) → ℝ)
    (t : Fin m → ℝ) : ℝ :=
  -∑ j : Fin m, Real.log (bezierParametricPdf n x z (t j))

/-- Definitional unfolding of `bezierNllObj`. -/
lemma bezierNllObj_def (n : ℕ) {m : ℕ} (x z : Fin (n + 1) → ℝ) (t : Fin m → ℝ) :
    bezierNllObj n x z t = -∑ j : Fin m, Real.log (bezierParametricPdf n x z (t j)) := rfl

/-- Log-difference decomposition of `bezierNllObj` when $n \ge 1$ and both forward-difference
Bernstein sums are strictly positive at every sample parameter $t_j$. -/
theorem bezierNllObj_eq_sum_log_diff {n m : ℕ} (hn : 1 ≤ n)
    {x z : Fin (n + 1) → ℝ} {t : Fin m → ℝ}
    (hz : ∀ j : Fin m,
      0 < ∑ i : Fin n, (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * controlDiff z i)
    (hx : ∀ j : Fin m,
      0 < ∑ i : Fin n, (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * controlDiff x i) :
    bezierNllObj n x z t =
      ∑ j : Fin m,
        (-Real.log (∑ i : Fin n,
            (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * controlDiff z i) +
          Real.log (∑ i : Fin n,
            (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * controlDiff x i)) := by
  rw [bezierNllObj_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bezierParametricPdf_eq_div_sum hn x z (t j),
    Real.log_div (hz j).ne' (hx j).ne']
  ring

/-- The standard probability simplex $\Delta^{n-1} \subset \mathbb{R}^n$. -/
@[expose]
def probSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- Definitional unfolding of `probSimplex`. -/
lemma probSimplex_def (n : ℕ) :
    probSimplex n = {w : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := rfl

@[simp, grind =]
theorem mem_probSimplex_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ probSimplex n ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := Iff.rfl

/-- The relative interior $\mathrm{int}(\Delta^{n-1})$ consisting of strictly positive
probability vectors in $\mathbb{R}^n$. -/
@[expose]
def posSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w : EuclideanSpace ℝ (Fin n) | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}

/-- Definitional unfolding of `posSimplex`. -/
lemma posSimplex_def (n : ℕ) :
    posSimplex n = {w : EuclideanSpace ℝ (Fin n) | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} := rfl

@[simp, grind =]
theorem mem_posSimplex_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ posSimplex n ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 := Iff.rfl

/-- The strictly positive orthant $\mathbb{R}_{++}^n \subset \mathbb{R}^n$. -/
@[expose]
def posOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < w i}

/-- Definitional unfolding of `posOrthant`. -/
lemma posOrthant_def (n : ℕ) :
    posOrthant n = {w : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < w i} := rfl

@[simp, grind =]
theorem mem_posOrthant_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ posOrthant n ↔ ∀ i, 0 < w i := Iff.rfl

theorem posSimplex_subset_probSimplex (n : ℕ) : posSimplex n ⊆ probSimplex n :=
  fun _ hw ↦ ⟨fun i ↦ (hw.1 i).le, hw.2⟩

theorem posSimplex_subset_posOrthant (n : ℕ) : posSimplex n ⊆ posOrthant n :=
  fun _ hw ↦ hw.1

theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have heq : posOrthant n = ⋂ i : Fin n, {w : EuclideanSpace ℝ (Fin n) | 0 < w i} := by
    ext w
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)

theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

theorem convex_probSimplex (n : ℕ) : Convex ℝ (probSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2]
  linarith

theorem convex_posSimplex (n : ℕ) : Convex ℝ (posSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_posOrthant n hx.1 hy.1 ha hb hab, ?_⟩
  exact (convex_probSimplex n ⟨fun i ↦ (hx.1 i).le, hx.2⟩
    ⟨fun i ↦ (hy.1 i).le, hy.2⟩ ha hb hab).2

/-- First-difference vector $\mathbf{w} = (\Delta z_0, \dots, \Delta z_{n-1}) \in \mathbb{R}^n$
associated with control coordinates $\mathbf{z} \in \mathbb{R}^{n+1}$. -/
@[expose]
noncomputable def controlDiffVec {n : ℕ} (z : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (controlDiff z)

/-- Definitional unfolding of `controlDiffVec`. -/
lemma controlDiffVec_def {n : ℕ} (z : Fin (n + 1) → ℝ) :
    controlDiffVec z = WithLp.toLp 2 (controlDiff z) := rfl

@[simp, grind =]
theorem controlDiffVec_apply {n : ℕ} (z : Fin (n + 1) → ℝ) (i : Fin n) :
    controlDiffVec z i = z i.succ - z i.castSucc := rfl

/-- Cumulative-sum inverse map sending $\mathbf{w} \in \mathbb{R}^n$ to
$\mathbf{z} \in \mathbb{R}^{n+1}$ with $z_0 = 0$ and $z_k = \sum_{i < k} w_i$. -/
@[expose]
noncomputable def cumSumEndpoint {n : ℕ} (w : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k : Fin (n + 1) ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (k : ℕ)), w i

/-- Definitional unfolding of `cumSumEndpoint`. -/
lemma cumSumEndpoint_def {n : ℕ} (w : Fin n → ℝ) :
    cumSumEndpoint w = WithLp.toLp 2 fun k : Fin (n + 1) ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (k : ℕ)), w i := rfl

@[simp, grind =]
theorem cumSumEndpoint_zero {n : ℕ} (w : Fin n → ℝ) : cumSumEndpoint w 0 = 0 := by
  simp [cumSumEndpoint_def]

@[simp, grind =]
theorem cumSumEndpoint_last {n : ℕ} (w : Fin n → ℝ) :
    cumSumEndpoint w (Fin.last n) = ∑ i : Fin n, w i := by
  simp only [cumSumEndpoint_def, WithLp.ofLp_toLp, Fin.val_last]
  congr 1
  ext i
  simp

theorem cumSumEndpoint_succ {n : ℕ} (w : Fin n → ℝ) (k : Fin n) :
    cumSumEndpoint w k.succ = w k + cumSumEndpoint w k.castSucc := by
  simp only [cumSumEndpoint_def, WithLp.ofLp_toLp, Fin.val_succ, Fin.val_castSucc]
  have hfilter : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (k : ℕ) + 1) =
      insert k (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (k : ℕ))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert (by simp)]

/-- Left inverse: taking first differences of `cumSumEndpoint w` recovers `w`. -/
@[simp, grind =]
theorem controlDiffVec_cumSumEndpoint {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    controlDiffVec (cumSumEndpoint w) = w := by
  ext k
  rw [controlDiffVec_apply, cumSumEndpoint_succ]
  ring

/-- Right inverse: cumulative sums of `controlDiffVec z` recover `z` whenever `z 0 = 0`. -/
theorem cumSumEndpoint_controlDiffVec {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz0 : z 0 = 0) : cumSumEndpoint (controlDiffVec z) = z := by
  ext k
  refine Fin.induction ?_ ?_ k
  · rw [cumSumEndpoint_zero, hz0]
  · intro i ih
    rw [cumSumEndpoint_succ, controlDiffVec_apply, ih]
    ring

/-- Bijective correspondence between monotone endpoint-pinned control points $\mathcal{C}_{n, z}$
and the probability simplex $\Delta^{n-1}$ under $w_i = \Delta z_i$. -/
theorem controlDiffVec_mem_probSimplex_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz0 : z 0 = 0) : z ∈ bezierMonotoneZ n ↔ controlDiffVec z ∈ probSimplex n := by
  rw [mem_bezierMonotoneZ_iff, mem_probSimplex_iff]
  have hsum : ∑ i : Fin n, controlDiffVec z i = z (Fin.last n) := by
    have hs := sum_controlDiff n z
    rw [hz0, sub_zero] at hs
    exact hs
  refine ⟨fun ⟨_, hlast, hmono⟩ ↦ ⟨fun i ↦ sub_nonneg.mpr (hmono i), hsum.trans hlast⟩, ?_⟩
  rintro ⟨hnonneg, h1⟩
  exact ⟨hz0, hsum.symm.trans h1, fun i ↦ sub_nonneg.mp (hnonneg i)⟩

/-- Coefficient vector $\mathbf{a}(s) \in \mathbb{R}^n$ with components
$a_i(s) = B_{n-1, i}(s)$ for $i \in \mathrm{Fin}\, n$. -/
@[expose]
noncomputable def mleCoeffVec (n : ℕ) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ (bernsteinPolynomial ℝ (n - 1) i).eval s)

/-- Definitional unfolding of `mleCoeffVec`. -/
lemma mleCoeffVec_def (n : ℕ) (s : ℝ) :
    mleCoeffVec n s = WithLp.toLp 2 (fun i : Fin n ↦ (bernsteinPolynomial ℝ (n - 1) i).eval s) :=
  rfl

@[simp, grind =]
theorem mleCoeffVec_apply (n : ℕ) (s : ℝ) (i : Fin n) :
    mleCoeffVec n s i = (bernsteinPolynomial ℝ (n - 1) i).eval s := rfl

/-- Nonnegativity of `mleCoeffVec n s` on $[0, 1]$. -/
theorem mleCoeffVec_nonneg {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin n) :
    0 ≤ mleCoeffVec n s i :=
  Polynomial.bernsteinPolynomial_eval_nonneg hs0 hs1

/-- Partition of unity $\sum_{i=0}^{n-1} (\mathbf{a}(s))_i = 1$ for $n \ge 1$. -/
theorem sum_mleCoeffVec {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ∑ i : Fin n, mleCoeffVec n s i = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [mleCoeffVec_apply, Nat.succ_sub_one, Fin.sum_univ_eq_sum_range,
    ← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

/-- Evaluation of `mleCoeffVec n 0` at $s = 0$ gives the first standard basis vector. -/
theorem mleCoeffVec_zero_apply (n : ℕ) (i : Fin n) :
    mleCoeffVec n 0 i = if (i : ℕ) = 0 then 1 else 0 := by
  simp [mleCoeffVec_apply, bernsteinPolynomial.eval_at_0]

/-- Coordinate sum expansion of `⟪mleCoeffVec n s, w⟫_ℝ`. -/
theorem inner_mleCoeffVec_eq_sum (n : ℕ) (s : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪mleCoeffVec n s, w⟫_ℝ =
      ∑ i : Fin n, (bernsteinPolynomial ℝ (n - 1) i).eval s * w i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mleCoeffVec_apply, mul_comm]

/-- Strict positivity of $\langle \mathbf{a}(s), \mathbf{w} \rangle$ for $n \ge 1$,
$s \in [0, 1]$, and $\mathbf{w} \in \mathbb{R}_{++}^n$. -/
theorem inner_mleCoeffVec_pos {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ posOrthant n) :
    0 < ⟪mleCoeffVec n s, w⟫_ℝ := by
  rw [inner_mleCoeffVec_eq_sum]
  obtain ⟨i₀, _, hi₀⟩ :
      ∃ i : Fin n, i ∈ Finset.univ ∧ 0 < (bernsteinPolynomial ℝ (n - 1) i).eval s := by
    by_contra! hall
    have hle : ∑ i : Fin n, mleCoeffVec n s i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hall i (Finset.mem_univ i)
    linarith [sum_mleCoeffVec hn s]
  have hterm : 0 < (bernsteinPolynomial ℝ (n - 1) i₀).eval s * w i₀ := mul_pos hi₀ (hw i₀)
  have hle : (bernsteinPolynomial ℝ (n - 1) i₀).eval s * w i₀ ≤
      ∑ i : Fin n, (bernsteinPolynomial ℝ (n - 1) i).eval s * w i :=
    Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (mleCoeffVec_nonneg hs.1 hs.2 i) (hw i).le)
      (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hterm hle

/-- Simplex-reduced negative log-likelihood objective
$l(\mathbf{w}) = -\sum_{j=1}^m \ln \langle \mathbf{a}_j, \mathbf{w} \rangle$.
Note: because Lean assigns `Real.log 0 = 0`, this real-valued function takes finite values on
zero-likelihood boundary points outside `bezierSimplexNllEffectiveDomain n t`; minimize it only
over `bezierSimplexNllEffectiveDomain n t`, or use `bezierSimplexNllObjEReal` on `probSimplex n`. -/
@[expose]
noncomputable def bezierSimplexNllObj (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ j : Fin m, Real.log ⟪mleCoeffVec n (t j), w⟫_ℝ

/-- Definitional unfolding of `bezierSimplexNllObj`. -/
lemma bezierSimplexNllObj_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    bezierSimplexNllObj n t w = -∑ j : Fin m, Real.log ⟪mleCoeffVec n (t j), w⟫_ℝ := rfl

/-- Effective domain of `bezierSimplexNllObj n t`, requiring every sample factor
$\langle \mathbf{a}_j, \mathbf{w} \rangle$ to be strictly positive. -/
@[expose]
def bezierSimplexNllEffectiveDomain (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∀ j : Fin m, 0 < ⟪mleCoeffVec n (t j), w⟫_ℝ}

/-- Membership characterization for `bezierSimplexNllEffectiveDomain`. -/
theorem mem_bezierSimplexNllEffectiveDomain_iff {n m : ℕ} {t : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ bezierSimplexNllEffectiveDomain n t ↔
      ∀ j : Fin m, 0 < ⟪mleCoeffVec n (t j), w⟫_ℝ := Iff.rfl

/-- For `n ≥ 1` and samples in `[0, 1]`, `posSimplex n` lies inside
`bezierSimplexNllEffectiveDomain n t`. -/
theorem posSimplex_subset_bezierSimplexNllEffectiveDomain {n m : ℕ} (hn : 1 ≤ n)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1) :
    posSimplex n ⊆ bezierSimplexNllEffectiveDomain n t :=
  fun _ hw j ↦ inner_mleCoeffVec_pos hn (ht j) (posSimplex_subset_posOrthant n hw)

/-- Extended-real simplex negative log-likelihood objective agreeing with `bezierSimplexNllObj`
on `bezierSimplexNllEffectiveDomain n t` and equal to `⊤` wherever any likelihood factor is
nonpositive. -/
@[expose]
noncomputable def bezierSimplexNllObjEReal (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EReal :=
  open Classical in
  if w ∈ bezierSimplexNllEffectiveDomain n t then (bezierSimplexNllObj n t w : EReal) else ⊤

/-- On the effective domain, `bezierSimplexNllObjEReal` agrees with
`(bezierSimplexNllObj : EReal)`. -/
theorem bezierSimplexNllObjEReal_eq_coe_of_mem {n m : ℕ} {t : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ bezierSimplexNllEffectiveDomain n t) :
    bezierSimplexNllObjEReal n t w = (bezierSimplexNllObj n t w : EReal) := by
  classical
  simp [bezierSimplexNllObjEReal, hw]

/-- Outside the effective domain, `bezierSimplexNllObjEReal` equals `⊤`. -/
theorem bezierSimplexNllObjEReal_eq_top_of_not_mem {n m : ℕ} {t : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∉ bezierSimplexNllEffectiveDomain n t) :
    bezierSimplexNllObjEReal n t w = ⊤ := by
  classical
  simp [bezierSimplexNllObjEReal, hw]

/-- Every in-domain fit strictly improves on every point outside the effective domain. -/
theorem bezierSimplexNllObjEReal_lt_of_mem_of_not_mem {n m : ℕ} {t : Fin m → ℝ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin n)}
    (hw₁ : w₁ ∈ bezierSimplexNllEffectiveDomain n t)
    (hw₂ : w₂ ∉ bezierSimplexNllEffectiveDomain n t) :
    bezierSimplexNllObjEReal n t w₁ < bezierSimplexNllObjEReal n t w₂ := by
  rw [bezierSimplexNllObjEReal_eq_coe_of_mem hw₁, bezierSimplexNllObjEReal_eq_top_of_not_mem hw₂]
  exact EReal.coe_lt_top _

/-- On `posSimplex n` (for `n ≥ 1` and samples in `[0, 1]`), `bezierSimplexNllObjEReal` agrees
with `(bezierSimplexNllObj : EReal)`. -/
theorem bezierSimplexNllObjEReal_eq_coe_of_mem_posSimplex {n m : ℕ} (hn : 1 ≤ n)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ posSimplex n) :
    bezierSimplexNllObjEReal n t w = (bezierSimplexNllObj n t w : EReal) :=
  bezierSimplexNllObjEReal_eq_coe_of_mem
    (posSimplex_subset_bezierSimplexNllEffectiveDomain hn ht hw)

/-- Reduction of the full NLL $\mathcal{L}(\mathbf{x}, \mathbf{z})$ to the simplex NLL
$l(\Delta \mathbf{z})$ plus a constant depending only on $(\mathbf{x}, \mathbf{t})$. -/
theorem bezierNllObj_eq_bezierSimplexNllObj_add_const {n m : ℕ} (hn : 1 ≤ n)
    {x z : EuclideanSpace ℝ (Fin (n + 1))} {t : Fin m → ℝ}
    (hz : ∀ j : Fin m, 0 < ⟪mleCoeffVec n (t j), controlDiffVec z⟫_ℝ)
    (hx : ∀ j : Fin m, 0 < ⟪mleCoeffVec n (t j), controlDiffVec x⟫_ℝ) :
    bezierNllObj n x z t =
      bezierSimplexNllObj n t (controlDiffVec z) +
        ∑ j : Fin m, Real.log ⟪mleCoeffVec n (t j), controlDiffVec x⟫_ℝ := by
  have hz' : ∀ j : Fin m,
      0 < ∑ i : Fin n, (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * controlDiff z i := by
    intro j
    have h := hz j
    rwa [inner_mleCoeffVec_eq_sum] at h
  have hx' : ∀ j : Fin m,
      0 < ∑ i : Fin n, (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * controlDiff x i := by
    intro j
    have h := hx j
    rwa [inner_mleCoeffVec_eq_sum] at h
  rw [bezierNllObj_eq_sum_log_diff hn hz' hx', Finset.sum_add_distrib, Finset.sum_neg_distrib,
    bezierSimplexNllObj_def]
  simp only [inner_mleCoeffVec_eq_sum, controlDiffVec_apply, controlDiff_apply]

end SimplexReduction

/-! ### Gradient, Hessian, convexity, and non-Lipschitzness of the simplex NLL -/

section SimplexNllCalculus

/-- Closed-form gradient
$\nabla l(\mathbf{w}) = -\sum_{j=1}^m \frac{\mathbf{a}_j}{\mathbf{a}_j^\top \mathbf{w}}$. -/
@[expose]
noncomputable def bezierSimplexNllGrad (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -∑ j : Fin m, (⟪mleCoeffVec n (t j), w⟫_ℝ)⁻¹ • mleCoeffVec n (t j)

/-- Definitional unfolding of `bezierSimplexNllGrad`. -/
lemma bezierSimplexNllGrad_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    bezierSimplexNllGrad n t w =
      -∑ j : Fin m, (⟪mleCoeffVec n (t j), w⟫_ℝ)⁻¹ • mleCoeffVec n (t j) := rfl

/-- Coordinate expansion of `bezierSimplexNllGrad`. -/
theorem bezierSimplexNllGrad_apply (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bezierSimplexNllGrad n t w i =
      -∑ j : Fin m, mleCoeffVec n (t j) i / ⟪mleCoeffVec n (t j), w⟫_ℝ := by
  simp only [bezierSimplexNllGrad_def, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply,
    div_eq_inv_mul]
  rfl

/-- Fréchet gradient of `bezierSimplexNllObj n t` at any point $\mathbf{w} \in \mathbb{R}_{++}^n$
when $n \ge 1$ and $t_j \in [0, 1]$. -/
theorem hasGradientAt_bezierSimplexNllObj {n m : ℕ} (hn : 1 ≤ n) {t : Fin m → ℝ}
    (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ posOrthant n) :
    HasGradientAt (bezierSimplexNllObj n t) (bezierSimplexNllGrad n t w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ j : Fin m,
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.log ⟪mleCoeffVec n (t j), u⟫_ℝ)
        (toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((⟪mleCoeffVec n (t j), w⟫_ℝ)⁻¹ • mleCoeffVec n (t j))) w := by
    intro j
    have hpos : 0 < ⟪mleCoeffVec n (t j), w⟫_ℝ := inner_mleCoeffVec_pos hn (ht j) hw
    have hlog := (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt w
      (innerSL ℝ (mleCoeffVec n (t j))).hasFDerivAt
    refine hlog.congr_fderiv ?_
    ext v
    simp [toDual_apply_apply]
  have hsum : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin m, Real.log ⟪mleCoeffVec n (t j), u⟫_ℝ)
      (∑ j : Fin m, toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((⟪mleCoeffVec n (t j), w⟫_ℝ)⁻¹ • mleCoeffVec n (t j))) w :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  refine hsum.neg.congr_fderiv ?_
  rw [bezierSimplexNllGrad_def, map_neg, map_sum]

/-- Gradient value `gradient (bezierSimplexNllObj n t) w = bezierSimplexNllGrad n t w` on
`posOrthant n`. -/
theorem gradient_bezierSimplexNllObj {n m : ℕ} (hn : 1 ≤ n) {t : Fin m → ℝ}
    (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ posOrthant n) :
    gradient (bezierSimplexNllObj n t) w = bezierSimplexNllGrad n t w :=
  (hasGradientAt_bezierSimplexNllObj hn ht hw).gradient

/-- Closed-form Hessian linear operator
$\nabla^2 l(\mathbf{w}) = \sum_{j=1}^m \frac{\mathbf{a}_j \mathbf{a}_j^\top}
{(\mathbf{a}_j^\top \mathbf{w})^2}$. -/
noncomputable def bezierSimplexNllHessian (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m,
    (((⟪mleCoeffVec n (t j), w⟫_ℝ) ^ 2)⁻¹ • innerSL ℝ (mleCoeffVec n (t j))).smulRight
      (mleCoeffVec n (t j))

/-- Evaluation of `bezierSimplexNllHessian n t w` on a tangent vector `v`. -/
theorem bezierSimplexNllHessian_apply (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w v : EuclideanSpace ℝ (Fin n)) :
    bezierSimplexNllHessian n t w v =
      ∑ j : Fin m,
        (⟪mleCoeffVec n (t j), v⟫_ℝ / ⟪mleCoeffVec n (t j), w⟫_ℝ ^ 2) •
          mleCoeffVec n (t j) := by
  simp only [bezierSimplexNllHessian, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- Quadratic form $\mathbf{v}^\top \nabla^2 l(\mathbf{w}) \mathbf{v} =
\sum_{j=1}^m \left(\frac{\mathbf{a}_j^\top \mathbf{v}}{\mathbf{a}_j^\top \mathbf{w}}\right)^2$.
-/
theorem inner_bezierSimplexNllHessian_eq (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, bezierSimplexNllHessian n t w v⟫_ℝ =
      ∑ j : Fin m, (⟪mleCoeffVec n (t j), v⟫_ℝ / ⟪mleCoeffVec n (t j), w⟫_ℝ) ^ 2 := by
  rw [bezierSimplexNllHessian_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, real_inner_comm]
  ring

/-- Fréchet derivative of `bezierSimplexNllGrad n t` is `bezierSimplexNllHessian n t w` on
`posOrthant n`. -/
theorem hasFDerivAt_bezierSimplexNllGrad {n m : ℕ} (hn : 1 ≤ n) {t : Fin m → ℝ}
    (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ posOrthant n) :
    HasFDerivAt (bezierSimplexNllGrad n t) (bezierSimplexNllHessian n t w) w := by
  have hterm : ∀ j : Fin m,
      HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin n) ↦
          (⟪mleCoeffVec n (t j), u⟫_ℝ)⁻¹ • mleCoeffVec n (t j))
        ((-((⟪mleCoeffVec n (t j), w⟫_ℝ) ^ 2)⁻¹ • innerSL ℝ (mleCoeffVec n (t j))).smulRight
          (mleCoeffVec n (t j))) w := by
    intro j
    have hpos : 0 < ⟪mleCoeffVec n (t j), w⟫_ℝ := inner_mleCoeffVec_pos hn (ht j) hw
    exact ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt w
      (innerSL ℝ (mleCoeffVec n (t j))).hasFDerivAt).smul_const (mleCoeffVec n (t j))
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  refine hsum.neg.congr_fderiv ?_
  rw [bezierSimplexNllHessian, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext v
  simp

/-- `fderiv ℝ (gradient (bezierSimplexNllObj n t)) w` agrees with `bezierSimplexNllHessian n t w`
on `posOrthant n`. -/
theorem fderiv_gradient_bezierSimplexNllObj {n m : ℕ} (hn : 1 ≤ n) {t : Fin m → ℝ}
    (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ posOrthant n) :
    fderiv ℝ (gradient (bezierSimplexNllObj n t)) w = bezierSimplexNllHessian n t w := by
  have hev : gradient (bezierSimplexNllObj n t) =ᶠ[𝓝 w] bezierSimplexNllGrad n t := by
    filter_upwards [(isOpen_posOrthant n).mem_nhds hw] with u hu
    exact gradient_bezierSimplexNllObj hn ht hu
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_bezierSimplexNllGrad hn ht hw).fderiv

/-- Convexity of `bezierSimplexNllObj n t` on `posOrthant n`. -/
theorem convexOn_posOrthant_bezierSimplexNllObj {n m : ℕ} (hn : 1 ≤ n) {t : Fin m → ℝ}
    (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ (posOrthant n) (bezierSimplexNllObj n t) := by
  refine (convexOn_iff_fderiv_mono_of_hasFDerivWithinAt (convex_posOrthant n)
    (fun w hw ↦ (hasGradientAt_bezierSimplexNllObj hn ht hw).hasFDerivAt.hasFDerivWithinAt)).mpr
      fun x hx y hy ↦ ?_
  simp only [sub_apply, toDual_apply_apply, ← inner_sub_left,
    bezierSimplexNllGrad_def, neg_sub_neg, ← Finset.sum_sub_distrib, sum_inner]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hpx : 0 < ⟪mleCoeffVec n (t j), x⟫_ℝ := inner_mleCoeffVec_pos hn (ht j) hx
  have hpy : 0 < ⟪mleCoeffVec n (t j), y⟫_ℝ := inner_mleCoeffVec_pos hn (ht j) hy
  have hid :
      ⟪(⟪mleCoeffVec n (t j), y⟫_ℝ)⁻¹ • mleCoeffVec n (t j) -
        (⟪mleCoeffVec n (t j), x⟫_ℝ)⁻¹ • mleCoeffVec n (t j), x - y⟫_ℝ =
        (⟪mleCoeffVec n (t j), x⟫_ℝ - ⟪mleCoeffVec n (t j), y⟫_ℝ) ^ 2 /
          (⟪mleCoeffVec n (t j), x⟫_ℝ * ⟪mleCoeffVec n (t j), y⟫_ℝ) := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, inner_sub_right]
    field_simp [hpx.ne', hpy.ne']
  rw [hid]
  positivity

/-- Convexity of `bezierSimplexNllObj n t` on `posSimplex n`. -/
theorem convexOn_posSimplex_bezierSimplexNllObj {n m : ℕ} (hn : 1 ≤ n) {t : Fin m → ℝ}
    (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ (posSimplex n) (bezierSimplexNllObj n t) :=
  (convexOn_posOrthant_bezierSimplexNllObj hn ht).subset
    (posSimplex_subset_posOrthant n) (convex_posSimplex n)

private noncomputable def boundaryPerturbVec (n : ℕ) (ε : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if (i : ℕ) = 0 then ε else (1 - ε) / ((n : ℝ) - 1)

private lemma boundaryPerturbVec_mem_posSimplex {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : boundaryPerturbVec n ε ∈ posSimplex n := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [boundaryPerturbVec, WithLp.ofLp_toLp]
    split_ifs
    · exact hε0
    · exact div_pos (sub_pos.mpr hε1) hn1
  · simp only [boundaryPerturbVec, WithLp.ofLp_toLp]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    have hrest :
        ∑ i ∈ Finset.univ.erase (0 : Fin n),
          (if (i : ℕ) = 0 then ε else (1 - ε) / ((n : ℝ) - 1)) =
          ((n - 1 : ℕ) : ℝ) * ((1 - ε) / ((n : ℝ) - 1)) := by
      have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin n),
          (if (i : ℕ) = 0 then ε else (1 - ε) / ((n : ℝ) - 1)) =
            (1 - ε) / ((n : ℝ) - 1) := by
        intro i hi
        have hne : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
        simp [hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hcard : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hrest, hcard, mul_div_cancel₀ _ hn1.ne']
    simp only [Fin.val_zero, ↓reduceIte]
    ring

private lemma inner_mleCoeffVec_zero_boundaryPerturbVec {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) :
    ⟪mleCoeffVec n 0, boundaryPerturbVec n δ⟫_ℝ = δ := by
  have : NeZero n := ⟨by omega⟩
  rw [inner_mleCoeffVec_eq_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  have hrest0 :
      ∑ i ∈ Finset.univ.erase (0 : Fin n),
        (bernsteinPolynomial ℝ (n - 1) i).eval 0 * boundaryPerturbVec n δ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
    simp [← mleCoeffVec_apply, mleCoeffVec_zero_apply, hne]
  rw [hrest0, add_zero,
    show (bernsteinPolynomial ℝ (n - 1) (0 : Fin n)).eval 0 = mleCoeffVec n 0 0 from rfl,
    mleCoeffVec_zero_apply]
  simp [boundaryPerturbVec]

/-- Failure of global Euclidean $L$-smoothness: for $n \ge 2$, $m \ge 1$, and $t_0 = 0$, the
gradient $\nabla l$ is not globally Lipschitz on `posSimplex n`. -/
theorem not_lipschitz_bezierSimplexNllGrad {n m : ℕ} (hn : 2 ≤ n) [NeZero m]
    {t : Fin m → ℝ} (ht0 : t 0 = 0) (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1) (L : ℝ) :
    ∃ w₁ ∈ posSimplex n, ∃ w₂ ∈ posSimplex n,
      L * ‖w₁ - w₂‖ < ‖bezierSimplexNllGrad n t w₁ - bezierSimplexNllGrad n t w₂‖ := by
  have : NeZero n := ⟨by omega⟩
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set C : ℝ := 4 * max L 0 + 32 * (m : ℝ) * ((n : ℝ) - 1) ^ 2 + 16
  have hC_pos : 0 < C := by positivity
  set ε : ℝ := 1 / (C + 4)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_quarter : ε < 1 / 4 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set w₁ := boundaryPerturbVec n ε
  set w₂ := boundaryPerturbVec n (2 * ε)
  have hw₁_mem : w₁ ∈ posSimplex n := boundaryPerturbVec_mem_posSimplex hn hε_pos (by linarith)
  have hw₂_mem : w₂ ∈ posSimplex n :=
    boundaryPerturbVec_mem_posSimplex hn (by positivity) (by linarith)
  refine ⟨w₁, hw₁_mem, w₂, hw₂_mem, ?_⟩
  have hcard_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hnorm_diff : ‖w₁ - w₂‖ ≤ 2 * ε := by
    have hsq : ‖w₁ - w₂‖ ^ 2 ≤ (2 * ε) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
      have hterm0 : ‖(w₁ - w₂) 0‖ ^ 2 = ε ^ 2 := by
        simp only [w₁, w₂, boundaryPerturbVec, PiLp.sub_apply, Fin.val_zero,
          ↓reduceIte, Real.norm_eq_abs, sq_abs]
        ring
      have hrest :
          ∑ i ∈ Finset.univ.erase (0 : Fin n), ‖(w₁ - w₂) i‖ ^ 2 =
            ((n - 1 : ℕ) : ℝ) *
              (((1 - ε) / ((n : ℝ) - 1) - (1 - 2 * ε) / ((n : ℝ) - 1)) ^ 2) := by
        have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin n),
            ‖(w₁ - w₂) i‖ ^ 2 =
              ((1 - ε) / ((n : ℝ) - 1) - (1 - 2 * ε) / ((n : ℝ) - 1)) ^ 2 := by
          intro i hi
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          simp [w₁, w₂, boundaryPerturbVec, hi0, Real.norm_eq_abs, sq_abs]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hterm0, hrest, hcard_n]
      have hterm2 :
          ((n : ℝ) - 1) * (((1 - ε) / ((n : ℝ) - 1) - (1 - 2 * ε) / ((n : ℝ) - 1)) ^ 2) =
            ε ^ 2 / ((n : ℝ) - 1) := by
        field_simp [hn1.ne']
        ring
      have hdiv : ε ^ 2 / ((n : ℝ) - 1) ≤ ε ^ 2 :=
        div_le_self (sq_nonneg ε) (by linarith)
      rw [hterm2]
      nlinarith only [sq_nonneg ε, hdiv]
    nlinarith only [norm_nonneg (w₁ - w₂), hε_pos, hsq]
  have hL_bound : L * ‖w₁ - w₂‖ ≤ 2 * max L 0 * ε := by
    calc
      L * ‖w₁ - w₂‖ ≤ max L 0 * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)
      _ ≤ max L 0 * (2 * ε) :=
        mul_le_mul_of_nonneg_left hnorm_diff (le_max_right L 0)
      _ = 2 * max L 0 * ε := by ring
  have hinner_a0_w1 : ⟪mleCoeffVec n (t 0), w₁⟫_ℝ = ε := by
    rw [ht0]
    exact inner_mleCoeffVec_zero_boundaryPerturbVec hn ε
  have hinner_a0_w2 : ⟪mleCoeffVec n (t 0), w₂⟫_ℝ = 2 * ε := by
    rw [ht0]
    exact inner_mleCoeffVec_zero_boundaryPerturbVec hn (2 * ε)
  have ha00 : mleCoeffVec n (t 0) 0 = 1 := by
    rw [ht0, mleCoeffVec_zero_apply]
    simp
  have htail_bound : ∀ j : Fin m,
      -16 * ((n : ℝ) - 1) ^ 2 * ε ≤
        mleCoeffVec n (t j) 0 / ⟪mleCoeffVec n (t j), w₁⟫_ℝ -
          mleCoeffVec n (t j) 0 / ⟪mleCoeffVec n (t j), w₂⟫_ℝ := by
    intro j
    have hp1 : 0 < ⟪mleCoeffVec n (t j), w₁⟫_ℝ :=
      inner_mleCoeffVec_pos (by omega) (ht j) (posSimplex_subset_posOrthant n hw₁_mem)
    have hp2 : 0 < ⟪mleCoeffVec n (t j), w₂⟫_ℝ :=
      inner_mleCoeffVec_pos (by omega) (ht j) (posSimplex_subset_posOrthant n hw₂_mem)
    have ha0_nn : 0 ≤ mleCoeffVec n (t j) 0 := mleCoeffVec_nonneg (ht j).1 (ht j).2 0
    have ha0_le1 : mleCoeffVec n (t j) 0 ≤ 1 := by
      have hle := Finset.single_le_sum
        (fun i _ ↦ mleCoeffVec_nonneg (ht j).1 (ht j).2 i) (Finset.mem_univ (0 : Fin n))
      linarith [sum_mleCoeffVec (by omega : 1 ≤ n) (t j)]
    have hrest :
        ∑ i ∈ Finset.univ.erase (0 : Fin n),
          (bernsteinPolynomial ℝ (n - 1) i).eval (t j) = 1 - mleCoeffVec n (t j) 0 := by
      have hs := sum_mleCoeffVec (by omega : 1 ≤ n) (t j)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))] at hs
      simp only [mleCoeffVec_apply] at hs ⊢
      linarith
    have hdiff_inner :
        ⟪mleCoeffVec n (t j), w₂⟫_ℝ - ⟪mleCoeffVec n (t j), w₁⟫_ℝ =
          ε * (mleCoeffVec n (t j) 0 - (1 - mleCoeffVec n (t j) 0) / ((n : ℝ) - 1)) := by
      rw [inner_mleCoeffVec_eq_sum, inner_mleCoeffVec_eq_sum, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
      have hsub_term : ∀ i ∈ Finset.univ.erase (0 : Fin n),
          (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * w₂ i -
          (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * w₁ i =
          (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * (-ε / ((n : ℝ) - 1)) := by
        intro i hi
        have hne : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
        simp only [w₁, w₂, boundaryPerturbVec, WithLp.ofLp_toLp, hne, ↓reduceIte]
        field_simp [hn1.ne']
        ring
      rw [Finset.sum_congr rfl hsub_term, ← Finset.sum_mul, hrest]
      simp only [w₁, w₂, boundaryPerturbVec, WithLp.ofLp_toLp, Fin.val_zero, ↓reduceIte,
        mleCoeffVec_apply]
      field_simp [hn1.ne']
      ring
    by_cases hge : ⟪mleCoeffVec n (t j), w₁⟫_ℝ ≤ ⟪mleCoeffVec n (t j), w₂⟫_ℝ
    · have hfrac := div_le_div_of_nonneg_left ha0_nn hp1 hge
      have hnonpos : -16 * ((n : ℝ) - 1) ^ 2 * ε ≤ 0 := by
        have : 0 ≤ 16 * ((n : ℝ) - 1) ^ 2 * ε := by positivity
        linarith
      linarith
    · push Not at hge
      have hlt_half : mleCoeffVec n (t j) 0 < 1 / 2 := by
        have hneg_diff : ⟪mleCoeffVec n (t j), w₂⟫_ℝ - ⟪mleCoeffVec n (t j), w₁⟫_ℝ < 0 := by
          linarith
        rw [hdiff_inner] at hneg_diff
        have hfac : mleCoeffVec n (t j) 0 < (1 - mleCoeffVec n (t j) 0) / ((n : ℝ) - 1) := by
          nlinarith only [hε_pos, hneg_diff]
        have h1 := (lt_div_iff₀ hn1).mp hfac
        nlinarith only [hn_ge2, h1]
      have hlb : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
          1 / (4 * ((n : ℝ) - 1)) ≤ ⟪mleCoeffVec n (t j), boundaryPerturbVec n δ⟫_ℝ := by
        intro δ hδ0 hδ_half
        rw [inner_mleCoeffVec_eq_sum,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
        have h0_nn : 0 ≤ (bernsteinPolynomial ℝ (n - 1) (0 : Fin n)).eval (t j) *
            boundaryPerturbVec n δ 0 := by
          simp only [boundaryPerturbVec, WithLp.ofLp_toLp, Fin.val_zero, ↓reduceIte]
          exact mul_nonneg ha0_nn hδ0.le
        have htail_ge : 1 / (4 * ((n : ℝ) - 1)) ≤
            ∑ i ∈ Finset.univ.erase (0 : Fin n),
              (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * boundaryPerturbVec n δ i := by
          have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin n),
              (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * boundaryPerturbVec n δ i =
              (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * ((1 - δ) / ((n : ℝ) - 1)) := by
            intro i hi
            have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
            simp [boundaryPerturbVec, hi0]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hrest, ← mul_div_assoc,
            div_le_div_iff₀ (by positivity) hn1]
          have hprod : 1 / 4 < (1 - mleCoeffVec n (t j) 0) * (1 - δ) := by
            nlinarith only [hlt_half, hδ_half]
          nlinarith only [hn1, hprod]
        linarith
      have hp1_lb : 1 / (4 * ((n : ℝ) - 1)) ≤ ⟪mleCoeffVec n (t j), w₁⟫_ℝ :=
        hlb ε hε_pos (by linarith)
      have hp2_lb : 1 / (4 * ((n : ℝ) - 1)) ≤ ⟪mleCoeffVec n (t j), w₂⟫_ℝ :=
        hlb (2 * ε) (by positivity) (by linarith)
      have hprod_lb : 1 / (16 * ((n : ℝ) - 1) ^ 2) ≤
          ⟪mleCoeffVec n (t j), w₁⟫_ℝ * ⟪mleCoeffVec n (t j), w₂⟫_ℝ := by
        calc
          1 / (16 * ((n : ℝ) - 1) ^ 2) =
              (1 / (4 * ((n : ℝ) - 1))) * (1 / (4 * ((n : ℝ) - 1))) := by
            field_simp [hn1.ne']
            ring
          _ ≤ ⟪mleCoeffVec n (t j), w₁⟫_ℝ * ⟪mleCoeffVec n (t j), w₂⟫_ℝ :=
              mul_le_mul hp1_lb hp2_lb (by positivity) hp1.le
      have hnum_ge : -ε ≤
          mleCoeffVec n (t j) 0 *
            (⟪mleCoeffVec n (t j), w₂⟫_ℝ - ⟪mleCoeffVec n (t j), w₁⟫_ℝ) := by
        have hd_ge : -ε ≤ ⟪mleCoeffVec n (t j), w₂⟫_ℝ - ⟪mleCoeffVec n (t j), w₁⟫_ℝ := by
          rw [hdiff_inner]
          have hle1 : (1 - mleCoeffVec n (t j) 0) / ((n : ℝ) - 1) ≤ 1 := by
            rw [div_le_one hn1]
            linarith
          nlinarith only [hε_pos, ha0_nn, hle1]
        nlinarith only [ha0_nn, ha0_le1, hε_pos, hd_ge]
      have hfrac_eq :
          mleCoeffVec n (t j) 0 / ⟪mleCoeffVec n (t j), w₁⟫_ℝ -
            mleCoeffVec n (t j) 0 / ⟪mleCoeffVec n (t j), w₂⟫_ℝ =
          (mleCoeffVec n (t j) 0 *
            (⟪mleCoeffVec n (t j), w₂⟫_ℝ - ⟪mleCoeffVec n (t j), w₁⟫_ℝ)) /
            (⟪mleCoeffVec n (t j), w₁⟫_ℝ * ⟪mleCoeffVec n (t j), w₂⟫_ℝ) := by
        field_simp [hp1.ne', hp2.ne']
      rw [hfrac_eq, le_div_iff₀ (mul_pos hp1 hp2)]
      have hneg : -16 * ((n : ℝ) - 1) ^ 2 * ε ≤ 0 := by
        have : 0 ≤ 16 * ((n : ℝ) - 1) ^ 2 * ε := by positivity
        linarith
      calc
        -16 * ((n : ℝ) - 1) ^ 2 * ε *
            (⟪mleCoeffVec n (t j), w₁⟫_ℝ * ⟪mleCoeffVec n (t j), w₂⟫_ℝ) ≤
          -16 * ((n : ℝ) - 1) ^ 2 * ε * (1 / (16 * ((n : ℝ) - 1) ^ 2)) :=
            mul_le_mul_of_nonpos_left hprod_lb hneg
        _ = -ε := by field_simp [hn1.ne']
        _ ≤ mleCoeffVec n (t j) 0 *
              (⟪mleCoeffVec n (t j), w₂⟫_ℝ - ⟪mleCoeffVec n (t j), w₁⟫_ℝ) := hnum_ge
  have hcoord0 : 1 / (2 * ε) - 16 * (m : ℝ) * ((n : ℝ) - 1) ^ 2 * ε ≤
      ‖bezierSimplexNllGrad n t w₁ - bezierSimplexNllGrad n t w₂‖ := by
    have hnorm0 : |bezierSimplexNllGrad n t w₂ 0 - bezierSimplexNllGrad n t w₁ 0| ≤
        ‖bezierSimplexNllGrad n t w₁ - bezierSimplexNllGrad n t w₂‖ := by
      rw [norm_sub_rev]
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (bezierSimplexNllGrad n t w₂ - bezierSimplexNllGrad n t w₁) 0
    have hdiff0 : bezierSimplexNllGrad n t w₂ 0 - bezierSimplexNllGrad n t w₁ 0 =
        ∑ j : Fin m, (mleCoeffVec n (t j) 0 / ⟪mleCoeffVec n (t j), w₁⟫_ℝ -
          mleCoeffVec n (t j) 0 / ⟪mleCoeffVec n (t j), w₂⟫_ℝ) := by
      rw [bezierSimplexNllGrad_apply, bezierSimplexNllGrad_apply, neg_sub_neg,
        ← Finset.sum_sub_distrib]
    have hsum_lb : 1 / (2 * ε) - 16 * (m : ℝ) * ((n : ℝ) - 1) ^ 2 * ε ≤
        ∑ j : Fin m, (mleCoeffVec n (t j) 0 / ⟪mleCoeffVec n (t j), w₁⟫_ℝ -
          mleCoeffVec n (t j) 0 / ⟪mleCoeffVec n (t j), w₂⟫_ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
      have h0_term : mleCoeffVec n (t 0) 0 / ⟪mleCoeffVec n (t 0), w₁⟫_ℝ -
          mleCoeffVec n (t 0) 0 / ⟪mleCoeffVec n (t 0), w₂⟫_ℝ = 1 / (2 * ε) := by
        rw [ha00, hinner_a0_w1, hinner_a0_w2]
        field_simp [hε_pos.ne']
        ring
      have herase_lb :
          ∑ j ∈ Finset.univ.erase (0 : Fin m), (-16 * ((n : ℝ) - 1) ^ 2 * ε) ≤
            ∑ j ∈ Finset.univ.erase (0 : Fin m),
              (mleCoeffVec n (t j) 0 / ⟪mleCoeffVec n (t j), w₁⟫_ℝ -
                mleCoeffVec n (t j) 0 / ⟪mleCoeffVec n (t j), w₂⟫_ℝ) :=
        Finset.sum_le_sum fun j _ ↦ htail_bound j
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin m)),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at herase_lb
      have hcard_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      have hnonpos : -16 * ((n : ℝ) - 1) ^ 2 * ε ≤ 0 := by
        have : 0 ≤ 16 * ((n : ℝ) - 1) ^ 2 * ε := by positivity
        linarith
      nlinarith only [h0_term, herase_lb, hcard_m, hnonpos]
    exact (hsum_lb.trans (hdiff0 ▸ le_abs_self _)).trans hnorm0
  have hstrict : 2 * max L 0 * ε < 1 / (2 * ε) - 16 * (m : ℝ) * ((n : ℝ) - 1) ^ 2 * ε := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    have hε_eq : ε * (C + 4) = 1 := div_mul_cancel₀ 1 (by positivity)
    have hε_le1 : ε ≤ 1 := by linarith
    have hnonneg_coef : 0 ≤ 4 * max L 0 + 32 * (m : ℝ) * ((n : ℝ) - 1) ^ 2 := by positivity
    have hsq_le : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_le1]
    have hquad : (2 * max L 0 * ε + 16 * (m : ℝ) * ((n : ℝ) - 1) ^ 2 * ε) * (2 * ε) ≤
        C * ε := by
      have h1 : (2 * max L 0 * ε + 16 * (m : ℝ) * ((n : ℝ) - 1) ^ 2 * ε) * (2 * ε) =
          (4 * max L 0 + 32 * (m : ℝ) * ((n : ℝ) - 1) ^ 2) * ε ^ 2 := by ring
      rw [h1]
      nlinarith only [hnonneg_coef, hsq_le, hε_pos]
    nlinarith only [hε_pos, hC_pos, hε_eq, hquad]
  linarith

end SimplexNllCalculus

/-! ### Relative smoothness (Definition 1) and Burg barrier (Proposition 2) -/

section RelativeSmoothness

/-- **Definition 1 (Relative smoothness)**: on a domain $U \subseteq \mathbb{R}^n$, a potential
$l : \mathbb{R}^n \to \mathbb{R}$ is $\beta$-smooth relative to $h : \mathbb{R}^n \to \mathbb{R}$
if $\beta > 0$, both $l$ and $h$ are twice continuously differentiable at every $\mathbf{w} \in U$,
and $\nabla^2 l(\mathbf{w}) \preceq \beta \nabla^2 h(\mathbf{w})$ as quadratic forms at every
$\mathbf{w} \in U$. -/
@[expose]
def IsRelativelySmoothOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (l h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < β ∧
    (∀ w ∈ U, ContDiffAt ℝ 2 l w ∧ ContDiffAt ℝ 2 h w) ∧
    (∀ w ∈ U, ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪v, fderiv ℝ (gradient l) w v⟫_ℝ ≤ β * ⟪v, fderiv ℝ (gradient h) w v⟫_ℝ)

/-- Definitional unfolding of `IsRelativelySmoothOn`. -/
lemma isRelativelySmoothOn_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (l h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRelativelySmoothOn U β l h ↔
      0 < β ∧
        (∀ w ∈ U, ContDiffAt ℝ 2 l w ∧ ContDiffAt ℝ 2 h w) ∧
        (∀ w ∈ U, ∀ v : EuclideanSpace ℝ (Fin n),
          ⟪v, fderiv ℝ (gradient l) w v⟫_ℝ ≤ β * ⟪v, fderiv ℝ (gradient h) w v⟫_ℝ) := Iff.rfl

private lemma differentiableAt_gradient_of_contDiffAt_two {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w) : DifferentiableAt ℝ (gradient f) w := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have heq : gradient f =
      fun u ↦ (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap (fderiv ℝ f u) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.differentiableAt.comp
    w hf1

/-- Bregman descent inequality on a convex set $U$: if $l$ is $\beta$-smooth relative to $h$ on
$U$, then $D_l(\mathbf{x}, \mathbf{y}) \le \beta D_h(\mathbf{x}, \mathbf{y})$ for all
$\mathbf{x}, \mathbf{y} \in U$. -/
theorem bregmanDivergence_le_of_isRelativelySmoothOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_conv : Convex ℝ U)
    {β : ℝ} {l h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsmooth : IsRelativelySmoothOn U β l h)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    bregmanDivergence l x y ≤ β * bregmanDivergence h x y := by
  have hl : ∀ w ∈ U, DifferentiableAt ℝ l w :=
    fun w hw ↦ (hsmooth.2.1 w hw).1.differentiableAt (by simp)
  have hh : ∀ w ∈ U, DifferentiableAt ℝ h w :=
    fun w hw ↦ (hsmooth.2.1 w hw).2.differentiableAt (by simp)
  have hl2 : ∀ w ∈ U, DifferentiableAt ℝ (gradient l) w :=
    fun w hw ↦ differentiableAt_gradient_of_contDiffAt_two (hsmooth.2.1 w hw).1
  have hh2 : ∀ w ∈ U, DifferentiableAt ℝ (gradient h) w :=
    fun w hw ↦ differentiableAt_gradient_of_contDiffAt_two (hsmooth.2.1 w hw).2
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ β * h w - l w
  let gφ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ β • gradient h w - gradient l w
  have hgφ : ∀ w ∈ U, HasFDerivAt φ (toDual ℝ (EuclideanSpace ℝ (Fin n)) (gφ w)) w := by
    intro w hw
    have hgrad_l : HasFDerivAt l (toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient l w)) w :=
      (hl w hw).hasGradientAt.hasFDerivAt
    have hgrad_h : HasFDerivAt h (toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient h w)) w :=
      (hh w hw).hasGradientAt.hasFDerivAt
    refine ((hgrad_h.const_smul β).sub hgrad_l).congr_fderiv ?_
    ext v
    simp [gφ]
  have hφ_conv : ConvexOn ℝ U φ := by
    refine (convexOn_iff_fderiv_mono_of_hasFDerivWithinAt hU_conv
      (fun w hw ↦ (hgφ w hw).hasFDerivWithinAt)).mpr fun u hu v hv ↦ ?_
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := AffineMap.lineMap v u
    have hmaps : MapsTo γ (Icc (0 : ℝ) 1) U := hU_conv.mapsTo_lineMap hv hu
    let ψ : ℝ → ℝ := fun t ↦ (innerSL ℝ (u - v)) (gφ (γ t))
    have hderiv_ψ : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ
          ⟪(β • fderiv ℝ (gradient h) (γ t) - fderiv ℝ (gradient l) (γ t)) (u - v), u - v⟫_ℝ t := by
      intro t ht
      have hw : γ t ∈ U := hmaps ht
      have hg_deriv : HasFDerivAt gφ
          (β • fderiv ℝ (gradient h) (γ t) - fderiv ℝ (gradient l) (γ t)) (γ t) :=
        ((hh2 (γ t) hw).hasFDerivAt.const_smul β).sub (hl2 (γ t) hw).hasFDerivAt
      have hγ_deriv : HasDerivAt γ (u - v) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • (u - v) + v) (u - v) t := by
          simpa using ((hasDerivAt_id t).smul_const (u - v)).add_const v
        refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
        simp only [γ, AffineMap.lineMap_apply_module]
        module
      have hcomp := (innerSL ℝ (u - v)).hasFDerivAt.comp_hasDerivAt t
        (hg_deriv.comp_hasDerivAt t hγ_deriv)
      refine hcomp.congr_deriv ?_
      simp only [innerSL_apply_apply]
      exact (real_inner_comm (u - v) _).symm
    have hmono_ψ : MonotoneOn ψ (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hderiv_ψ t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv_ψ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht_icc := interior_subset ht
      rw [(hderiv_ψ t ht_icc).deriv]
      simp only [sub_apply, smul_apply, inner_sub_left, inner_smul_left, conj_trivial]
      rw [real_inner_comm (u - v) ((fderiv ℝ (gradient h) (γ t)) (u - v)),
        real_inner_comm (u - v) ((fderiv ℝ (gradient l) (γ t)) (u - v))]
      linarith [hsmooth.2.2 (γ t) (hmaps ht_icc) (u - v)]
    have h01 : ψ 0 ≤ ψ 1 :=
      hmono_ψ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [ψ, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
      innerSL_apply_apply] at h01
    simp only [sub_apply, toDual_apply_apply, real_inner_comm (u - v)]
    linarith
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt hU_conv
    (fun w hw ↦ (hgφ w hw).hasFDerivWithinAt)).mp hφ_conv x hx y hy
  have hbreg_l := (hl y hy).hasGradientAt.hasFDerivAt.bregmanDivergence_eq x
  have hbreg_h := (hh y hy).hasGradientAt.hasFDerivAt.bregmanDivergence_eq x
  simp only [φ, gφ, toDual_apply_apply, inner_sub_left, inner_smul_left,
    conj_trivial] at htan hbreg_l hbreg_h
  rw [hbreg_l, hbreg_h]
  linarith

/-- Burg logarithmic barrier $h(\mathbf{w}) = -\sum_{i=0}^{n-1} \ln(w_i)$ on $\mathbb{R}^n$. -/
@[expose]
noncomputable def burgBarrier {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i : Fin n, Real.log (w i)

/-- Definitional unfolding of `burgBarrier`. -/
lemma burgBarrier_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    burgBarrier w = -∑ i : Fin n, Real.log (w i) := rfl

/-- Closed-form gradient $\nabla h(\mathbf{w}) = (-1/w_0, \dots, -1/w_{n-1})$ of `burgBarrier`. -/
@[expose]
noncomputable def burgBarrierGrad {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ -(w i)⁻¹)

/-- Definitional unfolding of `burgBarrierGrad`. -/
lemma burgBarrierGrad_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    burgBarrierGrad w = WithLp.toLp 2 (fun i : Fin n ↦ -(w i)⁻¹) := rfl

@[simp, grind =]
theorem burgBarrierGrad_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    burgBarrierGrad w i = -(w i)⁻¹ := rfl

/-- Fréchet gradient of `burgBarrier` at every $\mathbf{w} \in \mathbb{R}_{++}^n$. -/
theorem hasGradientAt_burgBarrier {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ posOrthant n) :
    HasGradientAt burgBarrier (burgBarrierGrad w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.log (u i))
        ((w i)⁻¹ • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i)) w := fun i ↦ by
    change HasFDerivAt (Real.log ∘ ⇑(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i))
      ((w i)⁻¹ • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i)) w
    exact (Real.hasDerivAt_log (hw i).ne').comp_hasFDerivAt w
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  refine hsum.neg.congr_fderiv ?_
  ext v
  simp [burgBarrierGrad_def, toDual_apply_apply, PiLp.inner_apply, mul_comm]

/-- Gradient value `gradient burgBarrier w = burgBarrierGrad w` on `posOrthant n`. -/
theorem gradient_burgBarrier {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ posOrthant n) :
    gradient burgBarrier w = burgBarrierGrad w :=
  (hasGradientAt_burgBarrier hw).gradient

/-- Diagonal Hessian linear operator $\nabla^2 h(\mathbf{w}) = \mathrm{diag}(1/w_0^2, \dots,
1/w_{n-1}^2)$ of `burgBarrier`. -/
noncomputable def burgBarrierHessian {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ ((w i ^ 2)⁻¹) • ContinuousLinearMap.proj i)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

/-- Coordinate evaluation of `burgBarrierHessian w v`. -/
theorem burgBarrierHessian_apply {n : ℕ} (w v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    burgBarrierHessian w v i = (w i ^ 2)⁻¹ * v i := by
  simp [burgBarrierHessian]

/-- Quadratic form $\mathbf{v}^\top \nabla^2 h(\mathbf{w}) \mathbf{v} =
\sum_{i=0}^{n-1} (v_i / w_i)^2$. -/
theorem inner_burgBarrierHessian_eq {n : ℕ} (w v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, burgBarrierHessian w v⟫_ℝ = ∑ i : Fin n, (v i / w i) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, burgBarrierHessian_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Fréchet derivative of `burgBarrierGrad` is `burgBarrierHessian w` on `posOrthant n`. -/
theorem hasFDerivAt_burgBarrierGrad {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ posOrthant n) :
    HasFDerivAt burgBarrierGrad (burgBarrierHessian w) w := by
  have hpi : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin n ↦ -(u i)⁻¹)
      (ContinuousLinearMap.pi fun i : Fin n ↦
        ((w i ^ 2)⁻¹ • ContinuousLinearMap.proj i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap) w := by
    rw [hasFDerivAt_pi]
    intro i
    have hcoord := ((hasDerivAt_inv (hw i).ne').comp_hasFDerivAt w
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt).neg
    refine hcoord.congr_fderiv ?_
    ext v
    simp
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp w hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  simp [burgBarrierHessian_apply]

/-- `fderiv ℝ (gradient burgBarrier) w = burgBarrierHessian w` on `posOrthant n`. -/
theorem fderiv_gradient_burgBarrier {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ posOrthant n) :
    fderiv ℝ (gradient burgBarrier) w = burgBarrierHessian w := by
  have hev : gradient burgBarrier =ᶠ[𝓝 w] burgBarrierGrad := by
    filter_upwards [(isOpen_posOrthant n).mem_nhds hw] with u hu
    exact gradient_burgBarrier hu
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_burgBarrierGrad hw).fderiv

/-- Strict convexity of `burgBarrier` on `posOrthant n`. -/
theorem strictConvexOn_posOrthant_burgBarrier (n : ℕ) :
    StrictConvexOn ℝ (posOrthant n) burgBarrier := by
  refine (strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt (convex_posOrthant n)
    (fun w hw ↦ (hasGradientAt_burgBarrier hw).hasFDerivAt.hasFDerivWithinAt)).mpr
      fun x hx y hy hxy ↦ ?_
  have hinner :
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) (burgBarrierGrad x) -
        toDual ℝ (EuclideanSpace ℝ (Fin n)) (burgBarrierGrad y)) (x - y) =
      ∑ i : Fin n, (x i - y i) ^ 2 / (x i * y i) := by
    simp only [sub_apply, toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, PiLp.sub_apply, burgBarrierGrad_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [(hx i).ne', (hy i).ne']
    ring
  rw [hinner]
  have hne_coord : ∃ i : Fin n, x i ≠ y i := by
    by_contra! hall
    exact hxy (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hne_coord
  have hpos : 0 < (x i₀ - y i₀) ^ 2 / (x i₀ * y i₀) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)) (mul_pos (hx i₀) (hy i₀))
  have hle : (x i₀ - y i₀) ^ 2 / (x i₀ * y i₀) ≤
      ∑ i : Fin n, (x i - y i) ^ 2 / (x i * y i) :=
    Finset.single_le_sum (f := fun i : Fin n ↦ (x i - y i) ^ 2 / (x i * y i))
      (fun i _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hx i) (hy i)).le)
      (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hpos hle

/-- Closed-form Burg divergence
$D_h(\mathbf{x}, \mathbf{y}) = \sum_{i=0}^{n-1} (x_i / y_i - \ln(x_i / y_i) - 1)$ on
`posOrthant n`. -/
theorem bregmanDivergence_burgBarrier_eq {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posOrthant n) (hy : y ∈ posOrthant n) :
    bregmanDivergence burgBarrier x y =
      ∑ i : Fin n, (x i / y i - Real.log (x i / y i) - 1) := by
  rw [(hasGradientAt_burgBarrier hy).hasFDerivAt.bregmanDivergence_eq]
  simp only [burgBarrier_def, toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, PiLp.sub_apply, burgBarrierGrad_apply]
  rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div (hx i).ne' (hy i).ne']
  field_simp [(hy i).ne']
  ring

private lemma sq_sum_weighted_le {n : ℕ} {p u : Fin n → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1) :
    (∑ i : Fin n, p i * u i) ^ 2 ≤ ∑ i : Fin n, p i * u i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n ↦ Real.sqrt (p i)) (fun i : Fin n ↦ Real.sqrt (p i) * u i)
  have hleft : ∑ i : Fin n, Real.sqrt (p i) * (Real.sqrt (p i) * u i) =
      ∑ i : Fin n, p i * u i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp_nn i)]
  have hright1 : ∑ i : Fin n, Real.sqrt (p i) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hp_nn _)]
    exact hp_sum
  have hright2 : ∑ i : Fin n, (Real.sqrt (p i) * u i) ^ 2 = ∑ i : Fin n, p i * u i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hp_nn i)]
  rw [hleft, hright1, hright2, one_mul] at hcs
  exact hcs

/-- **Proposition 2 (Quadratic-form bound)**: for $n \ge 1$, $t_j \in [0, 1]$, and
$\mathbf{w} \in \mathbb{R}_{++}^n$,
$\mathbf{v}^\top \nabla^2 l(\mathbf{w}) \mathbf{v} \le m \, \mathbf{v}^\top \nabla^2 h(\mathbf{w})
\mathbf{v}$ for every $\mathbf{v} \in \mathbb{R}^n$. -/
theorem inner_bezierSimplexNllHessian_le_mul_burgBarrierHessian {n m : ℕ} (hn : 1 ≤ n)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ posOrthant n) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, bezierSimplexNllHessian n t w v⟫_ℝ ≤ (m : ℝ) * ⟪v, burgBarrierHessian w v⟫_ℝ := by
  rw [inner_bezierSimplexNllHessian_eq, inner_burgBarrierHessian_eq]
  have hjensen : ∀ j : Fin m,
      (⟪mleCoeffVec n (t j), v⟫_ℝ / ⟪mleCoeffVec n (t j), w⟫_ℝ) ^ 2 ≤
        ∑ i : Fin n, (mleCoeffVec n (t j) i * w i / ⟪mleCoeffVec n (t j), w⟫_ℝ) *
          (v i / w i) ^ 2 := by
    intro j
    have hp_pos : 0 < ⟪mleCoeffVec n (t j), w⟫_ℝ := inner_mleCoeffVec_pos hn (ht j) hw
    let p : Fin n → ℝ := fun i ↦ mleCoeffVec n (t j) i * w i / ⟪mleCoeffVec n (t j), w⟫_ℝ
    let u : Fin n → ℝ := fun i ↦ v i / w i
    have hp_nn : ∀ i, 0 ≤ p i := fun i ↦
      div_nonneg (mul_nonneg (mleCoeffVec_nonneg (ht j).1 (ht j).2 i) (hw i).le) hp_pos.le
    have hp_sum : ∑ i : Fin n, p i = 1 := by
      simp only [p, mleCoeffVec_apply, ← Finset.sum_div, ← inner_mleCoeffVec_eq_sum]
      exact div_self hp_pos.ne'
    have hlin : ∑ i : Fin n, p i * u i =
        ⟪mleCoeffVec n (t j), v⟫_ℝ / ⟪mleCoeffVec n (t j), w⟫_ℝ := by
      have hterm : ∀ i : Fin n,
          p i * u i = (bernsteinPolynomial ℝ (n - 1) i).eval (t j) * v i /
            ⟪mleCoeffVec n (t j), w⟫_ℝ := by
        intro i
        simp only [p, u, mleCoeffVec_apply]
        field_simp [(hw i).ne']
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div, ← inner_mleCoeffVec_eq_sum]
    rw [← hlin]
    exact sq_sum_weighted_le hp_nn hp_sum
  calc
    ∑ j : Fin m, (⟪mleCoeffVec n (t j), v⟫_ℝ / ⟪mleCoeffVec n (t j), w⟫_ℝ) ^ 2
      ≤ ∑ j : Fin m, ∑ i : Fin n,
          (mleCoeffVec n (t j) i * w i / ⟪mleCoeffVec n (t j), w⟫_ℝ) * (v i / w i) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hjensen j
    _ = ∑ i : Fin n, (v i / w i) ^ 2 *
          ∑ j : Fin m, (mleCoeffVec n (t j) i * w i / ⟪mleCoeffVec n (t j), w⟫_ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i : Fin n, (v i / w i) ^ 2 * (m : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hterm_le1 : ∀ j : Fin m,
            mleCoeffVec n (t j) i * w i / ⟪mleCoeffVec n (t j), w⟫_ℝ ≤ 1 := by
          intro j
          have hp_pos : 0 < ⟪mleCoeffVec n (t j), w⟫_ℝ := inner_mleCoeffVec_pos hn (ht j) hw
          rw [div_le_one hp_pos, inner_mleCoeffVec_eq_sum]
          exact Finset.single_le_sum
            (fun k _ ↦ mul_nonneg (mleCoeffVec_nonneg (ht j).1 (ht j).2 k) (hw k).le)
            (Finset.mem_univ i)
        have hsum_le : ∑ j : Fin m, mleCoeffVec n (t j) i * w i / ⟪mleCoeffVec n (t j), w⟫_ℝ ≤
            ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm_le1 j
        simpa using hsum_le
    _ = (m : ℝ) * ∑ i : Fin n, (v i / w i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma contDiffAt_bezierSimplexNllObj {n m : ℕ} (hn : 1 ≤ n)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ posOrthant n) :
    ContDiffAt ℝ 2 (bezierSimplexNllObj n t) w := by
  have hterm : ∀ j ∈ Finset.univ,
      ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin n) ↦
        Real.log ⟪mleCoeffVec n (t j), u⟫_ℝ) w := fun j _ ↦ by
    have hlog : ContDiffAt ℝ 2 Real.log ⟪mleCoeffVec n (t j), w⟫_ℝ :=
      Real.contDiffAt_log.mpr (inner_mleCoeffVec_pos hn (ht j) hw).ne'
    have hlin : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin n) ↦
        ⟪mleCoeffVec n (t j), u⟫_ℝ) w :=
      (innerSL ℝ (mleCoeffVec n (t j))).contDiff.contDiffAt
    exact hlog.comp w hlin
  have hsum : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin m, Real.log ⟪mleCoeffVec n (t j), u⟫_ℝ) w :=
    ContDiffAt.sum hterm
  exact hsum.neg

private lemma contDiffAt_burgBarrier {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ posOrthant n) :
    ContDiffAt ℝ 2 burgBarrier w := by
  have hterm : ∀ i ∈ Finset.univ,
      ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.log (u i)) w := fun i _ ↦ by
    have hlog : ContDiffAt ℝ 2 Real.log (w i) := Real.contDiffAt_log.mpr (hw i).ne'
    have hlin : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) w :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt
    exact hlog.comp w hlin
  have hsum : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, Real.log (u i)) w :=
    ContDiffAt.sum hterm
  exact hsum.neg

/-- **Proposition 2 (on $\mathbb{R}_{++}^n$)**: for $n \ge 1$ and $m \ge 1$,
`bezierSimplexNllObj n t` is $m$-smooth relative to `burgBarrier` on `posOrthant n`. -/
theorem isRelativelySmoothOn_posOrthant_bezierSimplexNllObj {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1) :
    IsRelativelySmoothOn (posOrthant n) (m : ℝ) (bezierSimplexNllObj n t) burgBarrier := by
  refine ⟨by positivity, fun w hw ↦ ⟨contDiffAt_bezierSimplexNllObj hn ht hw,
    contDiffAt_burgBarrier hw⟩, fun w hw v ↦ ?_⟩
  rw [fderiv_gradient_bezierSimplexNllObj hn ht hw, fderiv_gradient_burgBarrier hw]
  exact inner_bezierSimplexNllHessian_le_mul_burgBarrierHessian hn ht hw v

/-- **Proposition 2 (on $\mathrm{int}(\Delta^{n-1})$)**: for $n \ge 1$ and $m \ge 1$,
`bezierSimplexNllObj n t` is $m$-smooth relative to `burgBarrier` on `posSimplex n`. -/
theorem isRelativelySmoothOn_posSimplex_bezierSimplexNllObj {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1) :
    IsRelativelySmoothOn (posSimplex n) (m : ℝ) (bezierSimplexNllObj n t) burgBarrier := by
  have h := isRelativelySmoothOn_posOrthant_bezierSimplexNllObj hn hm ht
  exact ⟨h.1, fun w hw ↦ h.2.1 w (posSimplex_subset_posOrthant n hw),
    fun w hw v ↦ h.2.2 w (posSimplex_subset_posOrthant n hw) v⟩

/-- Bregman descent inequality for `bezierSimplexNllObj n t` relative to `burgBarrier` on
$\mathrm{int}(\Delta^{n-1})$:
$D_l(\mathbf{x}, \mathbf{y}) \le m \, D_h(\mathbf{x}, \mathbf{y})$ for all
$\mathbf{x}, \mathbf{y} \in \mathrm{int}(\Delta^{n-1})$. -/
theorem bregmanDivergence_bezierSimplexNllObj_le {n m : ℕ} (hn : 1 ≤ n)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posSimplex n) (hy : y ∈ posSimplex n) :
    bregmanDivergence (bezierSimplexNllObj n t) x y ≤
      (m : ℝ) * bregmanDivergence burgBarrier x y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : bezierSimplexNllObj n t = 0 := by
      ext u
      simp [bezierSimplexNllObj_def]
    simp [hzero, bregmanDivergence_def]
  · exact bregmanDivergence_le_of_isRelativelySmoothOn (convex_posOrthant n)
      (isRelativelySmoothOn_posOrthant_bezierSimplexNllObj hn hm ht)
      (posSimplex_subset_posOrthant n hx) (posSimplex_subset_posOrthant n hy)

end RelativeSmoothness

end Papers.arxiv_2606_23841
