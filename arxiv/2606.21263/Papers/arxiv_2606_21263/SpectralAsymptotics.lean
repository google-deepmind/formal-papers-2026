module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry M. Polyakov, "Spectral asymptotics
   for two-term even-order differential operators with homogeneous delay", arXiv:2606.21263v1,
   https://arxiv.org/abs/2606.21263. Original paper copyright (c) 2026 Dmitry M. Polyakov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21263.Sectoriality
public import Papers.arxiv_2606_21263.SimilarOperators
public import Papers.arxiv_2606_21263.SimilarityTransform

/-!
# Similarity Theorem and Eigenvalue Asymptotics for `arxiv-2606.21263`

This module formalizes the second half of Section 5 (Lemma 9 and Theorem 10), Section 6
(the complete proof of Theorem 2), and the Section 2 main results, remarks, concrete example, and
Neumann $n = 0$ normalization analysis from Dmitry M. Polyakov, *"Spectral asymptotics for two-term
even-order differential operators with homogeneous delay"* (`arXiv:2606.21263v1`):

* **Lemma 9**: admissibility of the triplet $(B(L^2(0, 1)), J, \Gamma)$ for the
  unperturbed operator $\mathcal{A}$ (`isAdmissibleTriple_unperturbedOp`).
* **Theorem 10**: for $c_0 < 1/8$, the nonlinear fixed-point equation
  $\mathcal{X} = \mathcal{B}(\alpha)\Gamma\mathcal{X} - (\Gamma\mathcal{X})J\mathcal{X} +
  \mathcal{B}(\alpha)$ (Eq. `(5.6)`) has a unique solution $\mathcal{X}_*$ in the ball
  $\{\mathcal{X} : \|\mathcal{X} - \mathcal{B}(\alpha)\| \le 3\|\mathcal{B}(\alpha)\|\}$, satisfying
  $\|\mathcal{X}_*\| \le 4 c_0$ (Eq. `(5.7)`), and $I + \Gamma\mathcal{X}_*$ transforms
  $\mathcal{H}(\alpha)$ into the diagonalized operator $\mathcal{A} - J\mathcal{X}_*$.
* **Section 6 & Theorem 2**:
  - Exact spectral characterization $\sigma(\mathcal{H}(\alpha)) = \sigma_p(\mathcal{H}(\alpha)) =
    \{\lambda_n \mid n \in \mathbb{N}\}$ where
    $\lambda_n = \mu_n - \langle e_n, \mathcal{X}_* e_n \rangle_{\mathbb{C}}$, with strictly
    ascending moduli $n \mapsto |\lambda_n|$ and distinct eigenvalues.
  - The 4-term decomposition (Eq. `(6.1)`) into unperturbed eigenvalue, first-order diagonal
    term, second-order series term, and remainder.
  - Integral representations of the first-order terms (Eqs. `(6.6)`–`(6.7)`) and
    perturbation matrix entries $b_{pj}^D$ (Eq. `(2.5)`) and $b_{pj}^N$ (Eq. `(2.7)`).
  - Series expansion (Eq. `(6.8)`) and $O(n^{-2k+1})$ decay bound for the second-order term.
  - Remainder bounds (Eqs. `(6.2)`–`(6.5)`) of order
    $80 c_0^3 / \gamma_n^2 \le 80 c_0^3 / (\pi^{4k} n^{4k - 2})$ uniform in $\alpha \in (0, 1)$
    and $n$.
  - Complete proof of Theorem 2 (Eqs. `(2.4)` and `(2.6)`).
* **Section 2 Concrete Example & Neumann Ground-Mode Normalization**:
  - Verification of all hypotheses and conclusions of Theorem 1, Theorem 10, and Theorem 2 for the
    fourth-order Dirichlet example $k = 2$, $V(x) = e^{ix}\sqrt{\alpha}/20$, $c_0 = 1/20 < 1/8$.
  - Explicit constant-potential counterexample on `nonlocalDelayOp .neumann k` for the $n = 0$
    normalization factor in Equation `(5.2)` and Equation `(2.6)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Complex ContinuousLinearMap intervalIntegral
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap Topology lp

/-! ### Section 1: Lemma 9 and Theorem 10 -/

/-- Property 5 of Definition 7 (line 544) for $\mathcal{A}$: for every bounded
operator $X \in B(L^2(0, 1))$ and $\delta > 0$, there exists $z \in \rho(\mathcal{A})$ such that
$\|X (\mathcal{A} - z I)^{-1}\| < \delta$. -/
theorem unperturbedOp_resolvent_decay (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ (unperturbedOp bc k).resolventSet,
      ‖X.comp ((unperturbedOp bc k).resolvent z)‖ < δ := by
  let R : ℝ := (‖X‖ + 1) / δ
  have hR : 0 < R := div_pos (by positivity) hδ
  let z : ℂ := ((-R : ℝ) : ℂ)
  have hz : z.re < 0 := by simp [z, hR]
  refine ⟨z, mem_resolventSet_unperturbedOp_of_re_lt_zero bc k hz, ?_⟩
  have hres : ‖(unperturbedOp bc k).resolvent z‖ ≤ 1 / R := by
    simpa [z] using norm_resolvent_unperturbedOp_le bc k hz
  have hle : ‖X.comp ((unperturbedOp bc k).resolvent z)‖ ≤ ‖X‖ * (1 / R) :=
    (ContinuousLinearMap.opNorm_comp_le X _).trans
      (mul_le_mul_of_nonneg_left hres (norm_nonneg X))
  refine hle.trans_lt ?_
  rw [show ‖X‖ * (1 / R) = (‖X‖ / (‖X‖ + 1)) * δ by simp [R, div_eq_mul_inv]; ring]
  exact mul_lt_of_lt_one_left hδ ((div_lt_one (by positivity)).mpr (by linarith))

/-- Lemma 9 (lines 628–677): for every $k \ge 1$, the triplet
$(B(L^2(0, 1)), J, \Gamma)$ is admissible for the unperturbed operator $\mathcal{A}$ with constant
$\gamma = 2 / \mathrm{basisMinGap}(bc, k)$. -/
theorem isAdmissibleTriple_unperturbedOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k) :
    IsAdmissibleTriple (unperturbedOp bc k) (diagTransform bc) (friedrichsTransform bc k)
      (2 / basisMinGap bc k) := by
  have hgap : 0 < basisMinGap bc k := basisMinGap_pos bc hk
  have hγ : 0 < 2 / basisMinGap bc k := div_pos zero_lt_two hgap
  rw [isAdmissibleTriple_def]
  exact ⟨⟨isClosed_unperturbedOp bc k, dense_domain_unperturbedOp bc k⟩,
    ⟨hγ, norm_friedrichsTransform_le bc k⟩,
    ⟨diagTransform_comp_self bc, diagTransform_comp_friedrichsTransform bc k⟩,
    fun X u ↦ ⟨friedrichsTransform_mem_unperturbedOpDomain bc hk X u,
      unperturbedOp_friedrichsTransform_comm bc hk X u⟩,
    fun X Y hcomm hJY ↦ eq_friedrichsTransform_of_comm bc hk X Y
      (fun u ↦ (hcomm u).choose) (fun u ↦ (hcomm u).choose_spec) hJY,
    fun X _ hδ ↦ unperturbedOp_resolvent_decay bc k X hδ⟩

private lemma three_le_pi : (3 : ℝ) ≤ Real.pi := by
  have h1 : Real.sin (Real.pi / 6) ≤ Real.pi / 6 :=
    Real.sin_le (by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_six] at h1
  linarith

private lemma nine_le_basisMinGap (bc : BoundaryType) {k : ℕ} (hk : 0 < k) :
    9 ≤ basisMinGap bc k := by
  have hpi3 : (3 : ℝ) ≤ Real.pi := three_le_pi
  have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hpi2k : Real.pi ^ 2 ≤ Real.pi ^ (2 * k) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hneum : (9 : ℝ) ≤ neumannZeroGap k := by
    rw [neumannZeroGap_def]
    linarith
  cases bc with
  | dirichlet =>
    rw [basisMinGap_dirichlet]
    exact hneum.trans (neumannZeroGap_le_minSpectralGap hk)
  | neumann =>
    simpa [basisMinGap_neumann, ← neumannZeroGap_def] using hneum

/-- Under the hypotheses of Theorem 10 ($k \ge 1$ and $c_0 < 1/8$), the
Banach contraction constant on the ball $\mathcal{B}_3$ satisfies
$9 \cdot (2 / \mathrm{basisMinGap}(bc, k)) \cdot \max(1, \|J\|) \cdot \|\mathcal{B}(\alpha)\|
< 1/4 < 1$. -/
theorem contraction_cond_nonlocalDelayOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    9 * (2 / basisMinGap bc k) * max 1 ‖diagTransform bc‖ * ‖perturbationOp V α‖ < 1 := by
  have hgap9 : 9 ≤ basisMinGap bc k := nine_le_basisMinGap bc hk
  have hgap_pos : 0 < basisMinGap bc k := by linarith
  have hB : ‖perturbationOp V α‖ ≤ c₀ := norm_perturbationOp_le hα hV
  have hB_nonneg : 0 ≤ ‖perturbationOp V α‖ := norm_nonneg _
  rw [norm_diagTransform_eq_one, max_self, mul_one]
  have hdiv : 2 / basisMinGap bc k ≤ 2 / 9 := by
    rw [div_le_div_iff₀ hgap_pos (by norm_num)]
    linarith
  calc 9 * (2 / basisMinGap bc k) * ‖perturbationOp V α‖
      ≤ 9 * (2 / 9) * ‖perturbationOp V α‖ := by
        refine mul_le_mul_of_nonneg_right ?_ hB_nonneg
        linarith
    _ = 2 * ‖perturbationOp V α‖ := by ring
    _ ≤ 2 * c₀ := by linarith
    _ < 1 := by linarith

/-- The unique fixed point $\mathcal{X}_* \in B(L^2(0, 1))$ of the nonlinear equation `(5.6)`
in the ball
$\{\mathcal{X} : \|\mathcal{X} - \mathcal{B}(\alpha)\| \le 3\|\mathcal{B}(\alpha)\|\}$
from Theorem 10 (lines 697–711). -/
def similarityFixedPoint (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    L2UnitInterval →L[ℂ] L2UnitInterval :=
  have hadm := isAdmissibleTriple_unperturbedOp bc hk
  similarityFixedPointBall3 (Γ := friedrichsTransform bc k) hadm.gamma_pos hadm.norm_gamma_le
    (contraction_cond_nonlocalDelayOp bc hk hα hV hc₀)

theorem similarityFixedPoint_mem_closedBall (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    similarityFixedPoint bc hk hα hV hc₀ ∈
      Metric.closedBall (perturbationOp V α) (3 * ‖perturbationOp V α‖) := by
  have hadm := isAdmissibleTriple_unperturbedOp bc hk
  exact similarityFixedPointBall3_mem_closedBall (Γ := friedrichsTransform bc k)
    hadm.gamma_pos hadm.norm_gamma_le (contraction_cond_nonlocalDelayOp bc hk hα hV hc₀)

/-- Equation `(5.6)` (lines 701–704): $\mathcal{X}_*$ satisfies
$\mathcal{X}_* = \mathcal{B}(\alpha)\Gamma\mathcal{X}_* -
(\Gamma\mathcal{X}_*)J\mathcal{X}_* + \mathcal{B}(\alpha)$. -/
theorem similarityPhiMap_similarityFixedPoint (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    similarityPhiMap (perturbationOp V α) (diagTransform bc) (friedrichsTransform bc k)
      (similarityFixedPoint bc hk hα hV hc₀) =
      similarityFixedPoint bc hk hα hV hc₀ := by
  have hadm := isAdmissibleTriple_unperturbedOp bc hk
  exact similarityPhiMap_similarityFixedPointBall3 (Γ := friedrichsTransform bc k)
    hadm.gamma_pos hadm.norm_gamma_le (contraction_cond_nonlocalDelayOp bc hk hα hV hc₀)

theorem similarityFixedPoint_eq (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    similarityFixedPoint bc hk hα hV hc₀ =
      (perturbationOp V α).comp
        (friedrichsTransform bc k (similarityFixedPoint bc hk hα hV hc₀)) -
      (friedrichsTransform bc k (similarityFixedPoint bc hk hα hV hc₀)).comp
        (diagTransform bc (similarityFixedPoint bc hk hα hV hc₀)) +
      perturbationOp V α := by
  rw [← similarityPhiMap_def]
  exact (similarityPhiMap_similarityFixedPoint bc hk hα hV hc₀).symm

theorem similarityFixedPoint_unique (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8)
    {Y : L2UnitInterval →L[ℂ] L2UnitInterval}
    (hY : Y ∈ Metric.closedBall (perturbationOp V α) (3 * ‖perturbationOp V α‖))
    (hfp : similarityPhiMap (perturbationOp V α) (diagTransform bc) (friedrichsTransform bc k) Y =
      Y) :
    Y = similarityFixedPoint bc hk hα hV hc₀ := by
  have hadm := isAdmissibleTriple_unperturbedOp bc hk
  exact similarityFixedPointBall3_unique (Γ := friedrichsTransform bc k)
    hadm.gamma_pos hadm.norm_gamma_le (contraction_cond_nonlocalDelayOp bc hk hα hV hc₀) hY hfp

/-- Equation `(5.7)` (lines 707–709 & 735–741):
$\|\mathcal{X}_*\|_{B(L^2(0, 1))} \le 4\|\mathcal{B}(\alpha)\|_{B(L^2(0, 1))} \le 4 c_0$. -/
theorem norm_similarityFixedPoint_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    ‖similarityFixedPoint bc hk hα hV hc₀‖ ≤ 4 * ‖perturbationOp V α‖ ∧
      ‖similarityFixedPoint bc hk hα hV hc₀‖ ≤ 4 * c₀ := by
  have hadm := isAdmissibleTriple_unperturbedOp bc hk
  have h1 := norm_similarityFixedPointBall3_le (Γ := friedrichsTransform bc k)
    hadm.gamma_pos hadm.norm_gamma_le (contraction_cond_nonlocalDelayOp bc hk hα hV hc₀)
  change ‖similarityFixedPoint bc hk hα hV hc₀‖ ≤ 4 * ‖perturbationOp V α‖ at h1
  have hB := norm_perturbationOp_le hα hV
  exact ⟨h1, by linarith⟩

theorem norm_similarityFixedPoint_lt_inv_gamma (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    ‖similarityFixedPoint bc hk hα hV hc₀‖ < 1 / (2 / basisMinGap bc k) := by
  have hadm := isAdmissibleTriple_unperturbedOp bc hk
  exact norm_similarityFixedPointBall3_lt_inv_gamma (Γ := friedrichsTransform bc k)
    hadm.gamma_pos hadm.norm_gamma_le (contraction_cond_nonlocalDelayOp bc hk hα hV hc₀)

/-- The invertible similarity transformation $U = I + \Gamma\mathcal{X}_* : L^2(0, 1) \simeq_L
L^2(0, 1)$ from Theorem 10 (line 705). -/
def nonlocalSimilarityEquiv (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    L2UnitInterval ≃L[ℂ] L2UnitInterval :=
  (isAdmissibleTriple_unperturbedOp bc hk).similarityEquiv
    (norm_similarityFixedPoint_lt_inv_gamma bc hk hα hV hc₀)

@[simp] theorem nonlocalSimilarityEquiv_apply (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (u : L2UnitInterval) :
    nonlocalSimilarityEquiv bc hk hα hV hc₀ u =
      (1 + friedrichsTransform bc k (similarityFixedPoint bc hk hα hV hc₀)) u := by
  unfold nonlocalSimilarityEquiv
  exact IsAdmissibleTriple.similarityEquiv_apply _ _ u

/-- The diagonalized operator $\mathcal{A} - J\mathcal{X}_*$ to which $\mathcal{H}(\alpha)$ is
similar under $I + \Gamma\mathcal{X}_*$ (Theorem 10, line 699). -/
abbrev diagonalizedDelayOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    L2UnitInterval →ₗ.[ℂ] L2UnitInterval :=
  subBoundedLinearPMap (unperturbedOp bc k)
    (diagTransform bc (similarityFixedPoint bc hk hα hV hc₀))

theorem nonlocalDelayOp_eq_subBoundedLinearPMap (bc : BoundaryType) (k : ℕ)
    (V : ℝ → ℂ) (α : ℝ) :
    nonlocalDelayOp bc k V α =
      subBoundedLinearPMap (unperturbedOp bc k) (perturbationOp V α) := by
  rw [nonlocalDelayOp_eq_vadd, subBoundedLinearPMap_def, ContinuousLinearMap.toLinearMap_neg]

/-- Theorem 10 (lines 697–742): for $c_0 < 1/8$, the nonlocal delay operator
$\mathcal{H}(\alpha)$ is similar to $\mathcal{A} - J\mathcal{X}_*$ via the invertible operator
$I + \Gamma\mathcal{X}_*$, where $\mathcal{X}_*$ is the unique solution of Equation `(5.6)`
in $\mathcal{B}_3$, satisfying $\|\mathcal{X}_*\| \le 4 c_0$ (Eq. `(5.7)`). -/
theorem theorem6_similarity_nonlocalDelayOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    let Xstar := similarityFixedPoint bc hk hα hV hc₀
    Xstar ∈ Metric.closedBall (perturbationOp V α) (3 * ‖perturbationOp V α‖) ∧
      similarityPhiMap (perturbationOp V α) (diagTransform bc) (friedrichsTransform bc k) Xstar =
        Xstar ∧
      (∀ Y ∈ Metric.closedBall (perturbationOp V α) (3 * ‖perturbationOp V α‖),
        similarityPhiMap (perturbationOp V α) (diagTransform bc) (friedrichsTransform bc k) Y = Y →
          Y = Xstar) ∧
      ‖Xstar‖ ≤ 4 * c₀ ∧
      AreSimilarLinearPMaps (nonlocalDelayOp bc k V α) (diagonalizedDelayOp bc hk hα hV hc₀)
        (nonlocalSimilarityEquiv bc hk hα hV hc₀) ∧
      (nonlocalDelayOp bc k V α).spectrum = (diagonalizedDelayOp bc hk hα hV hc₀).spectrum ∧
      (nonlocalDelayOp bc k V α).pointSpectrum =
        (diagonalizedDelayOp bc hk hα hV hc₀).pointSpectrum := by
  dsimp only
  have hadm := isAdmissibleTriple_unperturbedOp bc hk
  have hfp := similarityPhiMap_similarityFixedPoint bc hk hα hV hc₀
  have hXstar := norm_similarityFixedPoint_lt_inv_gamma bc hk hα hV hc₀
  have hsim0 := nonlocal_similarity_of_fixedPoint hadm hfp hXstar
  have hsim : AreSimilarLinearPMaps (nonlocalDelayOp bc k V α)
      (diagonalizedDelayOp bc hk hα hV hc₀)
      (nonlocalSimilarityEquiv bc hk hα hV hc₀) := by
    rw [nonlocalDelayOp_eq_subBoundedLinearPMap]
    exact hsim0
  exact ⟨similarityFixedPoint_mem_closedBall bc hk hα hV hc₀,
    hfp,
    fun Y hY hYfp ↦ similarityFixedPoint_unique bc hk hα hV hc₀ hY hYfp,
    (norm_similarityFixedPoint_le bc hk hα hV hc₀).2,
    hsim,
    spectrum_eq_of_areSimilarLinearPMaps hsim,
    pointSpectrum_eq_of_areSimilarLinearPMaps hsim⟩

/-! ### Section 2: Diagonalized Operator Spectrum and Decomposition (6.1) -/

/-- The $n$-th eigenvalue $\lambda_n = \mu_n - \langle e_n, \mathcal{X}_* e_n \rangle_{\mathbb{C}}$
of the diagonalized operator $\mathcal{A} - J\mathcal{X}_*$ and of $\mathcal{H}(\alpha)$
(Section 6, lines 759–766, Eq. `(6.1)`). -/
def perturbedEigenvalue (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (n : ℕ) : ℂ :=
  (modeEigenvalue bc k n : ℂ) -
    ⟪modeEigenLp bc n, similarityFixedPoint bc hk hα hV hc₀ (modeEigenLp bc n)⟫_ℂ

theorem perturbedEigenvalue_def (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (n : ℕ) :
    perturbedEigenvalue bc hk hα hV hc₀ n =
      (modeEigenvalue bc k n : ℂ) -
        ⟪modeEigenLp bc n, similarityFixedPoint bc hk hα hV hc₀ (modeEigenLp bc n)⟫_ℂ := by rfl

/-- The diagonalized operator $\mathcal{A} - J\mathcal{X}_*$ acts on each basis mode $e_n$ by
$(\mathcal{A} - J\mathcal{X}_*) e_n = \lambda_n e_n$. -/
theorem diagonalizedDelayOp_modeEigenLp (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (n : ℕ) :
    diagonalizedDelayOp bc hk hα hV hc₀ ⟨modeEigenLp bc n,
      (mem_unperturbedOp_domain_iff bc k _).mpr (modeEigenLp_mem_unperturbedOpDomain bc k n)⟩ =
      perturbedEigenvalue bc hk hα hV hc₀ n • modeEigenLp bc n := by
  rw [subBoundedLinearPMap_apply, unperturbedOp_modeEigenLp, diagTransform_apply_modeEigenLp,
    ← sub_smul, perturbedEigenvalue_def]

/-- Fourier coefficients of $(\mathcal{A} - J\mathcal{X}_*) u$ for any
$u \in \mathfrak{D}(\mathcal{A})$:
$\langle e_n, (\mathcal{A} - J\mathcal{X}_*) u \rangle_{\mathbb{C}} =
\lambda_n \langle e_n, u \rangle_{\mathbb{C}}$. -/
theorem inner_modeEigenLp_diagonalizedDelayOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8)
    (u : (unperturbedOp bc k).domain) (n : ℕ) :
    ⟪modeEigenLp bc n, diagonalizedDelayOp bc hk hα hV hc₀ u⟫_ℂ =
      perturbedEigenvalue bc hk hα hV hc₀ n * ⟪modeEigenLp bc n, (u : L2UnitInterval)⟫_ℂ := by
  rw [subBoundedLinearPMap_apply, inner_sub_right, inner_modeEigenLp_unperturbedOp,
    inner_modeEigenLp_diagTransform_apply, perturbedEigenvalue_def]
  ring

/-- The point spectrum of $\mathcal{A} - J\mathcal{X}_*$ is precisely the set of eigenvalues
$\{\lambda_n \mid n \in \mathbb{N}\}$. -/
theorem pointSpectrum_diagonalizedDelayOp_eq_range (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    (diagonalizedDelayOp bc hk hα hV hc₀).pointSpectrum =
      Set.range (perturbedEigenvalue bc hk hα hV hc₀) := by
  ext z
  rw [LinearPMap.mem_pointSpectrum_iff, Set.mem_range]
  constructor
  · rintro ⟨u, hu_ne, hu_eq⟩
    by_contra hnot
    have hnot' : ∀ n : ℕ, perturbedEigenvalue bc hk hα hV hc₀ n ≠ z :=
      fun n h ↦ hnot ⟨n, h⟩
    have hzero : (u : L2UnitInterval) = 0 := by
      refine (eigenHilbertBasis bc).repr.injective ?_
      ext n
      rw [eigenHilbertBasis_repr_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      have hn := congrArg (fun v ↦ ⟪modeEigenLp bc n, v⟫_ℂ) hu_eq
      rw [inner_modeEigenLp_diagonalizedDelayOp, inner_smul_right] at hn
      have hsub : (perturbedEigenvalue bc hk hα hV hc₀ n - z) *
          ⟪modeEigenLp bc n, (u : L2UnitInterval)⟫_ℂ = 0 := by
        linear_combination hn
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hnot' n))
    exact hu_ne hzero
  · rintro ⟨n, rfl⟩
    refine ⟨⟨modeEigenLp bc n,
      (mem_unperturbedOp_domain_iff bc k _).mpr (modeEigenLp_mem_unperturbedOpDomain bc k n)⟩,
      ?_, diagonalizedDelayOp_modeEigenLp bc hk hα hV hc₀ n⟩
    intro h0
    change modeEigenLp bc n = 0 at h0
    have h1 : ‖modeEigenLp bc n‖ = 1 := norm_modeEigenLp bc n
    rw [h0, norm_zero] at h1
    norm_num at h1

/-- Complete characterization of the spectrum and point spectrum of $\mathcal{H}(\alpha)$ via the
eigenvalue sequence $\lambda_n$ (`perturbedEigenvalue`, Section 6, lines 747–751):
$\sigma(\mathcal{H}(\alpha)) = \sigma_p(\mathcal{H}(\alpha)) =
\{\lambda_n \mid n \in \mathbb{N}\}$. -/
theorem spectrum_nonlocalDelayOp_eq_range_perturbedEigenvalue (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    (nonlocalDelayOp bc k V α).spectrum =
      Set.range (perturbedEigenvalue bc hk hα hV hc₀) ∧
      (nonlocalDelayOp bc k V α).pointSpectrum =
        Set.range (perturbedEigenvalue bc hk hα hV hc₀) := by
  have hc0_nonneg : 0 ≤ c₀ :=
    (norm_nonneg (perturbationOp V α)).trans (norm_perturbationOp_le hα hV)
  have hth6 := theorem6_similarity_nonlocalDelayOp bc hk hα hV hc₀
  have hpt : (nonlocalDelayOp bc k V α).pointSpectrum =
      Set.range (perturbedEigenvalue bc hk hα hV hc₀) := by
    rw [hth6.2.2.2.2.2.2, pointSpectrum_diagonalizedDelayOp_eq_range]
  refine ⟨?_, hpt⟩
  ext w
  rw [← hpt, mem_spectrum_nonlocalDelayOp_iff_exists_eigenvector bc hk hα hV hc0_nonneg,
    LinearPMap.mem_pointSpectrum_iff]
  constructor
  · rintro ⟨u, hu_ne, hu_eq⟩
    refine ⟨u, ?_, hu_eq⟩
    intro h0
    exact hu_ne (Subtype.ext h0)
  · rintro ⟨u, hu_ne, hu_eq⟩
    refine ⟨u, ?_, hu_eq⟩
    intro h0
    exact hu_ne (congrArg Subtype.val h0)

/-- The eigenvalues $\lambda_n$ of $\mathcal{H}(\alpha)$ are arranged in strictly ascending order
of their moduli: $|\lambda_m| < |\lambda_n|$ whenever $m < n$ (Section 2, lines 195–196). -/
theorem strictMono_norm_perturbedEigenvalue (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    StrictMono (fun n : ℕ ↦ ‖perturbedEigenvalue bc hk hα hV hc₀ n‖) := by
  have hdiff : ∀ n : ℕ,
      ‖perturbedEigenvalue bc hk hα hV hc₀ n - (modeEigenvalue bc k n : ℂ)‖ < 1 / 2 := by
    intro n
    have hsub : perturbedEigenvalue bc hk hα hV hc₀ n - (modeEigenvalue bc k n : ℂ) =
        -⟪modeEigenLp bc n, similarityFixedPoint bc hk hα hV hc₀ (modeEigenLp bc n)⟫_ℂ := by
      rw [perturbedEigenvalue_def]; ring
    rw [hsub, norm_neg]
    calc ‖⟪modeEigenLp bc n, similarityFixedPoint bc hk hα hV hc₀ (modeEigenLp bc n)⟫_ℂ‖
        ≤ ‖modeEigenLp bc n‖ *
            ‖similarityFixedPoint bc hk hα hV hc₀ (modeEigenLp bc n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖modeEigenLp bc n‖ *
            (‖similarityFixedPoint bc hk hα hV hc₀‖ * ‖modeEigenLp bc n‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖similarityFixedPoint bc hk hα hV hc₀‖ := by rw [norm_modeEigenLp bc n]; ring
      _ ≤ 4 * c₀ := (norm_similarityFixedPoint_le bc hk hα hV hc₀).2
      _ < 1 / 2 := by linarith
  intro m n hmn
  have hnorm_mu : ∀ j : ℕ, ‖(modeEigenvalue bc k j : ℂ)‖ = modeEigenvalue bc k j := fun j ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (modeEigenvalue_nonneg bc k j)]
  have hm_hi : ‖perturbedEigenvalue bc hk hα hV hc₀ m‖ < modeEigenvalue bc k m + 1 / 2 := by
    have h1 := norm_sub_norm_le (perturbedEigenvalue bc hk hα hV hc₀ m) (modeEigenvalue bc k m : ℂ)
    rw [hnorm_mu m] at h1
    linarith [hdiff m]
  have hn_lo : modeEigenvalue bc k n - 1 / 2 < ‖perturbedEigenvalue bc hk hα hV hc₀ n‖ := by
    have h1 := norm_sub_norm_le (modeEigenvalue bc k n : ℂ) (perturbedEigenvalue bc hk hα hV hc₀ n)
    rw [hnorm_mu n, norm_sub_rev] at h1
    linarith [hdiff n]
  have hsep := abs_sub_mul_basisMinGap_le_abs_modeEigenvalue_sub bc hk n m
  have hnm_ge : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
    have h1 : (m + 1 : ℕ) ≤ n := hmn
    have h2 : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2; linarith
  have hmu_lt : modeEigenvalue bc k m < modeEigenvalue bc k n :=
    modeEigenvalue_strictMono bc (by omega) hmn
  rw [abs_of_nonneg (by linarith), abs_of_pos (sub_pos.mpr hmu_lt)] at hsep
  have hgap : (9 : ℝ) ≤ basisMinGap bc k := nine_le_basisMinGap bc hk
  have hmu_gap : (9 : ℝ) ≤ modeEigenvalue bc k n - modeEigenvalue bc k m := by
    calc (9 : ℝ) ≤ 1 * basisMinGap bc k := by linarith
      _ ≤ ((n : ℝ) - (m : ℝ)) * basisMinGap bc k :=
          mul_le_mul_of_nonneg_right hnm_ge (by linarith)
      _ ≤ modeEigenvalue bc k n - modeEigenvalue bc k m := hsep
  linarith

/-- All eigenvalues $\lambda_n$ of $\mathcal{H}(\alpha)$ are distinct (Section 2, lines 195–196). -/
theorem injective_perturbedEigenvalue (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    Function.Injective (perturbedEigenvalue bc hk hα hV hc₀) :=
  fun _ _ h ↦ (strictMono_norm_perturbedEigenvalue bc hk hα hV hc₀).injective (congrArg norm h)

/-- The first-order perturbation term $-(J\mathcal{B}(\alpha) e_n, e_n)_{L^2(0, 1)} =
-\langle e_n, \mathcal{B}(\alpha) e_n \rangle_{\mathbb{C}} = -b_{n, n}^{\mathrm{mode}}$
in Equation `(6.1)`. -/
def firstOrderTerm (bc : BoundaryType) (V : ℝ → ℂ) (α : ℝ) (n : ℕ) : ℂ :=
  -bCoeffMode bc V α n n

theorem firstOrderTerm_def (bc : BoundaryType) (V : ℝ → ℂ) (α : ℝ) (n : ℕ) :
    firstOrderTerm bc V α n = -bCoeffMode bc V α n n := by rfl

/-- The second-order operator inner-product term
$(J(\mathcal{B}(\alpha)\Gamma\mathcal{B}(\alpha)) e_n, e_n)_{L^2(0, 1)} =
\langle e_n, \mathcal{B}(\alpha)((\Gamma\mathcal{B}(\alpha)) e_n) \rangle_{\mathbb{C}}$
in Equation `(6.1)`. -/
def secondOrderOpTerm (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ) (n : ℕ) : ℂ :=
  ⟪modeEigenLp bc n,
    (perturbationOp V α).comp (friedrichsTransform bc k (perturbationOp V α))
      (modeEigenLp bc n)⟫_ℂ

theorem secondOrderOpTerm_def (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ) (n : ℕ) :
    secondOrderOpTerm bc k V α n =
      ⟪modeEigenLp bc n,
        (perturbationOp V α).comp (friedrichsTransform bc k (perturbationOp V α))
          (modeEigenLp bc n)⟫_ℂ := by rfl

/-- The second-order convergent infinite series
$\sum_{j \ne n} \frac{b_{n, j}^{\mathrm{mode}} b_{j, n}^{\mathrm{mode}}}{\mu_j - \mu_n}$
in Equation `(6.8)` (line 842). -/
def secondOrderSeriesTerm (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ) (n : ℕ) : ℂ :=
  ∑' j : ℕ,
    if j = n then 0
    else bCoeffMode bc V α n j * bCoeffMode bc V α j n /
      ((modeEigenvalue bc k j : ℂ) - (modeEigenvalue bc k n : ℂ))

theorem secondOrderSeriesTerm_def (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ) (n : ℕ) :
    secondOrderSeriesTerm bc k V α n =
      ∑' j : ℕ,
        if j = n then 0
        else bCoeffMode bc V α n j * bCoeffMode bc V α j n /
          ((modeEigenvalue bc k j : ℂ) - (modeEigenvalue bc k n : ℂ)) := by rfl

/-- The remainder term
$-\big(J(\mathcal{X}_* - \mathcal{B}(\alpha) -
\mathcal{B}(\alpha)\Gamma\mathcal{B}(\alpha)) e_n, e_n\big)_{L^2(0, 1)}$ in Equation `(6.1)`
(lines 764–765). -/
def asymptoticRemainder (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (n : ℕ) : ℂ :=
  -⟪modeEigenLp bc n,
    diagTransform bc
      (similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α -
        (perturbationOp V α).comp (friedrichsTransform bc k (perturbationOp V α)))
      (modeEigenLp bc n)⟫_ℂ

theorem asymptoticRemainder_def (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (n : ℕ) :
    asymptoticRemainder bc hk hα hV hc₀ n =
      -⟪modeEigenLp bc n,
        diagTransform bc
          (similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α -
            (perturbationOp V α).comp (friedrichsTransform bc k (perturbationOp V α)))
          (modeEigenLp bc n)⟫_ℂ := by rfl

/-- Equation `(6.1)` (lines 759–767): exact four-term decomposition
$\lambda_n = \mu_n - \langle e_n, J\mathcal{B}(\alpha) e_n \rangle -
\langle e_n, J(\mathcal{B}(\alpha)\Gamma\mathcal{B}(\alpha)) e_n \rangle -
\langle e_n, J(\mathcal{X}_* - \mathcal{B}(\alpha) -
\mathcal{B}(\alpha)\Gamma\mathcal{B}(\alpha)) e_n \rangle$. -/
theorem perturbedEigenvalue_eq_abstrasympt (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (n : ℕ) :
    perturbedEigenvalue bc hk hα hV hc₀ n =
      (modeEigenvalue bc k n : ℂ) + firstOrderTerm bc V α n -
        secondOrderOpTerm bc k V α n + asymptoticRemainder bc hk hα hV hc₀ n := by
  rw [perturbedEigenvalue_def, firstOrderTerm_def, bCoeffMode_def, secondOrderOpTerm_def,
    asymptoticRemainder_def, inner_modeEigenLp_diagTransform]
  simp only [↓reduceIte, sub_apply, inner_sub_right]
  ring

/-! ### Section 3: Error Estimates (6.2)–(6.5) -/

/-- Section 6 identity (lines 772–780):
$J(\mathcal{X}_* - \mathcal{B}(\alpha) - \mathcal{B}(\alpha)\Gamma\mathcal{B}(\alpha)) =
J(\mathcal{B}(\alpha)\Gamma(\mathcal{X}_* - \mathcal{B}(\alpha)))$. -/
theorem diagTransform_sub_second_iter_similarityFixedPoint (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    diagTransform bc
      (similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α -
        (perturbationOp V α).comp (friedrichsTransform bc k (perturbationOp V α))) =
      diagTransform bc
        ((perturbationOp V α).comp
          (friedrichsTransform bc k
            (similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α))) :=
  diag_sub_second_iter_similarityPhiMap
    (diagTransform_friedrichsTransform_mul_diagTransform bc k _ _)
    (similarityPhiMap_similarityFixedPoint bc hk hα hV hc₀)

theorem asymptoticRemainder_eq_inner_friedrichsTransform_sub (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (n : ℕ) :
    asymptoticRemainder bc hk hα hV hc₀ n =
      -⟪modeEigenLp bc n,
        perturbationOp V α
          (friedrichsTransform bc k
            (similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α)
            (modeEigenLp bc n))⟫_ℂ := by
  rw [asymptoticRemainder_def, diagTransform_sub_second_iter_similarityFixedPoint,
    inner_modeEigenLp_diagTransform]
  simp only [↓reduceIte, ContinuousLinearMap.comp_apply]

/-- Equation `(6.2)` (lines 785–795): mode-wise remainder estimate
$|\mathrm{asymptoticRemainder}_n| \le
\frac{c_0}{\gamma_n} \|(\mathcal{X}_* - \mathcal{B}(\alpha)) e_n\|
\le \frac{2 c_0}{\gamma_n} \|(\mathcal{X}_* - \mathcal{B}(\alpha)) e_n\|$. -/
theorem norm_asymptoticRemainder_le_prom1 (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (n : ℕ) :
    ‖asymptoticRemainder bc hk hα hV hc₀ n‖ ≤
      (c₀ / modeSpectralGap bc k n) *
        ‖(similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α) (modeEigenLp bc n)‖ ∧
    ‖asymptoticRemainder bc hk hα hV hc₀ n‖ ≤
      (2 * c₀ / modeSpectralGap bc k n) *
        ‖(similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α) (modeEigenLp bc n)‖ := by
  have hc0_nonneg : 0 ≤ c₀ :=
    (norm_nonneg (perturbationOp V α)).trans (norm_perturbationOp_le hα hV)
  have hgap : 0 < modeSpectralGap bc k n := modeSpectralGap_pos bc hk n
  let Y := similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α
  have h1 : ‖asymptoticRemainder bc hk hα hV hc₀ n‖ ≤
      (c₀ / modeSpectralGap bc k n) * ‖Y (modeEigenLp bc n)‖ := by
    rw [asymptoticRemainder_eq_inner_friedrichsTransform_sub, norm_neg]
    calc ‖⟪modeEigenLp bc n,
            perturbationOp V α (friedrichsTransform bc k Y (modeEigenLp bc n))⟫_ℂ‖
        ≤ ‖modeEigenLp bc n‖ *
            ‖perturbationOp V α (friedrichsTransform bc k Y (modeEigenLp bc n))‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (c₀ * ‖friedrichsTransform bc k Y (modeEigenLp bc n)‖) := by
          rw [norm_modeEigenLp]
          exact mul_le_mul_of_nonneg_left
            (norm_perturbationOp_apply_le hα hV _) zero_le_one
      _ ≤ 1 * (c₀ * (‖Y (modeEigenLp bc n)‖ / modeSpectralGap bc k n)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (norm_friedrichsTransform_modeEigenLp_le bc hk Y n) hc0_nonneg)
            zero_le_one
      _ = (c₀ / modeSpectralGap bc k n) * ‖Y (modeEigenLp bc n)‖ := by ring
  refine ⟨h1, h1.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact div_le_div_of_nonneg_right (by linarith) hgap.le

/-- Section 6 estimate (lines 800–806):
$\|(\mathcal{X}_* - \mathcal{B}(\alpha)) e_n\|_{L^2(0, 1)} \le \frac{20 c_0^2}{\gamma_n} \le
\frac{40 c_0^2}{\gamma_n}$. -/
theorem norm_similarityFixedPoint_sub_perturbationOp_modeEigenLp_le (bc : BoundaryType)
    {k : ℕ} (hk : 0 < k) {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (n : ℕ) :
    ‖(similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α) (modeEigenLp bc n)‖ ≤
      20 * c₀ ^ 2 / modeSpectralGap bc k n ∧
    ‖(similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α) (modeEigenLp bc n)‖ ≤
      40 * c₀ ^ 2 / modeSpectralGap bc k n := by
  let Xstar := similarityFixedPoint bc hk hα hV hc₀
  let B := perturbationOp V α
  have hc0_nonneg : 0 ≤ c₀ := (norm_nonneg B).trans (norm_perturbationOp_le hα hV)
  have hgap : 0 < modeSpectralGap bc k n := modeSpectralGap_pos bc hk n
  have hXstar_norm : ‖Xstar‖ ≤ 4 * c₀ := (norm_similarityFixedPoint_le bc hk hα hV hc₀).2
  have hXstar_en : ‖Xstar (modeEigenLp bc n)‖ ≤ 4 * c₀ := by
    calc ‖Xstar (modeEigenLp bc n)‖
        ≤ ‖Xstar‖ * ‖modeEigenLp bc n‖ := Xstar.le_opNorm _
      _ = ‖Xstar‖ := by rw [norm_modeEigenLp, mul_one]
      _ ≤ 4 * c₀ := hXstar_norm
  have hinner_en : ‖⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ‖ ≤ 4 * c₀ := by
    calc ‖⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ‖
        ≤ ‖modeEigenLp bc n‖ * ‖Xstar (modeEigenLp bc n)‖ := norm_inner_le_norm _ _
      _ = ‖Xstar (modeEigenLp bc n)‖ := by rw [norm_modeEigenLp, one_mul]
      _ ≤ 4 * c₀ := hXstar_en
  have hΓ_en : ‖friedrichsTransform bc k Xstar (modeEigenLp bc n)‖ ≤
      4 * c₀ / modeSpectralGap bc k n := by
    calc ‖friedrichsTransform bc k Xstar (modeEigenLp bc n)‖
        ≤ ‖Xstar (modeEigenLp bc n)‖ / modeSpectralGap bc k n :=
          norm_friedrichsTransform_modeEigenLp_le bc hk Xstar n
      _ ≤ 4 * c₀ / modeSpectralGap bc k n :=
          div_le_div_of_nonneg_right hXstar_en hgap.le
  have hsub_eq : (Xstar - B) (modeEigenLp bc n) =
      B (friedrichsTransform bc k Xstar (modeEigenLp bc n)) -
        ⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ •
          friedrichsTransform bc k Xstar (modeEigenLp bc n) := by
    have hfp : Xstar - B =
        B.comp (friedrichsTransform bc k Xstar) -
          (friedrichsTransform bc k Xstar).comp (diagTransform bc Xstar) := by
      have h := congrArg
        (fun T : L2UnitInterval →L[ℂ] L2UnitInterval ↦ T - B)
        (similarityFixedPoint_eq bc hk hα hV hc₀)
      rwa [add_sub_cancel_right] at h
    calc (Xstar - B) (modeEigenLp bc n)
        = (B.comp (friedrichsTransform bc k Xstar) -
            (friedrichsTransform bc k Xstar).comp (diagTransform bc Xstar))
            (modeEigenLp bc n) := by rw [hfp]
      _ = B (friedrichsTransform bc k Xstar (modeEigenLp bc n)) -
            ⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ •
              friedrichsTransform bc k Xstar (modeEigenLp bc n) := by
          rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            diagTransform_apply_modeEigenLp, map_smul]
  have h20 : ‖(Xstar - B) (modeEigenLp bc n)‖ ≤ 20 * c₀ ^ 2 / modeSpectralGap bc k n := by
    rw [hsub_eq]
    calc ‖B (friedrichsTransform bc k Xstar (modeEigenLp bc n)) -
            ⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ •
              friedrichsTransform bc k Xstar (modeEigenLp bc n)‖
        ≤ ‖B (friedrichsTransform bc k Xstar (modeEigenLp bc n))‖ +
            ‖⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ •
              friedrichsTransform bc k Xstar (modeEigenLp bc n)‖ := norm_sub_le _ _
      _ ≤ c₀ * ‖friedrichsTransform bc k Xstar (modeEigenLp bc n)‖ +
            (4 * c₀) * ‖friedrichsTransform bc k Xstar (modeEigenLp bc n)‖ := by
          refine add_le_add (norm_perturbationOp_apply_le hα hV _) ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right hinner_en (norm_nonneg _)
      _ = (5 * c₀) * ‖friedrichsTransform bc k Xstar (modeEigenLp bc n)‖ := by ring
      _ ≤ (5 * c₀) * (4 * c₀ / modeSpectralGap bc k n) :=
          mul_le_mul_of_nonneg_left hΓ_en (by positivity)
      _ = 20 * c₀ ^ 2 / modeSpectralGap bc k n := by ring
  refine ⟨h20, h20.trans ?_⟩
  exact div_le_div_of_nonneg_right (by nlinarith) hgap.le

/-- Equation `(6.3)` (lines 809–812):
$|\mathrm{asymptoticRemainder}_n| \le \frac{20 c_0^3}{\gamma_n^2} \le
\frac{80 c_0^3}{\gamma_n^2}$. -/
theorem norm_asymptoticRemainder_le_inv_modeSpectralGap_sq (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (n : ℕ) :
    ‖asymptoticRemainder bc hk hα hV hc₀ n‖ ≤
      20 * c₀ ^ 3 / (modeSpectralGap bc k n) ^ 2 ∧
    ‖asymptoticRemainder bc hk hα hV hc₀ n‖ ≤
      80 * c₀ ^ 3 / (modeSpectralGap bc k n) ^ 2 := by
  have hc0_nonneg : 0 ≤ c₀ :=
    (norm_nonneg (perturbationOp V α)).trans (norm_perturbationOp_le hα hV)
  have hgap : 0 < modeSpectralGap bc k n := modeSpectralGap_pos bc hk n
  have h1 := (norm_asymptoticRemainder_le_prom1 bc hk hα hV hc₀ n).1
  have h2 := (norm_similarityFixedPoint_sub_perturbationOp_modeEigenLp_le bc hk hα hV hc₀ n).1
  have h20 : ‖asymptoticRemainder bc hk hα hV hc₀ n‖ ≤
      20 * c₀ ^ 3 / (modeSpectralGap bc k n) ^ 2 := by
    calc ‖asymptoticRemainder bc hk hα hV hc₀ n‖
        ≤ (c₀ / modeSpectralGap bc k n) *
            ‖(similarityFixedPoint bc hk hα hV hc₀ - perturbationOp V α) (modeEigenLp bc n)‖ := h1
      _ ≤ (c₀ / modeSpectralGap bc k n) * (20 * c₀ ^ 2 / modeSpectralGap bc k n) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hc0_nonneg hgap.le)
      _ = 20 * c₀ ^ 3 / (modeSpectralGap bc k n) ^ 2 := by ring
  refine ⟨h20, h20.trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hc3 : 0 ≤ c₀ ^ 3 := pow_nonneg hc0_nonneg 3
  linarith

/-- Equation `(6.4)` (lines 814–818): for $k \ge 1$ and every mode with
$\mathrm{idx}(n) \ge 1$ (all $n \in \mathbb{N}$ for Dirichlet, and $n \ge 1$ for Neumann),
$1 / \gamma_n \le 1 / (\pi^{2k} (\mathrm{idx}(n))^{2k - 1})$. -/
theorem inv_modeSpectralGap_le_inv_pi_pow_mul_modeNatIndex_pow (bc : BoundaryType)
    {k n : ℕ} (hk : 0 < k) (hn : bc = .dirichlet ∨ 1 ≤ n) :
    1 / modeSpectralGap bc k n ≤
      1 / (Real.pi ^ (2 * k) * (modeNatIndex bc n : ℝ) ^ (2 * k - 1)) := by
  have hidx : 1 ≤ modeNatIndex bc n := by
    cases bc with
    | dirichlet => simp
    | neumann =>
      rcases hn with h | h
      · cases h
      · simpa using h
  have hpos : 0 < Real.pi ^ (2 * k) * (modeNatIndex bc n : ℝ) ^ (2 * k - 1) := by
    have : 0 < (modeNatIndex bc n : ℝ) := Nat.cast_pos.mpr hidx
    positivity
  refine one_div_le_one_div_of_le hpos ?_
  cases bc with
  | dirichlet =>
    exact pi_pow_mul_modeNatIndex_pow_le_modeSpectralGap_dirichlet hk n
  | neumann =>
    rcases hn with h | h
    · cases h
    · exact pi_pow_mul_modeNatIndex_pow_le_modeSpectralGap .neumann hk h

/-- Equation `(6.5)` (lines 820–824): for $k \ge 1$ and every mode with
$\mathrm{idx}(n) \ge 1$,
$|\mathrm{asymptoticRemainder}_n| \le \frac{80 c_0^3}{\pi^{4k} (\mathrm{idx}(n))^{4k - 2}}$. -/
theorem norm_asymptoticRemainder_le_inv_modeNatIndex_pow (bc : BoundaryType) {k n : ℕ}
    (hk : 0 < k) {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8)
    (hn : bc = .dirichlet ∨ 1 ≤ n) :
    ‖asymptoticRemainder bc hk hα hV hc₀ n‖ ≤
      80 * c₀ ^ 3 / (Real.pi ^ (4 * k) * (modeNatIndex bc n : ℝ) ^ (4 * k - 2)) := by
  have hc0_nonneg : 0 ≤ c₀ :=
    (norm_nonneg (perturbationOp V α)).trans (norm_perturbationOp_le hα hV)
  have h1 := (norm_asymptoticRemainder_le_inv_modeSpectralGap_sq bc hk hα hV hc₀ n).2
  have hinv := inv_modeSpectralGap_le_inv_pi_pow_mul_modeNatIndex_pow bc hk hn
  have hgap : 0 < modeSpectralGap bc k n := modeSpectralGap_pos bc hk n
  have hpow_eq : (Real.pi ^ (2 * k) * (modeNatIndex bc n : ℝ) ^ (2 * k - 1)) ^ 2 =
      Real.pi ^ (4 * k) * (modeNatIndex bc n : ℝ) ^ (4 * k - 2) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h2k : (2 * k) * 2 = 4 * k := by omega
    have h2k1 : (2 * k - 1) * 2 = 4 * k - 2 := by omega
    rw [h2k, h2k1]
  calc ‖asymptoticRemainder bc hk hα hV hc₀ n‖
      ≤ 80 * c₀ ^ 3 * (1 / modeSpectralGap bc k n) ^ 2 := by
        convert h1 using 1
        ring
    _ ≤ 80 * c₀ ^ 3 *
          (1 / (Real.pi ^ (2 * k) * (modeNatIndex bc n : ℝ) ^ (2 * k - 1))) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hinv 2
    _ = 80 * c₀ ^ 3 / (Real.pi ^ (2 * k) * (modeNatIndex bc n : ℝ) ^ (2 * k - 1)) ^ 2 := by ring
    _ = 80 * c₀ ^ 3 / (Real.pi ^ (4 * k) * (modeNatIndex bc n : ℝ) ^ (4 * k - 2)) := by
        rw [hpow_eq]

/-! ### Section 4: First-Order and Second-Order Terms (6.6)–(6.8) -/

private lemma quasiMeasurePreserving_mul_left_unitIntervalMeasure {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    QuasiMeasurePreserving (fun x : ℝ ↦ α * x) unitIntervalMeasure unitIntervalMeasure := by
  have hα_pos : 0 < α := hα.1
  have hα_lt : α < 1 := hα.2
  have hmeas : Measurable (fun x : ℝ ↦ α * x) := measurable_const_mul α
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, unitIntervalMeasure_def,
    Measure.restrict_apply (hmeas hs)]
  rw [unitIntervalMeasure_def, Measure.restrict_apply hs] at h0
  have hsub : (fun x : ℝ ↦ α * x) ⁻¹' s ∩ Set.Ioo 0 1 ⊆
      (fun x : ℝ ↦ α * x) ⁻¹' (s ∩ Set.Ioo 0 1) := by
    rintro x ⟨hxs, hx0, hx1⟩
    exact ⟨hxs, mul_pos hα_pos hx0, by nlinarith⟩
  have hle : volume ((fun x : ℝ ↦ α * x) ⁻¹' s ∩ Set.Ioo 0 1) ≤
      ENNReal.ofReal |α⁻¹| * volume (s ∩ Set.Ioo 0 1) := by
    calc volume ((fun x : ℝ ↦ α * x) ⁻¹' s ∩ Set.Ioo 0 1)
        ≤ volume ((fun x : ℝ ↦ α * x) ⁻¹' (s ∩ Set.Ioo 0 1)) := measure_mono hsub
      _ = (volume.map (fun x : ℝ ↦ α * x)) (s ∩ Set.Ioo 0 1) :=
          (Measure.map_apply hmeas (hs.inter measurableSet_Ioo)).symm
      _ = ENNReal.ofReal |α⁻¹| * volume (s ∩ Set.Ioo 0 1) := by
          rw [Real.map_volume_mul_left hα_pos.ne', smul_apply, smul_eq_mul]
  rw [h0, mul_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- Integral representation of the perturbation matrix entry
$b_{m, j}^{\mathrm{mode}} = \langle e_m, \mathcal{B}(\alpha) e_j \rangle_{\mathbb{C}} =
-\int_0^1 V(x) e_j(\alpha x) e_m(x)\,dx$. -/
theorem bCoeffMode_eq_intervalIntegral (bc : BoundaryType) {V : ℝ → ℂ} {α : ℝ}
    (hV : MemLp V ∞ unitIntervalMeasure) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (m j : ℕ) :
    bCoeffMode bc V α m j =
      -∫ x in (0 : ℝ)..1, V x * modeEigenfun bc j (α * x) * modeEigenfun bc m x := by
  rw [bCoeffMode_def, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_neg, ← unitIntervalMeasure_def]
  have hqmp := quasiMeasurePreserving_mul_left_unitIntervalMeasure hα
  refine integral_congr_ae ?_
  filter_upwards [coeFn_modeEigenLp bc m,
    coeFn_perturbationOp hV hα (modeEigenLp bc j),
    hqmp.ae (coeFn_modeEigenLp bc j)] with x hxm hpert hxj
  rw [RCLike.inner_apply, hxm, hpert, hxj]
  have hreal : (starRingEnd ℂ) (modeEigenfun bc m x) = modeEigenfun bc m x := by
    cases bc
    · rw [modeEigenfun_dirichlet, dirichletEigenfun_apply]
      exact Complex.conj_ofReal _
    · rw [modeEigenfun_neumann, neumannEigenfun_def]
      exact Complex.conj_ofReal _
  rw [hreal]
  ring

/-- For Dirichlet boundary conditions, the orthonormal basis entry `bCoeffMode .dirichlet V α m j`
coincides with Equation `(2.5)` (line 212):
$b_{m, j}^{\mathrm{mode}}(.dirichlet) = b_{m+1, j+1}^D$. -/
theorem bCoeffMode_dirichlet_eq_bCoeffDirichlet {V : ℝ → ℂ} {α : ℝ}
    (hV : MemLp V ∞ unitIntervalMeasure) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (m j : ℕ) :
    bCoeffMode .dirichlet V α m j = bCoeffDirichlet V α (m + 1) (j + 1) := by
  rw [bCoeffMode_eq_intervalIntegral .dirichlet hV hα, bCoeffDirichlet_def, neg_mul,
    ← intervalIntegral.integral_const_mul, ← neg_inj, neg_neg, neg_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [modeEigenfun_dirichlet, dirichletEigenfun_apply]
  have hreal : (Real.sqrt 2 * Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) * (α * x))) *
      (Real.sqrt 2 * Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)) =
      2 * (Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) * α * x) *
        Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have harg : Real.pi * ((j + 1 : ℕ) : ℝ) * (α * x) =
        Real.pi * ((j + 1 : ℕ) : ℝ) * α * x := by ring
    rw [harg]
    calc (Real.sqrt 2 * Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) * α * x)) *
          (Real.sqrt 2 * Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) * α * x) *
              Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)) := by ring
      _ = 2 * (Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) * α * x) *
            Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)) := by rw [h2]
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  rw [Complex.ofReal_mul (Real.sqrt 2 * _), Complex.ofReal_mul (2 : ℝ),
    Complex.ofReal_ofNat] at hcast
  linear_combination V x * hcast

/-- For Neumann boundary conditions and indices $m \ge 1$, $j \ge 1$, the orthonormal basis entry
`bCoeffMode .neumann V α m j` coincides with Equation `(2.7)` (line 222):
$b_{m, j}^{\mathrm{mode}}(.neumann) = b_{m, j}^N$. -/
theorem bCoeffMode_neumann_eq_bCoeffNeumann_of_pos {V : ℝ → ℂ} {α : ℝ}
    (hV : MemLp V ∞ unitIntervalMeasure) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {m j : ℕ} (hm : m ≠ 0) (hj : j ≠ 0) :
    bCoeffMode .neumann V α m j = bCoeffNeumann V α m j := by
  rw [bCoeffMode_eq_intervalIntegral .neumann hV hα, bCoeffNeumann_def, neg_mul,
    ← intervalIntegral.integral_const_mul, ← neg_inj, neg_neg, neg_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [modeEigenfun_neumann, modeEigenfun_neumann, neumannEigenfun_ne_zero hm,
    neumannEigenfun_ne_zero hj]
  have hreal : (Real.sqrt 2 * Real.cos (Real.pi * (j : ℝ) * (α * x))) *
      (Real.sqrt 2 * Real.cos (Real.pi * (m : ℝ) * x)) =
      2 * (Real.cos (Real.pi * (j : ℝ) * α * x) *
        Real.cos (Real.pi * (m : ℝ) * x)) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have harg : Real.pi * (j : ℝ) * (α * x) = Real.pi * (j : ℝ) * α * x := by ring
    rw [harg]
    calc (Real.sqrt 2 * Real.cos (Real.pi * (j : ℝ) * α * x)) *
          (Real.sqrt 2 * Real.cos (Real.pi * (m : ℝ) * x))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.cos (Real.pi * (j : ℝ) * α * x) *
              Real.cos (Real.pi * (m : ℝ) * x)) := by ring
      _ = 2 * (Real.cos (Real.pi * (j : ℝ) * α * x) *
            Real.cos (Real.pi * (m : ℝ) * x)) := by rw [h2]
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  rw [Complex.ofReal_mul (Real.sqrt 2 * _), Complex.ofReal_mul (2 : ℝ),
    Complex.ofReal_ofNat] at hcast
  linear_combination V x * hcast

/-- For Neumann boundary conditions at $(m, j) = (0, 0)$, the unit-norm mode $e_0^N(x) = 1$ gives
$b_{0, 0}^{\mathrm{mode}}(.neumann) = -\int_0^1 V(x)\,dx = \frac{1}{2} b_{0, 0}^N$. -/
theorem bCoeffMode_neumann_zero_zero {V : ℝ → ℂ} {α : ℝ}
    (hV : MemLp V ∞ unitIntervalMeasure) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    bCoeffMode .neumann V α 0 0 = -∫ x in (0 : ℝ)..1, V x ∧
      bCoeffMode .neumann V α 0 0 = (1 / 2 : ℂ) * bCoeffNeumann V α 0 0 := by
  have h1 : bCoeffMode .neumann V α 0 0 = -∫ x in (0 : ℝ)..1, V x := by
    rw [bCoeffMode_eq_intervalIntegral .neumann hV hα]
    simp [modeEigenfun_neumann, neumannEigenfun_zero]
  have h2 : bCoeffNeumann V α 0 0 = -2 * ∫ x in (0 : ℝ)..1, V x := by
    rw [bCoeffNeumann_def]
    simp
  refine ⟨h1, ?_⟩
  rw [h1, h2]
  ring

/-- For Neumann boundary conditions with $n \ge 1$ and $j = 0$, the product of off-diagonal entries
with the ground mode $e_0^N(x) = 1$ satisfies
$b_{n, 0}^{\mathrm{mode}} b_{0, n}^{\mathrm{mode}} = \frac{1}{2} b_{n, 0}^N b_{0, n}^N$. -/
theorem bCoeffMode_neumann_mul_zero_eq_half {V : ℝ → ℂ} {α : ℝ}
    (hV : MemLp V ∞ unitIntervalMeasure) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : n ≠ 0) :
    bCoeffMode .neumann V α n 0 * bCoeffMode .neumann V α 0 n =
      (1 / 2 : ℂ) * (bCoeffNeumann V α n 0 * bCoeffNeumann V α 0 n) := by
  have hn0 : bCoeffMode .neumann V α n 0 =
      -(Real.sqrt 2 : ℂ) * ∫ x in (0 : ℝ)..1,
        V x * ((Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by
    rw [bCoeffMode_eq_intervalIntegral .neumann hV hα, neg_mul,
      ← intervalIntegral.integral_const_mul, ← neg_inj, neg_neg, neg_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [modeEigenfun_neumann, modeEigenfun_neumann, neumannEigenfun_zero,
      neumannEigenfun_ne_zero hn, mul_one, Complex.ofReal_mul]
    ring
  have h0n : bCoeffMode .neumann V α 0 n =
      -(Real.sqrt 2 : ℂ) * ∫ x in (0 : ℝ)..1,
        V x * ((Real.cos (Real.pi * (n : ℝ) * α * x) : ℝ) : ℂ) := by
    rw [bCoeffMode_eq_intervalIntegral .neumann hV hα, neg_mul,
      ← intervalIntegral.integral_const_mul, ← neg_inj, neg_neg, neg_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [modeEigenfun_neumann, modeEigenfun_neumann, neumannEigenfun_zero,
      neumannEigenfun_ne_zero hn, mul_one]
    have harg : Real.pi * (n : ℝ) * (α * x) = Real.pi * (n : ℝ) * α * x := by ring
    rw [harg, Complex.ofReal_mul]
    ring
  have hbn0 : bCoeffNeumann V α n 0 =
      -2 * ∫ x in (0 : ℝ)..1, V x * ((Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by
    rw [bCoeffNeumann_def]
    simp
  have hb0n : bCoeffNeumann V α 0 n =
      -2 * ∫ x in (0 : ℝ)..1, V x * ((Real.cos (Real.pi * (n : ℝ) * α * x) : ℝ) : ℂ) := by
    rw [bCoeffNeumann_def]
    simp
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt zero_le_two
  rw [hn0, h0n, hbn0, hb0n]
  calc (-(Real.sqrt 2 : ℂ) * ∫ x in (0 : ℝ)..1,
          V x * ((Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)) *
        (-(Real.sqrt 2 : ℂ) * ∫ x in (0 : ℝ)..1,
          V x * ((Real.cos (Real.pi * (n : ℝ) * α * x) : ℝ) : ℂ))
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
          (∫ x in (0 : ℝ)..1, V x * ((Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)) *
          (∫ x in (0 : ℝ)..1, V x * ((Real.cos (Real.pi * (n : ℝ) * α * x) : ℝ) : ℂ)) := by ring
    _ = (1 / 2 : ℂ) *
          ((-2 * ∫ x in (0 : ℝ)..1, V x * ((Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)) *
            (-2 * ∫ x in (0 : ℝ)..1,
              V x * ((Real.cos (Real.pi * (n : ℝ) * α * x) : ℝ) : ℂ))) := by
        rw [h2]
        ring

/-- Equation `(6.6)` (line 830): for Dirichlet boundary conditions,
$-(J\mathcal{B}(\alpha) e_m^D, e_m^D)_{L^2(0, 1)} = -b_{m+1, m+1}^D =
2 \int_0^1 V(x) \sin(\pi (m+1) \alpha x) \sin(\pi (m+1) x)\,dx$. -/
theorem firstOrderTerm_dirichlet_eq {V : ℝ → ℂ} {α : ℝ}
    (hV : MemLp V ∞ unitIntervalMeasure) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    firstOrderTerm .dirichlet V α m =
      2 * ∫ x in (0 : ℝ)..1,
        V x * ((Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * α * x) *
          Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) := by
  rw [firstOrderTerm_def, bCoeffMode_dirichlet_eq_bCoeffDirichlet hV hα, bCoeffDirichlet_def]
  ring

/-- Equation `(6.7)` (line 835): for Neumann boundary conditions and every
excited mode $n \ge 1$,
$-(J\mathcal{B}(\alpha) e_n^N, e_n^N)_{L^2(0, 1)} = -b_{n, n}^N =
2 \int_0^1 V(x) \cos(\pi n \alpha x) \cos(\pi n x)\,dx$. -/
theorem firstOrderTerm_neumann_eq_of_pos {V : ℝ → ℂ} {α : ℝ}
    (hV : MemLp V ∞ unitIntervalMeasure) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : n ≠ 0) :
    firstOrderTerm .neumann V α n =
      2 * ∫ x in (0 : ℝ)..1,
        V x * ((Real.cos (Real.pi * (n : ℝ) * α * x) *
          Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by
  rw [firstOrderTerm_def, bCoeffMode_neumann_eq_bCoeffNeumann_of_pos hV hα hn hn,
    bCoeffNeumann_def]
  ring

/-- Equation `(6.8)` (lines 840–844): the second-order operator term
$\langle e_n, J(\mathcal{B}(\alpha)\Gamma\mathcal{B}(\alpha)) e_n \rangle_{\mathbb{C}}$ equals the
convergent infinite series `secondOrderSeriesTerm bc k V α n`. -/
theorem secondOrderOpTerm_eq_secondOrderSeriesTerm (bc : BoundaryType) (k : ℕ)
    (V : ℝ → ℂ) (α : ℝ) (n : ℕ) :
    secondOrderOpTerm bc k V α n = secondOrderSeriesTerm bc k V α n ∧
      Summable (fun j : ℕ ↦
        if j = n then (0 : ℂ)
        else bCoeffMode bc V α n j * bCoeffMode bc V α j n /
          ((modeEigenvalue bc k j : ℂ) - (modeEigenvalue bc k n : ℂ))) := by
  let b := eigenHilbertBasis bc
  let B := perturbationOp V α
  let u := B.adjoint (modeEigenLp bc n)
  let v := friedrichsTransform bc k B (modeEigenLp bc n)
  have hadj : secondOrderOpTerm bc k V α n = ⟪u, v⟫_ℂ := by
    rw [secondOrderOpTerm_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
  have hparseval := (LinearIsometryEquiv.inner_map_map b.repr u v).symm
  have hterm : (fun j : ℕ ↦ ⟪b.repr u j, b.repr v j⟫_ℂ) =
      fun j : ℕ ↦
        if j = n then (0 : ℂ)
        else bCoeffMode bc V α n j * bCoeffMode bc V α j n /
          ((modeEigenvalue bc k j : ℂ) - (modeEigenvalue bc k n : ℂ)) := by
    ext j
    rw [RCLike.inner_apply, eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply]
    dsimp only [u, v]
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm,
      inner_modeEigenLp_friedrichsTransform, bCoeffMode_def, bCoeffMode_def]
    by_cases hjn : j = n
    · simp [hjn]
    · simp only [hjn, ↓reduceIte]
      ring
  have hsumm : Summable (fun j : ℕ ↦ ⟪b.repr u j, b.repr v j⟫_ℂ) :=
    (lp.hasSum_inner (b.repr u) (b.repr v)).summable
  rw [hterm] at hsumm
  refine ⟨?_, hsumm⟩
  rw [hadj, hparseval, lp.inner_eq_tsum, hterm, ← secondOrderSeriesTerm_def]

/-- Equation `(6.8)` (line 843) with explicit factor $1 / \pi^{2k}$ factored out
of the denominator $\mu_j - \mu_n = \pi^{2k}(\mathrm{idx}(j)^{2k} - \mathrm{idx}(n)^{2k})$. -/
theorem secondOrderSeriesTerm_eq_inv_pi_pow_mul_tsum (bc : BoundaryType) (k : ℕ)
    (V : ℝ → ℂ) (α : ℝ) (n : ℕ) :
    secondOrderSeriesTerm bc k V α n =
      (1 / (Real.pi : ℂ) ^ (2 * k)) *
        ∑' j : ℕ,
          if j = n then (0 : ℂ)
          else bCoeffMode bc V α n j * bCoeffMode bc V α j n /
            (((modeNatIndex bc j : ℂ) ^ (2 * k)) - ((modeNatIndex bc n : ℂ) ^ (2 * k))) := by
  rw [secondOrderSeriesTerm_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  by_cases hjn : j = n
  · simp [hjn]
  · simp only [hjn, ↓reduceIte, modeEigenvalue_def, unperturbedEigenvalue_eq_pi_pow_mul_nat_pow]
    push_cast
    rw [← mul_sub, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring

/-- Section 6 decay bound for the second-order series term (lines 850–855):
$|\mathrm{secondOrderSeriesTerm}_n| \le \frac{c_0^2}{\gamma_n} \le \frac{2 c_0^2}{\gamma_n}$, and
for $\mathrm{idx}(n) \ge 1$,
$|\mathrm{secondOrderSeriesTerm}_n| \le \frac{2 c_0^2}{\pi^{2k} (\mathrm{idx}(n))^{2k - 1}}$. -/
theorem norm_secondOrderSeriesTerm_le (bc : BoundaryType) {k n : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) :
    ‖secondOrderSeriesTerm bc k V α n‖ ≤ c₀ ^ 2 / modeSpectralGap bc k n ∧
      ‖secondOrderSeriesTerm bc k V α n‖ ≤ 2 * c₀ ^ 2 / modeSpectralGap bc k n ∧
      (bc = .dirichlet ∨ 1 ≤ n →
        ‖secondOrderSeriesTerm bc k V α n‖ ≤
          2 * c₀ ^ 2 / (Real.pi ^ (2 * k) * (modeNatIndex bc n : ℝ) ^ (2 * k - 1))) := by
  have hc0_nonneg : 0 ≤ c₀ :=
    (norm_nonneg (perturbationOp V α)).trans (norm_perturbationOp_le hα hV)
  have hgap : 0 < modeSpectralGap bc k n := modeSpectralGap_pos bc hk n
  rw [← (secondOrderOpTerm_eq_secondOrderSeriesTerm bc k V α n).1, secondOrderOpTerm_def,
    ContinuousLinearMap.comp_apply]
  have hBen : ‖perturbationOp V α (modeEigenLp bc n)‖ ≤ c₀ := by
    calc ‖perturbationOp V α (modeEigenLp bc n)‖
        ≤ c₀ * ‖modeEigenLp bc n‖ := norm_perturbationOp_apply_le hα hV _
      _ = c₀ := by rw [norm_modeEigenLp, mul_one]
  have h1 : ‖⟪modeEigenLp bc n,
      perturbationOp V α
        (friedrichsTransform bc k (perturbationOp V α) (modeEigenLp bc n))⟫_ℂ‖ ≤
      c₀ ^ 2 / modeSpectralGap bc k n := by
    calc ‖⟪modeEigenLp bc n,
            perturbationOp V α
              (friedrichsTransform bc k (perturbationOp V α) (modeEigenLp bc n))⟫_ℂ‖
        ≤ ‖modeEigenLp bc n‖ *
            ‖perturbationOp V α
              (friedrichsTransform bc k (perturbationOp V α) (modeEigenLp bc n))‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (c₀ * ‖friedrichsTransform bc k (perturbationOp V α) (modeEigenLp bc n)‖) := by
          rw [norm_modeEigenLp]
          exact mul_le_mul_of_nonneg_left (norm_perturbationOp_apply_le hα hV _) zero_le_one
      _ ≤ 1 * (c₀ * (‖perturbationOp V α (modeEigenLp bc n)‖ / modeSpectralGap bc k n)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (norm_friedrichsTransform_modeEigenLp_le bc hk (perturbationOp V α) n) hc0_nonneg)
            zero_le_one
      _ ≤ 1 * (c₀ * (c₀ / modeSpectralGap bc k n)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hBen hgap.le) hc0_nonneg)
            zero_le_one
      _ = c₀ ^ 2 / modeSpectralGap bc k n := by ring
  have h2 : c₀ ^ 2 / modeSpectralGap bc k n ≤ 2 * c₀ ^ 2 / modeSpectralGap bc k n :=
    div_le_div_of_nonneg_right (by nlinarith) hgap.le
  refine ⟨h1, h1.trans h2, fun hn ↦ (h1.trans h2).trans ?_⟩
  have hinv := inv_modeSpectralGap_le_inv_pi_pow_mul_modeNatIndex_pow bc hk hn
  calc 2 * c₀ ^ 2 / modeSpectralGap bc k n
      = 2 * c₀ ^ 2 * (1 / modeSpectralGap bc k n) := by ring
    _ ≤ 2 * c₀ ^ 2 * (1 / (Real.pi ^ (2 * k) * (modeNatIndex bc n : ℝ) ^ (2 * k - 1))) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * c₀ ^ 2 / (Real.pi ^ (2 * k) * (modeNatIndex bc n : ℝ) ^ (2 * k - 1)) := by ring

/-! ### Section 5: Theorem 2, Section 2 Example, and Neumann Ground-Mode Note -/

/-- Theorem 2, Dirichlet part (Eqs. `(2.4)`–`(2.5)`, lines 200–213 & 224):
under $\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$ with $\alpha \in (0, 1)$ and $c_0 < 1/8$,
the spectrum of the Dirichlet operator $\mathcal{H}(\alpha)$ is
$\{\lambda_m \mid m \in \mathbb{N}\}$ where (setting $n = m + 1 \ge 1$) every eigenvalue
$\lambda_m$ satisfies the uniform asymptotic expansion (2.4) with remainder
$|R_m| \le \frac{80 c_0^3}{\pi^{4k} n^{4k - 2}}$ uniformly in $\alpha \in (0, 1)$ and $n \ge 1$. -/
theorem theorem2_dirichlet_asymptotics {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) (m : ℕ) :
    let n := m + 1
    perturbedEigenvalue .dirichlet hk hα hV hc₀ m ∈
      (nonlocalDelayOp .dirichlet k V α).spectrum ∧
    perturbedEigenvalue .dirichlet hk hα hV hc₀ m =
      ((Real.pi * (n : ℝ)) ^ (2 * k) : ℂ) +
        2 * (∫ x in (0 : ℝ)..1,
          V x * ((Real.sin (Real.pi * (n : ℝ) * α * x) *
            Real.sin (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)) -
        (1 / (Real.pi : ℂ) ^ (2 * k)) *
          (∑' j : ℕ,
            if j = m then (0 : ℂ)
            else bCoeffDirichlet V α n (j + 1) * bCoeffDirichlet V α (j + 1) n /
              ((((j + 1 : ℕ) : ℂ) ^ (2 * k)) - ((n : ℂ) ^ (2 * k)))) +
        asymptoticRemainder .dirichlet hk hα hV hc₀ m ∧
    ‖asymptoticRemainder .dirichlet hk hα hV hc₀ m‖ ≤
      80 * c₀ ^ 3 / (Real.pi ^ (4 * k) * (n : ℝ) ^ (4 * k - 2)) := by
  dsimp only
  have hV_mem : MemLp V ∞ unitIntervalMeasure :=
    ((satisfiesPotentialBound_iff V α c₀).mp hV).1
  have hmem : perturbedEigenvalue .dirichlet hk hα hV hc₀ m ∈
      (nonlocalDelayOp .dirichlet k V α).spectrum := by
    rw [(spectrum_nonlocalDelayOp_eq_range_perturbedEigenvalue .dirichlet hk hα hV hc₀).1]
    exact ⟨m, rfl⟩
  have hmu : (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ (2 * k) : ℝ) : ℂ) =
      ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ (2 * k) : ℂ) := by
    push_cast
    rfl
  have htsum : (∑' j : ℕ,
      if j = m then (0 : ℂ)
      else bCoeffMode .dirichlet V α m j * bCoeffMode .dirichlet V α j m /
        (((modeNatIndex .dirichlet j : ℂ) ^ (2 * k)) -
          ((modeNatIndex .dirichlet m : ℂ) ^ (2 * k)))) =
      (∑' j : ℕ,
        if j = m then (0 : ℂ)
        else bCoeffDirichlet V α (m + 1) (j + 1) * bCoeffDirichlet V α (j + 1) (m + 1) /
          ((((j + 1 : ℕ) : ℂ) ^ (2 * k)) - (((m + 1 : ℕ) : ℂ) ^ (2 * k)))) := by
    refine tsum_congr fun j ↦ ?_
    rw [bCoeffMode_dirichlet_eq_bCoeffDirichlet hV_mem hα m j,
      bCoeffMode_dirichlet_eq_bCoeffDirichlet hV_mem hα j m,
      modeNatIndex_dirichlet, modeNatIndex_dirichlet]
  have hexp : perturbedEigenvalue .dirichlet hk hα hV hc₀ m =
      ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ (2 * k) : ℂ) +
        2 * (∫ x in (0 : ℝ)..1,
          V x * ((Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * α * x) *
            Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ)) -
        (1 / (Real.pi : ℂ) ^ (2 * k)) *
          (∑' j : ℕ,
            if j = m then (0 : ℂ)
            else bCoeffDirichlet V α (m + 1) (j + 1) * bCoeffDirichlet V α (j + 1) (m + 1) /
              ((((j + 1 : ℕ) : ℂ) ^ (2 * k)) - (((m + 1 : ℕ) : ℂ) ^ (2 * k)))) +
        asymptoticRemainder .dirichlet hk hα hV hc₀ m := by
    rw [perturbedEigenvalue_eq_abstrasympt .dirichlet hk hα hV hc₀ m,
      modeEigenvalue_dirichlet, unperturbedEigenvalue_def, hmu,
      firstOrderTerm_dirichlet_eq hV_mem hα m,
      (secondOrderOpTerm_eq_secondOrderSeriesTerm .dirichlet k V α m).1,
      secondOrderSeriesTerm_eq_inv_pi_pow_mul_tsum, htsum]
  have herr := norm_asymptoticRemainder_le_inv_modeNatIndex_pow .dirichlet hk hα hV hc₀
    (Or.inl rfl) (n := m)
  rw [modeNatIndex_dirichlet] at herr
  exact ⟨hmem, hexp, herr⟩

/-- Theorem 2, Neumann part (Eqs. `(2.6)`–`(2.7)`, lines 214–225):
under $\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$ with $\alpha \in (0, 1)$ and $c_0 < 1/8$, for
every excited Neumann mode $n \ge 1$, the eigenvalue $\lambda_n$ of the Neumann operator
$\mathcal{H}(\alpha)$ satisfies the uniform asymptotic expansion (2.6) with remainder
$|R_n| \le \frac{80 c_0^3}{\pi^{4k} n^{4k - 2}}$ uniformly in $\alpha \in (0, 1)$ and $n \ge 1$
(where $b_{n, j}^{\mathrm{mode}} = b_{n, j}^N$ for all $j \ge 1$ and
$b_{n, 0}^{\mathrm{mode}} b_{0, n}^{\mathrm{mode}} = \frac{1}{2} b_{n, 0}^N b_{0, n}^N$). -/
theorem theorem2_neumann_asymptotics {k n : ℕ} (hk : 0 < k) (hn : 1 ≤ n)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    perturbedEigenvalue .neumann hk hα hV hc₀ n ∈
      (nonlocalDelayOp .neumann k V α).spectrum ∧
    perturbedEigenvalue .neumann hk hα hV hc₀ n =
      ((Real.pi * (n : ℝ)) ^ (2 * k) : ℂ) +
        2 * (∫ x in (0 : ℝ)..1,
          V x * ((Real.cos (Real.pi * (n : ℝ) * α * x) *
            Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)) -
        (1 / (Real.pi : ℂ) ^ (2 * k)) *
          (∑' j : ℕ,
            if j = n then (0 : ℂ)
            else bCoeffMode .neumann V α n j * bCoeffMode .neumann V α j n /
              (((j : ℂ) ^ (2 * k)) - ((n : ℂ) ^ (2 * k)))) +
        asymptoticRemainder .neumann hk hα hV hc₀ n ∧
    ‖asymptoticRemainder .neumann hk hα hV hc₀ n‖ ≤
      80 * c₀ ^ 3 / (Real.pi ^ (4 * k) * (n : ℝ) ^ (4 * k - 2)) := by
  have hn0 : n ≠ 0 := by omega
  have hV_mem : MemLp V ∞ unitIntervalMeasure :=
    ((satisfiesPotentialBound_iff V α c₀).mp hV).1
  have hmem : perturbedEigenvalue .neumann hk hα hV hc₀ n ∈
      (nonlocalDelayOp .neumann k V α).spectrum := by
    rw [(spectrum_nonlocalDelayOp_eq_range_perturbedEigenvalue .neumann hk hα hV hc₀).1]
    exact ⟨n, rfl⟩
  have hmu : (((Real.pi * (n : ℝ)) ^ (2 * k) : ℝ) : ℂ) =
      ((Real.pi * (n : ℝ)) ^ (2 * k) : ℂ) := by
    push_cast
    rfl
  have hexp : perturbedEigenvalue .neumann hk hα hV hc₀ n =
      ((Real.pi * (n : ℝ)) ^ (2 * k) : ℂ) +
        2 * (∫ x in (0 : ℝ)..1,
          V x * ((Real.cos (Real.pi * (n : ℝ) * α * x) *
            Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)) -
        (1 / (Real.pi : ℂ) ^ (2 * k)) *
          (∑' j : ℕ,
            if j = n then (0 : ℂ)
            else bCoeffMode .neumann V α n j * bCoeffMode .neumann V α j n /
              (((j : ℂ) ^ (2 * k)) - ((n : ℂ) ^ (2 * k)))) +
        asymptoticRemainder .neumann hk hα hV hc₀ n := by
    rw [perturbedEigenvalue_eq_abstrasympt .neumann hk hα hV hc₀ n,
      modeEigenvalue_neumann, unperturbedEigenvalue_def, hmu,
      firstOrderTerm_neumann_eq_of_pos hV_mem hα hn0,
      (secondOrderOpTerm_eq_secondOrderSeriesTerm .neumann k V α n).1,
      secondOrderSeriesTerm_eq_inv_pi_pow_mul_tsum]
    simp only [modeNatIndex_neumann]
  have herr := norm_asymptoticRemainder_le_inv_modeNatIndex_pow .neumann hk hα hV hc₀
    (Or.inr hn)
  rw [modeNatIndex_neumann] at herr
  exact ⟨hmem, hexp, herr⟩

/-- Theorem 2, Neumann ground-mode ($n = 0$) expansion (Eq. `(2.6)`,
lines 214–225): with the normalized ground eigenfunction $e_0^N(x) = 1$, the $n = 0$ eigenvalue
$\lambda_0$ of the Neumann operator $\mathcal{H}(\alpha)$ satisfies
$\lambda_0 = \int_0^1 V(x)\,dx - \frac{1}{\pi^{2k}} \sum_{j=1}^\infty
\frac{b_{0, j}^{\mathrm{mode}} b_{j, 0}^{\mathrm{mode}}}{j^{2k}} + R_0$ with
$|R_0| \le \frac{80 c_0^3}{\pi^{4k}}$ uniformly in $\alpha \in (0, 1)$. -/
theorem theorem2_neumann_asymptotics_zero {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hc₀ : c₀ < 1 / 8) :
    perturbedEigenvalue .neumann hk hα hV hc₀ 0 ∈
      (nonlocalDelayOp .neumann k V α).spectrum ∧
    perturbedEigenvalue .neumann hk hα hV hc₀ 0 =
      (∫ x in (0 : ℝ)..1, V x) -
        (1 / (Real.pi : ℂ) ^ (2 * k)) *
          (∑' j : ℕ,
            if j = 0 then (0 : ℂ)
            else bCoeffMode .neumann V α 0 j * bCoeffMode .neumann V α j 0 /
              ((j : ℂ) ^ (2 * k))) +
        asymptoticRemainder .neumann hk hα hV hc₀ 0 ∧
    ‖asymptoticRemainder .neumann hk hα hV hc₀ 0‖ ≤
      80 * c₀ ^ 3 / Real.pi ^ (4 * k) := by
  have hV_mem : MemLp V ∞ unitIntervalMeasure :=
    ((satisfiesPotentialBound_iff V α c₀).mp hV).1
  have hmem : perturbedEigenvalue .neumann hk hα hV hc₀ 0 ∈
      (nonlocalDelayOp .neumann k V α).spectrum := by
    rw [(spectrum_nonlocalDelayOp_eq_range_perturbedEigenvalue .neumann hk hα hV hc₀).1]
    exact ⟨0, rfl⟩
  have h0_eig : (modeEigenvalue .neumann k 0 : ℂ) = 0 := by
    rw [modeEigenvalue_neumann, unperturbedEigenvalue_def, Nat.cast_zero, mul_zero,
      zero_pow (by omega : 2 * k ≠ 0), Complex.ofReal_zero]
  have hfirst : firstOrderTerm .neumann V α 0 = ∫ x in (0 : ℝ)..1, V x := by
    rw [firstOrderTerm_def, (bCoeffMode_neumann_zero_zero hV_mem hα).1, neg_neg]
  have htsum : (∑' j : ℕ,
      if j = 0 then (0 : ℂ)
      else bCoeffMode .neumann V α 0 j * bCoeffMode .neumann V α j 0 /
        (((modeNatIndex .neumann j : ℂ) ^ (2 * k)) -
          ((modeNatIndex .neumann 0 : ℂ) ^ (2 * k)))) =
      (∑' j : ℕ,
        if j = 0 then (0 : ℂ)
        else bCoeffMode .neumann V α 0 j * bCoeffMode .neumann V α j 0 /
          ((j : ℂ) ^ (2 * k))) := by
    refine tsum_congr fun j ↦ ?_
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte, modeNatIndex_neumann, Nat.cast_zero,
        zero_pow (by omega : 2 * k ≠ 0), sub_zero]
  have hexp : perturbedEigenvalue .neumann hk hα hV hc₀ 0 =
      (∫ x in (0 : ℝ)..1, V x) -
        (1 / (Real.pi : ℂ) ^ (2 * k)) *
          (∑' j : ℕ,
            if j = 0 then (0 : ℂ)
            else bCoeffMode .neumann V α 0 j * bCoeffMode .neumann V α j 0 /
              ((j : ℂ) ^ (2 * k))) +
        asymptoticRemainder .neumann hk hα hV hc₀ 0 := by
    rw [perturbedEigenvalue_eq_abstrasympt .neumann hk hα hV hc₀ 0, h0_eig, zero_add, hfirst,
      (secondOrderOpTerm_eq_secondOrderSeriesTerm .neumann k V α 0).1,
      secondOrderSeriesTerm_eq_inv_pi_pow_mul_tsum, htsum]
  have hrem0 := (norm_asymptoticRemainder_le_inv_modeSpectralGap_sq .neumann hk hα hV hc₀ 0).2
  rw [modeSpectralGap_neumann_zero hk, neumannZeroGap_def, ← pow_mul,
    show 2 * k * 2 = 4 * k by omega] at hrem0
  exact ⟨hmem, hexp, hrem0⟩

/-- Section 2 Concrete Example (lines 279–286): for $k = 2$, Dirichlet boundary conditions, and
$V(x) = e^{ix}\sqrt{\alpha}/20$ (`examplePotential α`), the potential bound
$\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$ holds with $c_0 = 1/20 < 1/8$, and every eigenvalue
$\lambda_m$ ($n = m + 1 \ge 1$) of the fourth-order nonlocal delay operator $\mathcal{H}(\alpha)$
satisfies the asymptotic expansion `\eqref{asymptDir}` with remainder bounded by
$\frac{80 (1/20)^3}{\pi^8 n^6} = \frac{1}{100 \pi^8 n^6}$. -/
theorem example_k2_dirichlet_spectral_asymptotics {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    let hk : 0 < (2 : ℕ) := by decide
    let hV := satisfiesPotentialBound_examplePotential hα
    let hc₀ : (1 / 20 : ℝ) < 1 / 8 := by norm_num
    let n := m + 1
    SatisfiesPotentialBound (examplePotential α) α (1 / 20) ∧
      (nonlocalDelayOp .dirichlet 2 (examplePotential α) α).HasCompactResolvent ∧
      perturbedEigenvalue .dirichlet hk hα hV hc₀ m ∈
        (nonlocalDelayOp .dirichlet 2 (examplePotential α) α).spectrum ∧
      ‖asymptoticRemainder .dirichlet hk hα hV hc₀ m‖ ≤
        1 / (100 * Real.pi ^ 8 * (n : ℝ) ^ 6) := by
  dsimp only
  have hk : 0 < (2 : ℕ) := by decide
  have hV := satisfiesPotentialBound_examplePotential hα
  have hc₀ : (1 / 20 : ℝ) < 1 / 8 := by norm_num
  have hth2 := theorem2_dirichlet_asymptotics hk hα hV hc₀ m
  refine ⟨hV,
    hasCompactResolvent_nonlocalDelayOp .dirichlet hk hα hV (by norm_num),
    hth2.1, ?_⟩
  refine hth2.2.2.trans ?_
  have heq : 80 * (1 / 20 : ℝ) ^ 3 / (Real.pi ^ (4 * 2) * ((m + 1 : ℕ) : ℝ) ^ (4 * 2 - 2)) =
      1 / (100 * Real.pi ^ 8 * ((m + 1 : ℕ) : ℝ) ^ 6) := by
    have hnum : (80 : ℝ) * (1 / 20 : ℝ) ^ 3 = 1 / 100 := by norm_num
    rw [hnum, show 4 * 2 = 8 by rfl, show 4 * 2 - 2 = 6 by rfl, div_div, mul_assoc]
  exact heq.le

/-- Neumann ground-mode ($n = 0$) normalization counterexample:
1. For any $k \ge 1$, $\alpha \in (0, 1)$, and nonzero constant potential $V(x) \equiv c$
   ($c \in \mathbb{C}$, $c \ne 0$), the normalized ground mode $e_0^N(x) = 1$
   (`modeEigenLp .neumann 0`) lies in the domain of the Neumann operator
   $\mathcal{H}(\alpha) = \mathcal{A} - \mathcal{B}(\alpha)$ (`nonlocalDelayOp .neumann k`) and
   satisfies $\mathcal{H}(\alpha) e_0^N = c \cdot e_0^N$, so $c$ is an exact eigenvalue of
   $\mathcal{H}(\alpha)$ with $c = \int_0^1 V(x)\,dx$.
2. By contrast, the unnormalized $n = 0$ formula $e_0(x) = \sqrt{2}\cos(\pi \cdot 0 \cdot x) =
   \sqrt{2}$ (`paperNeumannEigenfun 0`) printed in Equation `(5.2)` (line 604) has
   $\int_0^1 |e_0(x)|^2\,dx = 2 \ne 1$, whereas $\|e_0^N\|_{L^2(0, 1)} = 1$, and the first-order
   term printed in Equation `(2.6)` (line 216) and Equation `(6.7)`
   (line 835) at $n = 0$ evaluates to
   $2 \int_0^1 V(x)\cos(0)\cos(0)\,dx = 2c \ne c$ (while all off-diagonal coefficients
   $b_{j, 0}^N = -2 c \int_0^1 \cos(\pi j x)\,dx = 0$ for $j \ge 1$ vanish). -/
theorem neumann_zero_mode_normalization_counterexample {k : ℕ} (hk : 0 < k) (c : ℂ) (hc : c ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    nonlocalDelayOp .neumann k (fun _ : ℝ ↦ c) α
        ⟨modeEigenLp .neumann 0,
          (mem_nonlocalDelayOp_domain_iff .neumann k (fun _ : ℝ ↦ c) α _).mpr
            (modeEigenLp_mem_unperturbedOpDomain .neumann k 0)⟩ =
      c • modeEigenLp .neumann 0 ∧
      c ∈ (nonlocalDelayOp .neumann k (fun _ : ℝ ↦ c) α).pointSpectrum ∧
      (∫ x in (0 : ℝ)..1, ‖paperNeumannEigenfun 0 x‖ ^ 2) = 2 ∧
      (∫ x in (0 : ℝ)..1, ‖paperNeumannEigenfun 0 x‖ ^ 2) ≠ 1 ∧
      ‖modeEigenLp .neumann 0‖ = 1 ∧
      (∫ x in (0 : ℝ)..1, (fun _ : ℝ ↦ c) x) = c ∧
      (2 * ∫ x in (0 : ℝ)..1,
        (fun _ : ℝ ↦ c) x * ((Real.cos (Real.pi * (0 : ℝ) * α * x) *
          Real.cos (Real.pi * (0 : ℝ) * x) : ℝ) : ℂ)) = 2 * c ∧
      (∀ j : ℕ, 1 ≤ j → bCoeffNeumann (fun _ : ℝ ↦ c) α j 0 = 0) ∧
      (2 * ∫ x in (0 : ℝ)..1,
        (fun _ : ℝ ↦ c) x * ((Real.cos (Real.pi * (0 : ℝ) * α * x) *
          Real.cos (Real.pi * (0 : ℝ) * x) : ℝ) : ℂ)) ≠
        (∫ x in (0 : ℝ)..1, (fun _ : ℝ ↦ c) x) := by
  have heig : nonlocalDelayOp .neumann k (fun _ : ℝ ↦ c) α
      ⟨modeEigenLp .neumann 0,
        (mem_nonlocalDelayOp_domain_iff .neumann k (fun _ : ℝ ↦ c) α _).mpr
          (modeEigenLp_mem_unperturbedOpDomain .neumann k 0)⟩ =
      c • modeEigenLp .neumann 0 := by
    rw [nonlocalDelayOp_apply, unperturbedOp_modeEigenLp .neumann k 0]
    have h0_eig : (modeEigenvalue .neumann k 0 : ℂ) = 0 := by
      rw [modeEigenvalue_neumann, unperturbedEigenvalue_def, Nat.cast_zero, mul_zero,
        zero_pow (by omega : 2 * k ≠ 0), Complex.ofReal_zero]
    have hpert : perturbationOp (fun _ : ℝ ↦ c) α (modeEigenLp .neumann 0) =
        (-c) • modeEigenLp .neumann 0 := by
      refine Lp.ext ?_
      have hqmp := quasiMeasurePreserving_mul_left_unitIntervalMeasure hα
      filter_upwards [coeFn_perturbationOp (memLp_const c) hα (modeEigenLp .neumann 0),
        hqmp.ae (coeFn_modeEigenLp .neumann 0),
        coeFn_modeEigenLp .neumann 0,
        Lp.coeFn_smul (-c) (modeEigenLp .neumann 0)] with x hx1 hx2 hx3 hx4
      simp only [hx1, hx2, hx4, Pi.smul_apply, smul_eq_mul, hx3, modeEigenfun_neumann,
        neumannEigenfun_zero]
      ring
    rw [h0_eig, zero_smul, zero_sub, hpert, neg_smul, neg_neg]
  have hpt : c ∈ (nonlocalDelayOp .neumann k (fun _ : ℝ ↦ c) α).pointSpectrum := by
    rw [LinearPMap.mem_pointSpectrum_iff]
    refine ⟨⟨modeEigenLp .neumann 0,
      (mem_nonlocalDelayOp_domain_iff .neumann k (fun _ : ℝ ↦ c) α _).mpr
        (modeEigenLp_mem_unperturbedOpDomain .neumann k 0)⟩, ?_, heig⟩
    intro h0
    have h1 : ‖modeEigenLp .neumann 0‖ = 1 := norm_modeEigenLp .neumann 0
    have h0' : modeEigenLp .neumann 0 = 0 := by simpa using congrArg Subtype.val h0
    rw [h0', norm_zero] at h1
    norm_num at h1
  have hint_paper : (∫ x in (0 : ℝ)..1, ‖paperNeumannEigenfun 0 x‖ ^ 2) = 2 := by
    simp [paperNeumannEigenfun_zero, Real.sq_sqrt zero_le_two]
  have hint_c : (∫ x in (0 : ℝ)..1, (fun _ : ℝ ↦ c) x) = c := by simp
  have hint_2c : (2 * ∫ x in (0 : ℝ)..1,
      (fun _ : ℝ ↦ c) x * ((Real.cos (Real.pi * (0 : ℝ) * α * x) *
        Real.cos (Real.pi * (0 : ℝ) * x) : ℝ) : ℂ)) = 2 * c := by
    simp
  have hbj0 : ∀ j : ℕ, 1 ≤ j → bCoeffNeumann (fun _ : ℝ ↦ c) α j 0 = 0 := by
    intro j hj
    rw [bCoeffNeumann_def]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, one_mul,
      intervalIntegral.integral_const_mul]
    have hcos : (∫ x in (0 : ℝ)..1, ((Real.cos (Real.pi * (j : ℝ) * x) : ℝ) : ℂ)) = 0 := by
      rw [intervalIntegral.integral_ofReal]
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi_ne : Real.pi * (j : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero hj_ne
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * (j : ℝ) * t) / (Real.pi * (j : ℝ)))
            (Real.cos (Real.pi * (j : ℝ) * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * (j : ℝ) * t) (Real.pi * (j : ℝ)) x := by
          simpa using (hasDerivAt_id x).const_mul (Real.pi * (j : ℝ))
        have h2 := (Real.hasDerivAt_sin (Real.pi * (j : ℝ) * x)).comp x h1
        have h3 := h2.div_const (Real.pi * (j : ℝ))
        simpa [mul_div_cancel_right₀ _ hpi_ne] using h3
      have hint_cont : IntervalIntegrable
          (fun x : ℝ ↦ Real.cos (Real.pi * (j : ℝ) * x)) volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦
          Real.cos (Real.pi * (j : ℝ) * x)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]
      have hsin1 : Real.sin (Real.pi * (j : ℝ) * 1) = 0 := by
        rw [mul_one, mul_comm]
        exact Real.sin_nat_mul_pi j
      rw [hsin1, mul_zero, Real.sin_zero, zero_div, sub_self, Complex.ofReal_zero]
    rw [hcos, mul_zero, mul_zero]
  refine ⟨heig, hpt, hint_paper, by rw [hint_paper]; norm_num, norm_modeEigenLp .neumann 0,
    hint_c, hint_2c, hbj0, ?_⟩
  rw [hint_2c, hint_c]
  intro h2c
  apply hc
  linear_combination h2c

end Papers.arxiv_2606_21263
