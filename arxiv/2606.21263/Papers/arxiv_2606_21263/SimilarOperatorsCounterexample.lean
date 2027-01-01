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

public import Papers.arxiv_2606_21263.SimilarOperators

/-!
# Counterexample to Raw Ball-3 Contraction (`arxiv-2606.21263`, Section 4)

This module formalizes the concrete $2 \times 2$ admissible-triple counterexample showing that on
the radius-$3\|B\|$ ball $\mathcal{B}_3 = \{X : \|X - B\| \le 3\|B\|\}$ of Theorem 8,
the raw hypothesis $\gamma \|J\| \|B\| < 1/4$ (Eq. (4.2)) is
insufficient for $\Phi(X) = B\Gamma X - (\Gamma X) J X + B$ to be a contraction on $\mathcal{B}_3$:

* `CounterexampleH2` ($H_2 = \mathrm{EuclideanSpace}\ \mathbb{C}\ (\mathrm{Fin}\ 2)$),
  `counterexampleA2` ($A_2 = \mathrm{diag}(0, 1)$), `counterexampleJ2`, `counterexampleGamma2`
  ($\gamma = 1$, $\|J_2\| = 1$, $\|\Gamma_2\| \le 1$), and `counterexampleB2`
  ($B_2 = \mathrm{diag}(9/40, -9/40)$, $\|B_2\| = 9/40 < 1/4$).
* `isAdmissibleTriple_counterexampleA2` and `isGeneralAdmissibleTriple_counterexampleA2`:
  verification of all Definition 7 hypotheses on `(A₂, J₂, Γ₂)` with `γ = 1`.
* `phi_not_contraction_on_ball3_counterexample`: exhibits $X_1 \ne X_2 \in \mathcal{B}_3$ with
  $\|X_1 - X_2\| = 1/5$ and $\|\Phi(X_1) - \Phi(X_2)\| \ge \frac{11}{10}\|X_1 - X_2\|$.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Complex ContinuousLinearMap
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap Topology

section Counterexample

/-- Two-dimensional complex Hilbert space $H_2 = \mathbb{C}^2$ equipped with its standard
Euclidean inner product, used for the Section 4 counterexample on $\mathcal{B}_3$. -/
abbrev CounterexampleH2 : Type := EuclideanSpace ℂ (Fin 2)

theorem separableSpace_counterexampleH2 :
    TopologicalSpace.SeparableSpace CounterexampleH2 :=
  inferInstance

/-- Matrix-entry functional $X \mapsto (X e_j)_i$ on $B(H_2)$. -/
def counterexampleEntryCLM (i j : Fin 2) :
    (CounterexampleH2 →L[ℂ] CounterexampleH2) →L[ℂ] ℂ :=
  (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℂ CounterexampleH2 (EuclideanSpace.single j (1 : ℂ)))

theorem counterexampleEntryCLM_def (i j : Fin 2) :
    counterexampleEntryCLM i j = (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℂ CounterexampleH2 (EuclideanSpace.single j (1 : ℂ))) := by rfl

theorem counterexampleEntryCLM_apply (i j : Fin 2) (X : CounterexampleH2 →L[ℂ] CounterexampleH2) :
    counterexampleEntryCLM i j X = (X (EuclideanSpace.single j (1 : ℂ))).ofLp i := by rfl

/-- Explicit $2 \times 2$ matrix operator $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ on
$H_2 = \mathbb{C}^2$. -/
def counterexampleMat2 (a b c d : ℂ) : CounterexampleH2 →L[ℂ] CounterexampleH2 :=
  ContinuousLinearMap.smulRight
      (a • EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) +
        b • EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2))
      (EuclideanSpace.single 0 (1 : ℂ)) +
    ContinuousLinearMap.smulRight
      (c • EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) +
        d • EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2))
      (EuclideanSpace.single 1 (1 : ℂ))

theorem counterexampleMat2_def (a b c d : ℂ) :
    counterexampleMat2 a b c d =
      ContinuousLinearMap.smulRight
          (a • EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) +
            b • EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2))
          (EuclideanSpace.single 0 (1 : ℂ)) +
        ContinuousLinearMap.smulRight
          (c • EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) +
            d • EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2))
          (EuclideanSpace.single 1 (1 : ℂ)) := by rfl

@[simp] theorem counterexampleMat2_ofLp_zero (a b c d : ℂ) (v : CounterexampleH2) :
    (counterexampleMat2 a b c d v).ofLp 0 = a * v.ofLp 0 + b * v.ofLp 1 := by
  simp [counterexampleMat2_def, add_apply, PiLp.add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.smul_apply, PiLp.proj_apply, EuclideanSpace.single]

@[simp] theorem counterexampleMat2_ofLp_one (a b c d : ℂ) (v : CounterexampleH2) :
    (counterexampleMat2 a b c d v).ofLp 1 = c * v.ofLp 0 + d * v.ofLp 1 := by
  simp [counterexampleMat2_def, add_apply, PiLp.add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.smul_apply, PiLp.proj_apply, EuclideanSpace.single]

private lemma norm_ceSingle_eq_one (i : Fin 2) : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by
  rw [EuclideanSpace.single, PiLp.norm_single, norm_one]

private lemma counterexampleOp_apply_ofLp (X : CounterexampleH2 →L[ℂ] CounterexampleH2)
    (v : CounterexampleH2) (i : Fin 2) :
    (X v).ofLp i =
      counterexampleEntryCLM i 0 X * v.ofLp 0 + counterexampleEntryCLM i 1 X * v.ofLp 1 := by
  have hv : v = v.ofLp 0 • EuclideanSpace.single 0 (1 : ℂ) +
      v.ofLp 1 • EuclideanSpace.single 1 (1 : ℂ) := PiLp.ext fun k ↦ by
    fin_cases k <;> simp [EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    counterexampleEntryCLM_apply, counterexampleEntryCLM_apply]
  ring

private lemma norm_counterexampleEntryCLM_le (i j : Fin 2)
    (X : CounterexampleH2 →L[ℂ] CounterexampleH2) : ‖counterexampleEntryCLM i j X‖ ≤ ‖X‖ := by
  have hsq1 : ‖(X (EuclideanSpace.single j (1 : ℂ))).ofLp i‖ ^ 2 ≤
      ‖X (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> dsimp <;>
      linarith [sq_nonneg ‖(X (EuclideanSpace.single j (1 : ℂ))).ofLp 0‖,
        sq_nonneg ‖(X (EuclideanSpace.single j (1 : ℂ))).ofLp 1‖]
  exact ((counterexampleEntryCLM_apply i j X).symm ▸ le_of_sq_le_sq hsq1 (norm_nonneg _)).trans
    (by simpa [norm_ceSingle_eq_one j] using X.le_opNorm (EuclideanSpace.single j (1 : ℂ)))

private lemma counterexampleOp_norm_le {T : CounterexampleH2 →L[ℂ] CounterexampleH2} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ v : CounterexampleH2,
      ‖(T v).ofLp 0‖ ^ 2 + ‖(T v).ofLp 1‖ ^ 2 ≤ c ^ 2 * (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2)) :
    ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ le_of_sq_le_sq ?_
    (mul_nonneg hc (norm_nonneg v))
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  exact h v

private lemma counterexampleMat2_sub (a b c d a' b' c' d' : ℂ) :
    counterexampleMat2 a b c d - counterexampleMat2 a' b' c' d' =
      counterexampleMat2 (a - a') (b - b') (c - c') (d - d') :=
  ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun i ↦ by
    fin_cases i <;> simp [sub_apply, PiLp.sub_apply] <;> ring

private lemma counterexampleMat2_comp (a b c d a' b' c' d' : ℂ) :
    (counterexampleMat2 a b c d).comp (counterexampleMat2 a' b' c' d') =
      counterexampleMat2 (a * a' + b * c') (a * b' + b * d')
        (c * a' + d * c') (c * b' + d * d') :=
  ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun i ↦ by
    fin_cases i <;> simp [ContinuousLinearMap.comp_apply] <;> ring

private lemma counterexampleMat2_diag_norm_le {a d : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (ha : ‖a‖ ≤ r) (hd : ‖d‖ ≤ r) : ‖counterexampleMat2 a 0 0 d‖ ≤ r := by
  refine counterexampleOp_norm_le hr fun v ↦ ?_
  simp only [counterexampleMat2_ofLp_zero, counterexampleMat2_ofLp_one, zero_mul, add_zero,
    zero_add, norm_mul, mul_pow]
  have hasq := sq_le_sq' (by linarith [norm_nonneg a]) ha
  have hdsq := sq_le_sq' (by linarith [norm_nonneg d]) hd
  nlinarith [sq_nonneg ‖v.ofLp 0‖, sq_nonneg ‖v.ofLp 1‖]

private lemma counterexampleMat2_col0_norm_le {a c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hac : ‖a‖ ^ 2 + ‖c‖ ^ 2 ≤ r ^ 2) : ‖counterexampleMat2 a 0 c 0‖ ≤ r := by
  refine counterexampleOp_norm_le hr fun v ↦ ?_
  simp only [counterexampleMat2_ofLp_zero, counterexampleMat2_ofLp_one, zero_mul, add_zero,
    norm_mul, mul_pow]
  nlinarith [sq_nonneg ‖v.ofLp 0‖, sq_nonneg ‖v.ofLp 1‖]

private lemma norm_counterexampleMat2_col0_lower (c : ℂ) :
    ‖c‖ ≤ ‖counterexampleMat2 0 0 c 0‖ := by
  have h := (counterexampleMat2 (0 : ℂ) 0 c 0).le_opNorm (EuclideanSpace.single 0 (1 : ℂ))
  have heval : counterexampleMat2 (0 : ℂ) 0 c 0 (EuclideanSpace.single 0 (1 : ℂ)) =
      c • EuclideanSpace.single 1 (1 : ℂ) :=
    PiLp.ext fun i ↦ by fin_cases i <;> simp [EuclideanSpace.single, PiLp.smul_apply]
  rwa [heval, norm_smul, norm_ceSingle_eq_one, norm_ceSingle_eq_one, mul_one, mul_one] at h

/-- Unperturbed bounded self-adjoint diagonal operator $A_2 = \mathrm{diag}(0, 1)$ on $H_2$. -/
def counterexampleA2 : CounterexampleH2 →L[ℂ] CounterexampleH2 := counterexampleMat2 0 0 0 1

theorem counterexampleA2_def : counterexampleA2 = counterexampleMat2 0 0 0 1 := by rfl

/-- Diagonal projection $J_2(X) = \mathrm{diag}(X_{00}, X_{11})$ on $B(H_2)$. -/
def counterexampleJ2 :
    (CounterexampleH2 →L[ℂ] CounterexampleH2) →L[ℂ] (CounterexampleH2 →L[ℂ] CounterexampleH2) :=
  (counterexampleEntryCLM 0 0).smulRight
      ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℂ))) +
    (counterexampleEntryCLM 1 1).smulRight
      ((EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℂ)))

theorem counterexampleJ2_def :
    counterexampleJ2 =
      (counterexampleEntryCLM 0 0).smulRight
          ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℂ))) +
        (counterexampleEntryCLM 1 1).smulRight
          ((EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℂ))) := by rfl

@[simp] theorem counterexampleJ2_ofLp_zero (X : CounterexampleH2 →L[ℂ] CounterexampleH2)
    (v : CounterexampleH2) :
    (counterexampleJ2 X v).ofLp 0 = counterexampleEntryCLM 0 0 X * v.ofLp 0 := by
  simp [counterexampleJ2_def, add_apply, PiLp.add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.smul_apply, PiLp.proj_apply, EuclideanSpace.single]

@[simp] theorem counterexampleJ2_ofLp_one (X : CounterexampleH2 →L[ℂ] CounterexampleH2)
    (v : CounterexampleH2) :
    (counterexampleJ2 X v).ofLp 1 = counterexampleEntryCLM 1 1 X * v.ofLp 1 := by
  simp [counterexampleJ2_def, add_apply, PiLp.add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.smul_apply, PiLp.proj_apply, EuclideanSpace.single]

/-- Friedrichs off-diagonal transformer
$\Gamma_2(X) = \begin{pmatrix} 0 & -X_{01} \\ X_{10} & 0 \end{pmatrix}$
solving $A_2 (\Gamma_2 X) - (\Gamma_2 X) A_2 = X - J_2 X$ on $B(H_2)$. -/
def counterexampleGamma2 :
    (CounterexampleH2 →L[ℂ] CounterexampleH2) →L[ℂ] (CounterexampleH2 →L[ℂ] CounterexampleH2) :=
  (counterexampleEntryCLM 1 0).smulRight
      ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℂ))) -
    (counterexampleEntryCLM 0 1).smulRight
      ((EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℂ)))

theorem counterexampleGamma2_def :
    counterexampleGamma2 =
      (counterexampleEntryCLM 1 0).smulRight
          ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℂ))) -
        (counterexampleEntryCLM 0 1).smulRight
          ((EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℂ))) := by rfl

@[simp] theorem counterexampleGamma2_ofLp_zero (X : CounterexampleH2 →L[ℂ] CounterexampleH2)
    (v : CounterexampleH2) :
    (counterexampleGamma2 X v).ofLp 0 = -(counterexampleEntryCLM 0 1 X * v.ofLp 1) := by
  simp [counterexampleGamma2_def, sub_apply, PiLp.sub_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.smul_apply, PiLp.proj_apply, EuclideanSpace.single]

@[simp] theorem counterexampleGamma2_ofLp_one (X : CounterexampleH2 →L[ℂ] CounterexampleH2)
    (v : CounterexampleH2) :
    (counterexampleGamma2 X v).ofLp 1 = counterexampleEntryCLM 1 0 X * v.ofLp 0 := by
  simp [counterexampleGamma2_def, sub_apply, PiLp.sub_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.smul_apply, PiLp.proj_apply, EuclideanSpace.single]

/-- Perturbation operator $B_2 = \mathrm{diag}(9/40, -9/40)$ on $H_2$, with norm $9/40 < 1/4$. -/
def counterexampleB2 : CounterexampleH2 →L[ℂ] CounterexampleH2 :=
  counterexampleMat2 (9 / 40) 0 0 (-(9 / 40))

theorem counterexampleB2_def :
    counterexampleB2 = counterexampleMat2 (9 / 40) 0 0 (-(9 / 40)) := by rfl

/-- First test operator $X_1 = \begin{pmatrix} 35/40 & 0 \\ 4/40 & -9/40 \end{pmatrix}$ in
$\mathcal{B}_3 = \mathrm{closedBall}(B_2, 3\|B_2\|)$. -/
def counterexampleX1 : CounterexampleH2 →L[ℂ] CounterexampleH2 :=
  counterexampleMat2 (35 / 40) 0 (4 / 40) (-(9 / 40))

theorem counterexampleX1_def :
    counterexampleX1 = counterexampleMat2 (35 / 40) 0 (4 / 40) (-(9 / 40)) := by rfl

/-- Second test operator $X_2 = \begin{pmatrix} 35/40 & 0 \\ -4/40 & -9/40 \end{pmatrix}$ in
$\mathcal{B}_3 = \mathrm{closedBall}(B_2, 3\|B_2\|)$. -/
def counterexampleX2 : CounterexampleH2 →L[ℂ] CounterexampleH2 :=
  counterexampleMat2 (35 / 40) 0 (-(4 / 40)) (-(9 / 40))

theorem counterexampleX2_def :
    counterexampleX2 = counterexampleMat2 (35 / 40) 0 (-(4 / 40)) (-(9 / 40)) := by rfl

private lemma counterexampleJ2_mat2 (a b c d : ℂ) :
    counterexampleJ2 (counterexampleMat2 a b c d) = counterexampleMat2 a 0 0 d :=
  ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun i ↦ by
    fin_cases i <;> simp [counterexampleEntryCLM_apply, EuclideanSpace.single]

private lemma counterexampleGamma2_mat2 (a b c d : ℂ) :
    counterexampleGamma2 (counterexampleMat2 a b c d) = counterexampleMat2 0 (-b) c 0 :=
  ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun i ↦ by
    fin_cases i <;> simp [counterexampleEntryCLM_apply, EuclideanSpace.single]

private lemma counterexampleA2_toPMap_mem (v : CounterexampleH2) :
    v ∈ (counterexampleA2.toLinearMap.toPMap ⊤).domain := by
  rw [LinearMap.toPMap_domain]; exact Submodule.mem_top

private lemma counterexampleA2_toPMap_apply
    (x : (counterexampleA2.toLinearMap.toPMap ⊤).domain) :
    (counterexampleA2.toLinearMap.toPMap ⊤) x = counterexampleA2 (x : CounterexampleH2) := rfl

theorem counterexampleA2_symmetric (x y : CounterexampleH2) :
    ⟪counterexampleA2 x, y⟫_ℂ = ⟪x, counterexampleA2 y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [counterexampleA2_def]

theorem isSelfAdjoint_counterexampleA2_toPMap :
    IsSelfAdjoint (counterexampleA2.toLinearMap.toPMap ⊤) :=
  LinearPMap.isSelfAdjoint_toPMap_top
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr counterexampleA2_symmetric)

theorem isClosed_counterexampleA2_toPMap : (counterexampleA2.toLinearMap.toPMap ⊤).IsClosed := by
  have hgr : ((counterexampleA2.toLinearMap.toPMap ⊤).graph :
      Set (CounterexampleH2 × CounterexampleH2)) = {p | p.2 = counterexampleA2 p.1} := by
    ext p; simp [LinearPMap.mem_graph_iff, LinearMap.toPMap_domain, eq_comm]
  change IsClosed ((counterexampleA2.toLinearMap.toPMap ⊤).graph :
    Set (CounterexampleH2 × CounterexampleH2))
  rw [hgr]; exact isClosed_eq continuous_snd (counterexampleA2.continuous.comp continuous_fst)

theorem dense_domain_counterexampleA2_toPMap :
    Dense ((counterexampleA2.toLinearMap.toPMap ⊤).domain : Set CounterexampleH2) := by
  rw [LinearMap.toPMap_domain]; simp [dense_univ]

private lemma isResolventAt_counterexampleA2_of_ne {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (counterexampleA2.toLinearMap.toPMap ⊤).IsResolventAt lam
      (counterexampleMat2 lam⁻¹ 0 0 (lam - 1)⁻¹) := by
  have h1_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  refine ⟨fun _ ↦ counterexampleA2_toPMap_mem _, fun y ↦ PiLp.ext fun i ↦ ?_,
    fun x ↦ PiLp.ext fun i ↦ ?_⟩
  · rw [PiLp.sub_apply, PiLp.smul_apply, counterexampleA2_toPMap_apply]
    fin_cases i <;> dsimp
    · simp [counterexampleA2_def, h0]
    · simp only [counterexampleA2_def, counterexampleMat2_ofLp_one, zero_mul, zero_add, one_mul]
      calc lam * ((lam - 1)⁻¹ * y.ofLp 1) - (lam - 1)⁻¹ * y.ofLp 1
          = ((lam - 1) * (lam - 1)⁻¹) * y.ofLp 1 := by ring
        _ = y.ofLp 1 := by rw [mul_inv_cancel₀ h1_sub, one_mul]
  · rw [counterexampleA2_toPMap_apply]
    fin_cases i <;> dsimp
    · simp [counterexampleA2_def, PiLp.sub_apply, h0]
    · simp only [counterexampleA2_def, counterexampleMat2_ofLp_one, zero_mul, zero_add,
        one_mul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc (lam - 1)⁻¹ * (lam * (x : CounterexampleH2).ofLp 1 - (x : CounterexampleH2).ofLp 1)
          = ((lam - 1)⁻¹ * (lam - 1)) * (x : CounterexampleH2).ofLp 1 := by ring
        _ = (x : CounterexampleH2).ofLp 1 := by rw [inv_mul_cancel₀ h1_sub, one_mul]

private lemma counterexampleA2_single_eigen (i : Fin 2) :
    (counterexampleA2.toLinearMap.toPMap ⊤)
        ⟨EuclideanSpace.single i (1 : ℂ), counterexampleA2_toPMap_mem _⟩ =
      (if i = 0 then (0 : ℂ) else 1) • EuclideanSpace.single i (1 : ℂ) := by
  rw [counterexampleA2_toPMap_apply]
  fin_cases i <;> refine PiLp.ext fun k ↦ ?_ <;>
    fin_cases k <;> simp [counterexampleA2_def, EuclideanSpace.single]

theorem pointSpectrum_counterexampleA2_toPMap :
    (counterexampleA2.toLinearMap.toPMap ⊤).pointSpectrum = {(0 : ℂ), 1} := by
  ext z; rw [LinearPMap.mem_pointSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx0, hAx⟩
    have hx0' : (x : CounterexampleH2).ofLp 0 ≠ 0 ∨ (x : CounterexampleH2).ofLp 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hx0 (PiLp.ext fun i ↦ by fin_cases i <;> simp [hboth])
    have hc0 := congrArg (fun v : CounterexampleH2 ↦ v.ofLp 0) hAx
    have hc1 := congrArg (fun v : CounterexampleH2 ↦ v.ofLp 1) hAx
    rw [counterexampleA2_toPMap_apply, counterexampleA2_def] at hc0 hc1
    simp only [counterexampleMat2_ofLp_zero, counterexampleMat2_ofLp_one, zero_mul, add_zero,
      zero_add, one_mul, PiLp.smul_apply, smul_eq_mul] at hc0 hc1
    rcases hx0' with h0 | h1
    · exact Or.inl (eq_zero_of_ne_zero_of_mul_right_eq_zero h0 hc0.symm)
    · exact Or.inr (sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_right_eq_zero h1
        (by linear_combination -hc1)))
  · rintro (rfl | rfl)
    · exact ⟨⟨EuclideanSpace.single 0 (1 : ℂ), counterexampleA2_toPMap_mem _⟩, fun h ↦ by
        simpa [EuclideanSpace.single] using congrArg (fun v : CounterexampleH2 ↦ v.ofLp 0) h,
        by simpa using counterexampleA2_single_eigen 0⟩
    · exact ⟨⟨EuclideanSpace.single 1 (1 : ℂ), counterexampleA2_toPMap_mem _⟩, fun h ↦ by
        simpa [EuclideanSpace.single] using congrArg (fun v : CounterexampleH2 ↦ v.ofLp 1) h,
        by simpa using counterexampleA2_single_eigen 1⟩

theorem spectrum_counterexampleA2_toPMap :
    (counterexampleA2.toLinearMap.toPMap ⊤).spectrum = {(0 : ℂ), 1} := by
  ext z; rw [LinearPMap.mem_spectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz; by_contra hne; push Not at hne
    exact hz (isResolventAt_counterexampleA2_of_ne hne.1 hne.2).mem_resolventSet
  · intro hz hres
    have hpt : z ∈ (counterexampleA2.toLinearMap.toPMap ⊤).pointSpectrum := by
      rw [pointSpectrum_counterexampleA2_toPMap]; exact hz
    rcases (LinearPMap.mem_pointSpectrum_iff _).mp hpt with ⟨x, hx0, hAx⟩
    exact hx0 (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hres x hAx))

theorem counterexampleA2_eigenvector_simple (μ : ℂ) {u v : CounterexampleH2}
    (hu : counterexampleA2 u = μ • u) (hv : counterexampleA2 v = μ • v) (hu0 : u ≠ 0) :
    ∃ c : ℂ, v = c • u := by
  have hu_coord : u.ofLp 0 ≠ 0 ∨ u.ofLp 1 ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hu0 (PiLp.ext fun i ↦ by fin_cases i <;> simp [hboth])
  have hu0_eq := congrArg (fun w : CounterexampleH2 ↦ w.ofLp 0) hu
  have hu1_eq := congrArg (fun w : CounterexampleH2 ↦ w.ofLp 1) hu
  have hv0_eq := congrArg (fun w : CounterexampleH2 ↦ w.ofLp 0) hv
  have hv1_eq := congrArg (fun w : CounterexampleH2 ↦ w.ofLp 1) hv
  simp only [counterexampleA2_def, counterexampleMat2_ofLp_zero, counterexampleMat2_ofLp_one,
    zero_mul, add_zero, zero_add, one_mul, PiLp.smul_apply,
    smul_eq_mul] at hu0_eq hu1_eq hv0_eq hv1_eq
  rcases hu_coord with h0 | h1
  · have hμ0 : μ = 0 := eq_zero_of_ne_zero_of_mul_right_eq_zero h0 hu0_eq.symm
    subst hμ0; refine ⟨v.ofLp 0 / u.ofLp 0, PiLp.ext fun i ↦ ?_⟩
    fin_cases i <;> simp [PiLp.smul_apply, div_mul_cancel₀ _ h0, by simpa using hu1_eq,
      by simpa using hv1_eq]
  · have hμ1 : μ = 1 :=
      sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_right_eq_zero h1 (by linear_combination -hu1_eq))
    subst hμ1; refine ⟨v.ofLp 1 / u.ofLp 1, PiLp.ext fun i ↦ ?_⟩
    fin_cases i <;> simp [PiLp.smul_apply, div_mul_cancel₀ _ h1, by simpa using hu0_eq.symm,
      by simpa using hv0_eq.symm]

theorem norm_counterexampleJ2_apply_le (X : CounterexampleH2 →L[ℂ] CounterexampleH2) :
    ‖counterexampleJ2 X‖ ≤ ‖X‖ := by
  refine counterexampleOp_norm_le (norm_nonneg X) fun v ↦ ?_
  rw [counterexampleJ2_ofLp_zero, counterexampleJ2_ofLp_one, norm_mul, norm_mul, mul_pow, mul_pow]
  have h00 := sq_le_sq' (by linarith [norm_nonneg (counterexampleEntryCLM 0 0 X), norm_nonneg X])
    (norm_counterexampleEntryCLM_le 0 0 X)
  have h11 := sq_le_sq' (by linarith [norm_nonneg (counterexampleEntryCLM 1 1 X), norm_nonneg X])
    (norm_counterexampleEntryCLM_le 1 1 X)
  nlinarith [sq_nonneg ‖v.ofLp 0‖, sq_nonneg ‖v.ofLp 1‖]

theorem norm_counterexampleJ2 : ‖counterexampleJ2‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦
    (norm_counterexampleJ2_apply_le X).trans (by rw [one_mul])) ?_
  have hid_J : counterexampleJ2 (1 : CounterexampleH2 →L[ℂ] CounterexampleH2) = 1 :=
    ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun i ↦ by
      fin_cases i <;> simp [counterexampleEntryCLM_apply, EuclideanSpace.single]
  have hid_norm : ‖(1 : CounterexampleH2 →L[ℂ] CounterexampleH2)‖ = 1 := by
    refine le_antisymm ContinuousLinearMap.norm_id_le ?_
    have h := (1 : CounterexampleH2 →L[ℂ] CounterexampleH2).le_opNorm
      (EuclideanSpace.single 0 (1 : ℂ))
    rwa [one_apply_eq_self, norm_ceSingle_eq_one, mul_one] at h
  have hle := counterexampleJ2.le_opNorm (1 : CounterexampleH2 →L[ℂ] CounterexampleH2)
  rwa [hid_J, hid_norm, mul_one] at hle

theorem norm_counterexampleGamma2_apply_le (X : CounterexampleH2 →L[ℂ] CounterexampleH2) :
    ‖counterexampleGamma2 X‖ ≤ ‖X‖ := by
  refine counterexampleOp_norm_le (norm_nonneg X) fun v ↦ ?_
  rw [counterexampleGamma2_ofLp_zero, counterexampleGamma2_ofLp_one, norm_neg, norm_mul, norm_mul,
    mul_pow, mul_pow]
  have h01 := sq_le_sq' (by linarith [norm_nonneg (counterexampleEntryCLM 0 1 X), norm_nonneg X])
    (norm_counterexampleEntryCLM_le 0 1 X)
  have h10 := sq_le_sq' (by linarith [norm_nonneg (counterexampleEntryCLM 1 0 X), norm_nonneg X])
    (norm_counterexampleEntryCLM_le 1 0 X)
  nlinarith [sq_nonneg ‖v.ofLp 0‖, sq_nonneg ‖v.ofLp 1‖]

theorem norm_counterexampleGamma2_le : ‖counterexampleGamma2‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦
    (norm_counterexampleGamma2_apply_le X).trans (by rw [one_mul])

theorem norm_counterexampleB2 : ‖counterexampleB2‖ = 9 / 40 := by
  refine le_antisymm (counterexampleB2_def ▸
    counterexampleMat2_diag_norm_le (by norm_num) (by norm_num) (by norm_num)) ?_
  have h := counterexampleB2.le_opNorm (EuclideanSpace.single 0 (1 : ℂ))
  have heval : counterexampleB2 (EuclideanSpace.single 0 (1 : ℂ)) =
      (9 / 40 : ℂ) • EuclideanSpace.single 0 (1 : ℂ) := PiLp.ext fun i ↦ by
    fin_cases i <;> simp [counterexampleB2_def, EuclideanSpace.single, PiLp.smul_apply]
  rw [heval, norm_smul, norm_ceSingle_eq_one, mul_one, mul_one] at h
  simpa [show ‖(9 / 40 : ℂ)‖ = 9 / 40 by norm_num] using h

theorem counterexampleA2_comm_gamma2 (X : CounterexampleH2 →L[ℂ] CounterexampleH2) :
    counterexampleA2.comp (counterexampleGamma2 X) -
      (counterexampleGamma2 X).comp counterexampleA2 = X - counterexampleJ2 X :=
  ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ by
    fin_cases i <;> simp [counterexampleA2_def, counterexampleOp_apply_ofLp X v]

theorem counterexampleGamma2_unique {X Y : CounterexampleH2 →L[ℂ] CounterexampleH2}
    (hcomm : counterexampleA2.comp Y - Y.comp counterexampleA2 = X - counterexampleJ2 X)
    (hJY : counterexampleJ2 Y = 0) :
    Y = counterexampleGamma2 X := by
  have hY00 : counterexampleEntryCLM 0 0 Y = 0 := by
    simpa [EuclideanSpace.single] using congrArg (fun T : CounterexampleH2 →L[ℂ] CounterexampleH2 ↦
      (T (EuclideanSpace.single 0 (1 : ℂ))).ofLp 0) hJY
  have hY11 : counterexampleEntryCLM 1 1 Y = 0 := by
    simpa [EuclideanSpace.single] using congrArg (fun T : CounterexampleH2 →L[ℂ] CounterexampleH2 ↦
      (T (EuclideanSpace.single 1 (1 : ℂ))).ofLp 1) hJY
  have hY10 : counterexampleEntryCLM 1 0 Y = counterexampleEntryCLM 1 0 X := by
    have h := congrArg (fun T : CounterexampleH2 →L[ℂ] CounterexampleH2 ↦
      (T (EuclideanSpace.single 0 (1 : ℂ))).ofLp 1) hcomm
    have hA0 : counterexampleA2 (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 0 :=
      PiLp.ext fun i ↦ by fin_cases i <;> simp [counterexampleA2_def, EuclideanSpace.single]
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hA0, map_zero,
      sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.zero_apply, sub_zero] at h
    simp only [counterexampleA2_def, counterexampleMat2_ofLp_one, zero_mul, zero_add, one_mul,
      counterexampleOp_apply_ofLp X _ 1, counterexampleJ2_ofLp_one] at h
    simpa [counterexampleEntryCLM_apply, EuclideanSpace.single] using h
  have hY01 : counterexampleEntryCLM 0 1 Y = -(counterexampleEntryCLM 0 1 X) := by
    have h := congrArg (fun T : CounterexampleH2 →L[ℂ] CounterexampleH2 ↦
      (T (EuclideanSpace.single 1 (1 : ℂ))).ofLp 0) hcomm
    have hA1 : counterexampleA2 (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
        EuclideanSpace.single 1 (1 : ℂ) :=
      PiLp.ext fun i ↦ by fin_cases i <;> simp [counterexampleA2_def, EuclideanSpace.single]
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hA1,
      sub_apply, PiLp.sub_apply, PiLp.sub_apply] at h
    simp only [counterexampleA2_def, counterexampleMat2_ofLp_zero, zero_mul, add_zero, zero_sub,
      counterexampleOp_apply_ofLp X _ 0, counterexampleJ2_ofLp_zero] at h
    have hneg : -counterexampleEntryCLM 0 1 Y = counterexampleEntryCLM 0 1 X := by
      simpa [counterexampleEntryCLM_apply, EuclideanSpace.single] using h
    linear_combination -hneg
  refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  fin_cases i <;> dsimp
  · rw [counterexampleOp_apply_ofLp Y v 0, counterexampleGamma2_ofLp_zero, hY00, hY01]; ring
  · rw [counterexampleOp_apply_ofLp Y v 1, counterexampleGamma2_ofLp_one, hY10, hY11]; ring

theorem counterexampleA2_resolvent_decay (X : CounterexampleH2 →L[ℂ] CounterexampleH2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam ∈ (counterexampleA2.toLinearMap.toPMap ⊤).resolventSet,
      ‖X.comp ((counterexampleA2.toLinearMap.toPMap ⊤).resolvent lam)‖ < δ := by
  set R : ℝ := (‖X‖ + 1) / δ
  have hR : 0 < R := div_pos (by positivity) hδ
  set lam : ℂ := -((R : ℝ) : ℂ)
  have h0 : lam ≠ 0 := by simp [lam, hR.ne']
  have h1 : lam ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [lam] at hre; linarith
  have hres := isResolventAt_counterexampleA2_of_ne h0 h1
  refine ⟨lam, hres.mem_resolventSet, ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hres]
  have hRop_norm : ‖counterexampleMat2 lam⁻¹ 0 0 (lam - 1)⁻¹‖ ≤ 1 / R := by
    refine counterexampleMat2_diag_norm_le (by positivity)
      (by simp [lam, div_eq_mul_inv, abs_of_pos hR]) ?_
    have heq : lam - 1 = -(((R + 1 : ℝ) : ℂ)) := by simp [lam, Complex.ofReal_add]; ring
    rw [norm_inv, heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith), one_div]
    exact inv_anti₀ hR (by linarith)
  refine ((ContinuousLinearMap.opNorm_comp_le X _).trans
    (mul_le_mul_of_nonneg_left hRop_norm (norm_nonneg X))).trans_lt ?_
  rw [show ‖X‖ * (1 / R) = (‖X‖ / (‖X‖ + 1)) * δ by simp [R, div_eq_mul_inv]; ring]
  exact mul_lt_of_lt_one_left hδ ((div_lt_one (by positivity)).mpr (by linarith))

theorem isAdmissibleTriple_counterexampleA2 :
    IsAdmissibleTriple (counterexampleA2.toLinearMap.toPMap ⊤)
      counterexampleJ2 counterexampleGamma2 1 := by
  have hJ2 : counterexampleJ2.comp counterexampleJ2 = counterexampleJ2 :=
    ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun i ↦ by
      fin_cases i <;> simp [counterexampleEntryCLM_apply, EuclideanSpace.single]
  rw [isAdmissibleTriple_def]
  refine ⟨⟨isClosed_counterexampleA2_toPMap, dense_domain_counterexampleA2_toPMap⟩,
    ⟨zero_lt_one, norm_counterexampleGamma2_le⟩,
    ⟨hJ2, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun i ↦ by
      fin_cases i <;> simp [counterexampleEntryCLM_apply, EuclideanSpace.single]⟩,
    fun X x ↦ ⟨counterexampleA2_toPMap_mem _, ?_⟩,
    fun _ _ hcomm hJY ↦ ?_,
    fun X _ hδ ↦ counterexampleA2_resolvent_decay X hδ⟩
  · rw [counterexampleA2_toPMap_apply, counterexampleA2_toPMap_apply]
    exact congrArg (fun T : CounterexampleH2 →L[ℂ] CounterexampleH2 ↦ T (x : CounterexampleH2))
      (counterexampleA2_comm_gamma2 X)
  · refine counterexampleGamma2_unique (ContinuousLinearMap.ext fun v ↦ ?_) hJY
    obtain ⟨_, hv⟩ := hcomm ⟨v, counterexampleA2_toPMap_mem v⟩
    simpa [counterexampleA2_toPMap_apply] using hv

theorem isGeneralAdmissibleTriple_counterexampleA2 :
    IsGeneralAdmissibleTriple (counterexampleA2.toLinearMap.toPMap ⊤)
      (boundedEmbed (counterexampleA2.toLinearMap.toPMap ⊤))
      counterexampleJ2 counterexampleGamma2 1 :=
  isAdmissibleTriple_counterexampleA2.toGeneral

/-- Counterexample (`phi_not_contraction_on_ball3_counterexample`) to the raw contraction
hypothesis $\gamma \|J\| \|B\| < 1/4$ on $\mathcal{B}_3 = \{X : \|X - B\| \le 3\|B\|\}$ in
Theorem 8 (Eq. (4.2), lines 556–573): on $H_2 = \mathbb{C}^2$ with
$A_2 = \mathrm{diag}(0, 1)$, $J_2$, $\Gamma_2$ ($\gamma = 1$, $\|J_2\| = 1$, $\|\Gamma_2\| \le 1$),
and $B_2 = \mathrm{diag}(9/40, -9/40)$ ($\|B_2\| = 9/40$, $1 \cdot \|J_2\| \|B_2\| < 1/4$), every
hypothesis of Definitions 5 and 7 holds, yet $X_1, X_2 \in \mathrm{closedBall}(B_2, 3\|B_2\|)$ with
$\|X_1 - X_2\| = 1/5$ satisfy $\|\Phi(X_1) - \Phi(X_2)\| \ge \frac{11}{10}\|X_1 - X_2\|$. -/
theorem phi_not_contraction_on_ball3_counterexample :
    TopologicalSpace.SeparableSpace CounterexampleH2 ∧
      (counterexampleA2.toLinearMap.toPMap ⊤).IsClosed ∧
      Dense ((counterexampleA2.toLinearMap.toPMap ⊤).domain : Set CounterexampleH2) ∧
      (∀ x y : CounterexampleH2, ⟪counterexampleA2 x, y⟫_ℂ = ⟪x, counterexampleA2 y⟫_ℂ) ∧
      IsSelfAdjoint (counterexampleA2.toLinearMap.toPMap ⊤) ∧
      (counterexampleA2.toLinearMap.toPMap ⊤).spectrum = {(0 : ℂ), 1} ∧
      (counterexampleA2.toLinearMap.toPMap ⊤).pointSpectrum = {(0 : ℂ), 1} ∧
      (∀ μ : ℂ, ∀ u v : CounterexampleH2,
        counterexampleA2 u = μ • u → counterexampleA2 v = μ • v → u ≠ 0 → ∃ c : ℂ, v = c • u) ∧
      (∀ X : CounterexampleH2 →L[ℂ] CounterexampleH2,
        IsSubordinateTo (counterexampleA2.toLinearMap.toPMap ⊤) (X.toLinearMap.toPMap ⊤) ∧
          subordinateNorm (counterexampleA2.toLinearMap.toPMap ⊤) (X.toLinearMap.toPMap ⊤) ≤
            ‖X‖) ∧
      ‖counterexampleJ2‖ = 1 ∧ ‖counterexampleGamma2‖ ≤ 1 ∧ ‖counterexampleB2‖ = 9 / 40 ∧
      1 * ‖counterexampleJ2‖ * ‖counterexampleB2‖ < 1 / 4 ∧
      IsAdmissibleTriple (counterexampleA2.toLinearMap.toPMap ⊤)
        counterexampleJ2 counterexampleGamma2 1 ∧
      IsGeneralAdmissibleTriple (counterexampleA2.toLinearMap.toPMap ⊤)
        (boundedEmbed (counterexampleA2.toLinearMap.toPMap ⊤))
        counterexampleJ2 counterexampleGamma2 1 ∧
      (∀ X Y : CounterexampleH2 →L[ℂ] CounterexampleH2,
        ‖X.comp (counterexampleGamma2 Y)‖ ≤ 1 * ‖X‖ * ‖Y‖ ∧
          ‖(counterexampleGamma2 X).comp Y‖ ≤ 1 * ‖X‖ * ‖Y‖) ∧
      (∀ X Y : CounterexampleH2 →L[ℂ] CounterexampleH2,
        counterexampleA2.comp Y - Y.comp counterexampleA2 = X - counterexampleJ2 X →
          counterexampleJ2 Y = 0 → Y = counterexampleGamma2 X) ∧
      (∀ X : CounterexampleH2 →L[ℂ] CounterexampleH2, ∀ δ : ℝ, 0 < δ →
        ∃ lam ∈ (counterexampleA2.toLinearMap.toPMap ⊤).resolventSet,
          ‖X.comp ((counterexampleA2.toLinearMap.toPMap ⊤).resolvent lam)‖ < δ) ∧
      ∃ X₁ X₂ : CounterexampleH2 →L[ℂ] CounterexampleH2,
        X₁ ∈ Metric.closedBall counterexampleB2 (3 * ‖counterexampleB2‖) ∧
        X₂ ∈ Metric.closedBall counterexampleB2 (3 * ‖counterexampleB2‖) ∧ X₁ ≠ X₂ ∧
        (11 / 10 : ℝ) * ‖X₁ - X₂‖ ≤
          ‖similarityPhiMap counterexampleB2 counterexampleJ2 counterexampleGamma2 X₁ -
            similarityPhiMap counterexampleB2 counterexampleJ2 counterexampleGamma2 X₂‖ := by
  have hmain : 1 * ‖counterexampleJ2‖ * ‖counterexampleB2‖ < 1 / 4 := by
    rw [norm_counterexampleJ2, norm_counterexampleB2]; norm_num
  have hprod : ∀ X Y : CounterexampleH2 →L[ℂ] CounterexampleH2,
      ‖X.comp (counterexampleGamma2 Y)‖ ≤ 1 * ‖X‖ * ‖Y‖ ∧
        ‖(counterexampleGamma2 X).comp Y‖ ≤ 1 * ‖X‖ * ‖Y‖ := fun X Y ↦
    ⟨(ContinuousLinearMap.opNorm_comp_le X (counterexampleGamma2 Y)).trans
      (by simpa [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left (norm_counterexampleGamma2_apply_le Y) (norm_nonneg X)),
     (ContinuousLinearMap.opNorm_comp_le (counterexampleGamma2 X) Y).trans
      (by simpa [one_mul] using
        mul_le_mul_of_nonneg_right (norm_counterexampleGamma2_apply_le X) (norm_nonneg Y))⟩
  refine ⟨separableSpace_counterexampleH2, isClosed_counterexampleA2_toPMap,
    dense_domain_counterexampleA2_toPMap, counterexampleA2_symmetric,
    isSelfAdjoint_counterexampleA2_toPMap, spectrum_counterexampleA2_toPMap,
    pointSpectrum_counterexampleA2_toPMap, fun μ _ _ hu hv hu0 ↦
      counterexampleA2_eigenvector_simple μ hu hv hu0,
    fun X ↦ ⟨isSubordinateTo_toPMap_top _ X, subordinateNorm_toPMap_top_le _ X⟩,
    norm_counterexampleJ2, norm_counterexampleGamma2_le, norm_counterexampleB2, hmain,
    isAdmissibleTriple_counterexampleA2, isGeneralAdmissibleTriple_counterexampleA2,
    hprod, fun _ _ hcomm hJY ↦ counterexampleGamma2_unique hcomm hJY,
    fun X _ hδ ↦ counterexampleA2_resolvent_decay X hδ, counterexampleX1, counterexampleX2, ?_⟩
  have hmem_col0 : ∀ c : ℂ, ‖c‖ ≤ 4 / 40 →
      counterexampleMat2 (35 / 40) 0 c (-(9 / 40)) ∈
        Metric.closedBall counterexampleB2 (3 * ‖counterexampleB2‖) := by
    intro c hc
    rw [Metric.mem_closedBall, dist_eq_norm, norm_counterexampleB2, counterexampleB2_def,
      counterexampleMat2_sub, show counterexampleMat2 (35 / 40 - 9 / 40) (0 - 0) (c - 0)
        (-(9 / 40) - -(9 / 40)) = counterexampleMat2 (26 / 40) 0 c 0 by simp; ring_nf]
    refine counterexampleMat2_col0_norm_le (by norm_num) ?_
    have hcsq : ‖c‖ ^ 2 ≤ (4 / 40) ^ 2 := sq_le_sq' (by linarith [norm_nonneg c]) hc
    rw [show ‖(26 / 40 : ℂ)‖ = 26 / 40 by norm_num]; nlinarith
  have hX1_mem := counterexampleX1_def ▸ hmem_col0 (4 / 40) (by norm_num)
  have hX2_mem := counterexampleX2_def ▸ hmem_col0 (-(4 / 40)) (by norm_num)
  have hdiff_norm : ‖counterexampleX1 - counterexampleX2‖ = 1 / 5 := by
    rw [show counterexampleX1 - counterexampleX2 = counterexampleMat2 0 0 (1 / 5) 0 by
      rw [counterexampleX1_def, counterexampleX2_def, counterexampleMat2_sub]; norm_num]
    exact le_antisymm (counterexampleMat2_col0_norm_le (by norm_num) (by norm_num))
      (by simpa using norm_counterexampleMat2_col0_lower (1 / 5 : ℂ))
  have hX12_ne : counterexampleX1 ≠ counterexampleX2 := fun h ↦ by
    rw [h, sub_self, norm_zero] at hdiff_norm; norm_num at hdiff_norm
  have hphi_sub :
      similarityPhiMap counterexampleB2 counterexampleJ2 counterexampleGamma2 counterexampleX1 -
        similarityPhiMap counterexampleB2 counterexampleJ2 counterexampleGamma2 counterexampleX2 =
        counterexampleMat2 0 0 (-(11 / 50)) 0 := by
    rw [similarityPhiMap_def, similarityPhiMap_def, counterexampleB2_def, counterexampleX1_def,
      counterexampleX2_def, counterexampleJ2_mat2, counterexampleJ2_mat2,
      counterexampleGamma2_mat2, counterexampleGamma2_mat2, counterexampleMat2_comp,
      counterexampleMat2_comp, counterexampleMat2_comp, counterexampleMat2_comp,
      counterexampleMat2_sub]
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp; ring
  have hphi_ge : (11 / 50 : ℝ) ≤
      ‖similarityPhiMap counterexampleB2 counterexampleJ2 counterexampleGamma2 counterexampleX1 -
        similarityPhiMap counterexampleB2 counterexampleJ2 counterexampleGamma2
          counterexampleX2‖ := by
    rw [hphi_sub]; simpa using norm_counterexampleMat2_col0_lower (-(11 / 50 : ℂ))
  refine ⟨hX1_mem, hX2_mem, hX12_ne, ?_⟩
  rw [hdiff_norm]; linarith

end Counterexample

end Papers.arxiv_2606_21263
