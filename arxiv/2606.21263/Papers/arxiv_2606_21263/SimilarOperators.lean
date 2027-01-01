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

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2606_21263.Operators

/-!
# Method of Similar Operators for Unbounded Operators (`arxiv-2606.21263`, Section 4)

This module formalizes Section 4 (*"Basic facts about the method of similar
operators"*) of Dmitry M. Polyakov, *"Spectral asymptotics for two-term even-order differential
operators with homogeneous delay"* (`arXiv:2606.21263v1`):

* $A$-subordinate operators $\mathfrak{L}_A(H)$ (`IsSubordinateTo`) and the $A$-graph subordinate
  norm $\|B\|_A = \inf\{C \ge 0 : \|B x\| \le C(\|x\| + \|A x\|)\}$ (`subordinateNorm`), together
  with the embedding `boundedEmbed` of bounded operators $B \in B(H)$ and perturbed operators
  `subLinearMapPMap` and `subBoundedLinearPMap`.
* Similar unbounded linear operators (Definition 5: `AreSimilarLinearPMaps`,
  `IsSimilarLinearPMap`) and invariance of the resolvent set, spectrum, point spectrum, and
  continuous spectrum under similarity transforms (Lemma 6).
* General Banach-subspace admissible triples $(A, \mathfrak{U}, J, \Gamma)$ (Definition 7
  and Eq. (4.1): `IsGeneralAdmissibleTriple`), theorem-level proof of
  domain preservation `(I + Γ X)⁻¹ D(A) ⊆ D(A)` (`IsGeneralAdmissibleTriple.mem_domain_iff`), and
  the general Theorem 8 (`theorem4_similarity_general`) with simple-iteration
  convergence `Φ^[n] 0 → X_*`.
* The bounded-perturbation specialization `IsAdmissibleTriple` on $\mathfrak{U} = B(H)$
  (`IsAdmissibleTriple.toGeneral`), and the specialized Theorem 8 (`theorem4_similarity_on_ball3`)
  with repaired contraction bound $9\gamma \max(1, \|J\|)\|B\| < 1$. The concrete finite-dimensional
  counterexample to the raw bound $\gamma\|J\|\|B\| < 1/4$ on $\mathcal{B}_3$ lives in
  `Papers.«arxiv-2606.21263».SimilarOperatorsCounterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Complex ContinuousLinearMap
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap Topology

/-! ### Section 1: $A$-Subordinate Operators $\mathfrak{L}_A(H)$ and Perturbed Operators $A - B$ -/

section SubordinateOperators

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- An unbounded linear operator $B : \mathfrak{D}(B) \subset H \to H$ is subordinate to
$A : \mathfrak{D}(A) \subset H \to H$ ($B \in \mathfrak{L}_A(H)$ when $\mathfrak{D}(B) =
\mathfrak{D}(A)$, Section 4, lines 487–492) if $\mathfrak{D}(A) \subseteq \mathfrak{D}(B)$ and
there exists $C \ge 0$ such that $\|B x\| \le C(\|x\| + \|A x\|)$ for all $x \in \mathfrak{D}(A)$.
-/
def IsSubordinateTo (A B : H →ₗ.[ℂ] H) : Prop :=
  A.domain ≤ B.domain ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A.domain, ∀ hx : (x : H) ∈ B.domain,
      ‖B ⟨(x : H), hx⟩‖ ≤ C * (‖(x : H)‖ + ‖A x‖)

theorem isSubordinateTo_def (A B : H →ₗ.[ℂ] H) :
    IsSubordinateTo A B ↔
      A.domain ≤ B.domain ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A.domain, ∀ hx : (x : H) ∈ B.domain,
          ‖B ⟨(x : H), hx⟩‖ ≤ C * (‖(x : H)‖ + ‖A x‖) := by rfl

theorem isSubordinateTo_iff (A B : H →ₗ.[ℂ] H) :
    IsSubordinateTo A B ↔
      ∃ hdom : A.domain ≤ B.domain, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x : A.domain, ‖B ⟨(x : H), hdom x.2⟩‖ ≤ C * (‖(x : H)‖ + ‖A x‖) := by
  rw [isSubordinateTo_def]
  exact ⟨fun ⟨hdom, C, hC, h⟩ ↦ ⟨hdom, C, hC, fun x ↦ h x (hdom x.2)⟩,
    fun ⟨hdom, C, hC, h⟩ ↦ ⟨hdom, C, hC, fun x _ ↦ h x⟩⟩

/-- The $A$-subordinate norm $\|B\|_A = \inf\{C \ge 0 : \|B x\| \le C(\|x\| + \|A x\|),\,
x \in \mathfrak{D}(A)\}$ on $\mathfrak{L}_A(H)$ (Section 4, lines 488–491). -/
def subordinateNorm (A B : H →ₗ.[ℂ] H) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x : A.domain, ∀ hx : (x : H) ∈ B.domain,
    ‖B ⟨(x : H), hx⟩‖ ≤ C * (‖(x : H)‖ + ‖A x‖)}

theorem subordinateNorm_def (A B : H →ₗ.[ℂ] H) :
    subordinateNorm A B =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ x : A.domain, ∀ hx : (x : H) ∈ B.domain,
        ‖B ⟨(x : H), hx⟩‖ ≤ C * (‖(x : H)‖ + ‖A x‖)} := by rfl

theorem subordinateNorm_nonneg (A B : H →ₗ.[ℂ] H) : 0 ≤ subordinateNorm A B := by
  rw [subordinateNorm_def]
  exact Real.sInf_nonneg fun C hC ↦ hC.1

private lemma norm_apply_le_opNorm_mul_add_norm_apply (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (x : A.domain) :
    ‖B (x : H)‖ ≤ ‖B‖ * (‖(x : H)‖ + ‖A x‖) :=
  (B.le_opNorm (x : H)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg (A x))) (norm_nonneg B))

/-- Every bounded linear operator $B \in B(H)$ (viewed as a total `LinearPMap` on $H$) is
subordinate to any linear operator $A : \mathfrak{D}(A) \subset H \to H$. -/
theorem isSubordinateTo_toPMap_top (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) :
    IsSubordinateTo A (B.toLinearMap.toPMap ⊤) :=
  ⟨le_top, ‖B‖, norm_nonneg B, fun x _ ↦ norm_apply_le_opNorm_mul_add_norm_apply A B x⟩

/-- For any bounded operator $B \in B(H)$, its $A$-subordinate norm satisfies
$\|B\|_A \le \|B\|_{B(H)}$. -/
theorem subordinateNorm_toPMap_top_le (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) :
    subordinateNorm A (B.toLinearMap.toPMap ⊤) ≤ ‖B‖ := by
  rw [subordinateNorm_def]
  exact csInf_le ⟨0, fun C hC ↦ hC.1⟩
    ⟨norm_nonneg B, fun x _ ↦ norm_apply_le_opNorm_mul_add_norm_apply A B x⟩

/-- Every bounded operator $B \in B(H)$ restricted to $\mathfrak{D}(A)$ belongs to
$\mathfrak{L}_A(H)$ with $\|B\|_A \le \|B\|_{B(H)}$. -/
theorem isSubordinateTo_toPMap_domain (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) :
    IsSubordinateTo A (B.toLinearMap.toPMap A.domain) :=
  ⟨le_rfl, ‖B‖, norm_nonneg B, fun x _ ↦ norm_apply_le_opNorm_mul_add_norm_apply A B x⟩

theorem subordinateNorm_toPMap_domain_le (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) :
    subordinateNorm A (B.toLinearMap.toPMap A.domain) ≤ ‖B‖ := by
  rw [subordinateNorm_def]
  exact csInf_le ⟨0, fun C hC ↦ hC.1⟩
    ⟨norm_nonneg B, fun x _ ↦ norm_apply_le_opNorm_mul_add_norm_apply A B x⟩

/-- The perturbed unbounded operator $A - Q : \mathfrak{D}(A) \subset H \to H$ for an unperturbed
operator $A : \mathfrak{D}(A) \subset H \to H$ and a bounded perturbation $Q \in B(H)$
(Section 4, line 510). -/
abbrev subBoundedLinearPMap (A : H →ₗ.[ℂ] H) (Q : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  (-(Q : H →ₗ[ℂ] H)) +ᵥ A

theorem subBoundedLinearPMap_def (A : H →ₗ.[ℂ] H) (Q : H →L[ℂ] H) :
    subBoundedLinearPMap A Q = (-(Q : H →ₗ[ℂ] H)) +ᵥ A := by rfl

@[simp] theorem subBoundedLinearPMap_domain (A : H →ₗ.[ℂ] H) (Q : H →L[ℂ] H) :
    (subBoundedLinearPMap A Q).domain = A.domain := by rfl

theorem subBoundedLinearPMap_apply (A : H →ₗ.[ℂ] H) (Q : H →L[ℂ] H) (x : A.domain) :
    subBoundedLinearPMap A Q x = A x - Q (x : H) := by
  change -(Q (x : H)) + A x = A x - Q (x : H)
  abel

/-- The perturbed unbounded operator $A - Q : \mathfrak{D}(A) \subset H \to H$ for an unperturbed
operator $A : \mathfrak{D}(A) \subset H \to H$ and an $A$-domain linear perturbation
$Q : \mathfrak{D}(A) \to_{\mathbb{C}} H$. -/
abbrev subLinearMapPMap (A : H →ₗ.[ℂ] H) (Q : A.domain →ₗ[ℂ] H) : H →ₗ.[ℂ] H :=
  ⟨A.domain, A.toFun - Q⟩

theorem subLinearMapPMap_def (A : H →ₗ.[ℂ] H) (Q : A.domain →ₗ[ℂ] H) :
    subLinearMapPMap A Q = ⟨A.domain, A.toFun - Q⟩ := by rfl

@[simp] theorem subLinearMapPMap_domain (A : H →ₗ.[ℂ] H) (Q : A.domain →ₗ[ℂ] H) :
    (subLinearMapPMap A Q).domain = A.domain := by rfl

@[simp] theorem subLinearMapPMap_apply (A : H →ₗ.[ℂ] H) (Q : A.domain →ₗ[ℂ] H) (x : A.domain) :
    subLinearMapPMap A Q x = A x - Q x := by rfl

/-- Canonical linear embedding of $B(H)$ into linear maps $\mathfrak{D}(A) \to_{\mathbb{C}} H$
by domain restriction. -/
def boundedEmbed (A : H →ₗ.[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (A.domain →ₗ[ℂ] H) where
  toFun X := X.toLinearMap.domRestrict A.domain
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

theorem boundedEmbed_def (A : H →ₗ.[ℂ] H) (X : H →L[ℂ] H) :
    boundedEmbed A X = X.toLinearMap.domRestrict A.domain := by rfl

@[simp] theorem boundedEmbed_apply (A : H →ₗ.[ℂ] H) (X : H →L[ℂ] H) (x : A.domain) :
    boundedEmbed A X x = X (x : H) := by rfl

theorem subLinearMapPMap_boundedEmbed (A : H →ₗ.[ℂ] H) (Q : H →L[ℂ] H) :
    subLinearMapPMap A (boundedEmbed A Q) = subBoundedLinearPMap A Q := by
  refine LinearPMap.ext rfl fun x _ _ ↦ ?_
  rw [subLinearMapPMap_apply, boundedEmbed_apply, subBoundedLinearPMap_apply]

end SubordinateOperators

/-! ### Section 2: Similar Operators (Definition 5) and Spectral Invariance (Lemma 6) -/

section SimilarOperators

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Definition 5 (lines 494–499): two unbounded linear operators
$A_1, A_2 : \mathfrak{D}(A_j) \subset H \to H$ are similar with similarity transform
$U \in B(H)$ ($U : H \simeq_L H$) if $U(\mathfrak{D}(A_2)) = \mathfrak{D}(A_1)$ (equivalently
$x \in \mathfrak{D}(A_1) \iff U^{-1} x \in \mathfrak{D}(A_2)$) and $A_1 U x = U A_2 x$ for all
$x \in \mathfrak{D}(A_2)$. -/
def AreSimilarLinearPMaps (A₁ A₂ : H →ₗ.[ℂ] H) (U : H ≃L[ℂ] H) : Prop :=
  (∀ x : H, x ∈ A₁.domain ↔ U.symm x ∈ A₂.domain) ∧
    ∀ x : A₂.domain, ∀ hx : U (x : H) ∈ A₁.domain, A₁ ⟨U (x : H), hx⟩ = U (A₂ x)

theorem areSimilarLinearPMaps_def (A₁ A₂ : H →ₗ.[ℂ] H) (U : H ≃L[ℂ] H) :
    AreSimilarLinearPMaps A₁ A₂ U ↔
      (∀ x : H, x ∈ A₁.domain ↔ U.symm x ∈ A₂.domain) ∧
        ∀ x : A₂.domain, ∀ hx : U (x : H) ∈ A₁.domain, A₁ ⟨U (x : H), hx⟩ = U (A₂ x) := by rfl

/-- Definition 5: two unbounded linear operators $A_1, A_2$ are similar if there
exists a bounded linear equivalence $U : H \simeq_L H$ intertwining $A_1$ and $A_2$. -/
def IsSimilarLinearPMap (A₁ A₂ : H →ₗ.[ℂ] H) : Prop :=
  ∃ U : H ≃L[ℂ] H, AreSimilarLinearPMaps A₁ A₂ U

theorem isSimilarLinearPMap_def (A₁ A₂ : H →ₗ.[ℂ] H) :
    IsSimilarLinearPMap A₁ A₂ ↔ ∃ U : H ≃L[ℂ] H, AreSimilarLinearPMaps A₁ A₂ U := by rfl

theorem AreSimilarLinearPMaps.isSimilarLinearPMap {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H}
    (h : AreSimilarLinearPMaps A₁ A₂ U) : IsSimilarLinearPMap A₁ A₂ :=
  ⟨U, h⟩

theorem AreSimilarLinearPMaps.map_mem_domain {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H}
    (h : AreSimilarLinearPMaps A₁ A₂ U) (x : A₂.domain) : U (x : H) ∈ A₁.domain := by
  rw [h.1]
  simp

theorem AreSimilarLinearPMaps.apply_map {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H}
    (h : AreSimilarLinearPMaps A₁ A₂ U) (x : A₂.domain) :
    A₁ ⟨U (x : H), h.map_mem_domain x⟩ = U (A₂ x) :=
  h.2 x (h.map_mem_domain x)

theorem AreSimilarLinearPMaps.domain_eq_map {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H}
    (h : AreSimilarLinearPMaps A₁ A₂ U) :
    A₁.domain = A₂.domain.map U.toLinearMap := by
  ext y
  rw [h.1, Submodule.mem_map]
  exact ⟨fun hy ↦ ⟨U.symm y, hy, U.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx⟩

theorem AreSimilarLinearPMaps.symm {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H}
    (h : AreSimilarLinearPMaps A₁ A₂ U) :
    AreSimilarLinearPMaps A₂ A₁ U.symm := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simpa using (h.1 (U x)).symm
  · have h1 := h.2 ⟨U.symm (x : H), hx⟩ (by simp)
    have h2 : A₁ x = U (A₂ ⟨U.symm (x : H), hx⟩) := by
      simpa [Subtype.ext_iff] using h1
    rw [h2, U.symm_apply_apply]

/-- The continuous spectrum $\sigma_c(A)$ of an unbounded linear operator $A$ (Lemma 6,
lines 505–507): spectral values $\mu \in \sigma(A) \setminus \sigma_p(A)$ for
which $\mathrm{ran}(\mu I - A)$ is dense in $H$. -/
def continuousSpectrum (A : H →ₗ.[ℂ] H) : Set ℂ :=
  {z ∈ A.spectrum | z ∉ A.pointSpectrum ∧ Dense (LinearMap.range (A.shiftLinearMap z) : Set H)}

theorem continuousSpectrum_def (A : H →ₗ.[ℂ] H) :
    continuousSpectrum A =
      {z ∈ A.spectrum |
        z ∉ A.pointSpectrum ∧ Dense (LinearMap.range (A.shiftLinearMap z) : Set H)} := by rfl

/-- Lemma 6 (lines 502–508): similar operators have identical spectra
$\sigma(A_1) = \sigma(A_2)$. -/
theorem spectrum_eq_of_areSimilarLinearPMaps {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H}
    (h : AreSimilarLinearPMaps A₁ A₂ U) :
    A₁.spectrum = A₂.spectrum :=
  LinearPMap.spectrum_eq_of_conj U h.domain_eq_map (fun x ↦ h.apply_map x)

/-- Lemma 6 (lines 502–508): similar operators have identical resolvent sets
$\rho(A_1) = \rho(A_2)$. -/
theorem resolventSet_eq_of_areSimilarLinearPMaps {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H}
    (h : AreSimilarLinearPMaps A₁ A₂ U) :
    A₁.resolventSet = A₂.resolventSet := by
  ext z
  rw [← not_iff_not, ← LinearPMap.mem_spectrum_iff, ← LinearPMap.mem_spectrum_iff,
    spectrum_eq_of_areSimilarLinearPMaps h]

/-- Lemma 6 (lines 502–508): similar operators have identical point spectra
$\sigma_p(A_1) = \sigma_p(A_2)$. -/
theorem pointSpectrum_eq_of_areSimilarLinearPMaps {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H}
    (h : AreSimilarLinearPMaps A₁ A₂ U) :
    A₁.pointSpectrum = A₂.pointSpectrum :=
  LinearPMap.pointSpectrum_eq_of_conj U h.domain_eq_map (fun x ↦ h.apply_map x)

/-- Lemma 6: eigenvalue and eigenvector preservation under similarity. -/
theorem exists_eigenvector_iff_of_areSimilarLinearPMaps {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H}
    (h : AreSimilarLinearPMaps A₁ A₂ U) (μ : ℂ) :
    (∃ u : A₁.domain, (u : H) ≠ 0 ∧ A₁ u = μ • (u : H)) ↔
      (∃ v : A₂.domain, (v : H) ≠ 0 ∧ A₂ v = μ • (v : H)) := by
  rw [← LinearPMap.mem_pointSpectrum_iff, ← LinearPMap.mem_pointSpectrum_iff,
    pointSpectrum_eq_of_areSimilarLinearPMaps h]

private lemma range_shiftLinearMap_eq_image_of_areSimilarLinearPMaps
    {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H} (h : AreSimilarLinearPMaps A₁ A₂ U) (z : ℂ) :
    (LinearMap.range (A₁.shiftLinearMap z) : Set H) =
      U '' (LinearMap.range (A₂.shiftLinearMap z) : Set H) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_range, LinearPMap.shiftLinearMap_apply]
  constructor
  · rintro ⟨x, rfl⟩
    have hx2 : U.symm (x : H) ∈ A₂.domain := (h.1 (x : H)).mp x.2
    refine ⟨z • U.symm (x : H) - A₂ ⟨U.symm (x : H), hx2⟩, ⟨⟨U.symm (x : H), hx2⟩, rfl⟩, ?_⟩
    rw [map_sub, map_smul, ← h.apply_map ⟨U.symm (x : H), hx2⟩]
    have hux : (⟨U (U.symm (x : H)), h.map_mem_domain ⟨U.symm (x : H), hx2⟩⟩ : A₁.domain) = x :=
      Subtype.ext (U.apply_symm_apply (x : H))
    rw [hux, U.apply_symm_apply]
  · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
    refine ⟨⟨U (x : H), h.map_mem_domain x⟩, ?_⟩
    rw [map_sub, map_smul, h.apply_map x]

private lemma dense_image_continuousLinearEquiv_iff (U : H ≃L[ℂ] H) (S : Set H) :
    Dense (U '' S) ↔ Dense S := by
  constructor
  · intro h
    have h1 : Dense (U.symm '' (U '' S)) :=
      U.symm.surjective.denseRange.dense_image U.symm.continuous h
    have h2 : U.symm '' (U '' S) = S := by
      ext x
      simp
    rwa [h2] at h1
  · exact U.surjective.denseRange.dense_image U.continuous

/-- Lemma 6 (lines 502–508): similar operators have identical continuous spectra
$\sigma_c(A_1) = \sigma_c(A_2)$. -/
theorem continuousSpectrum_eq_of_areSimilarLinearPMaps {A₁ A₂ : H →ₗ.[ℂ] H} {U : H ≃L[ℂ] H}
    (h : AreSimilarLinearPMaps A₁ A₂ U) :
    continuousSpectrum A₁ = continuousSpectrum A₂ := by
  ext z
  rw [continuousSpectrum_def, continuousSpectrum_def, Set.mem_sep_iff, Set.mem_sep_iff,
    spectrum_eq_of_areSimilarLinearPMaps h,
    pointSpectrum_eq_of_areSimilarLinearPMaps h,
    range_shiftLinearMap_eq_image_of_areSimilarLinearPMaps h z,
    dense_image_continuousLinearEquiv_iff U]

theorem spectrum_eq_of_isSimilarLinearPMap {A₁ A₂ : H →ₗ.[ℂ] H}
    (h : IsSimilarLinearPMap A₁ A₂) : A₁.spectrum = A₂.spectrum := by
  rcases h with ⟨U, hU⟩
  exact spectrum_eq_of_areSimilarLinearPMaps hU

theorem resolventSet_eq_of_isSimilarLinearPMap {A₁ A₂ : H →ₗ.[ℂ] H}
    (h : IsSimilarLinearPMap A₁ A₂) : A₁.resolventSet = A₂.resolventSet := by
  rcases h with ⟨U, hU⟩
  exact resolventSet_eq_of_areSimilarLinearPMaps hU

theorem pointSpectrum_eq_of_isSimilarLinearPMap {A₁ A₂ : H →ₗ.[ℂ] H}
    (h : IsSimilarLinearPMap A₁ A₂) : A₁.pointSpectrum = A₂.pointSpectrum := by
  rcases h with ⟨U, hU⟩
  exact pointSpectrum_eq_of_areSimilarLinearPMaps hU

theorem continuousSpectrum_eq_of_isSimilarLinearPMap {A₁ A₂ : H →ₗ.[ℂ] H}
    (h : IsSimilarLinearPMap A₁ A₂) : continuousSpectrum A₁ = continuousSpectrum A₂ := by
  rcases h with ⟨U, hU⟩
  exact continuousSpectrum_eq_of_areSimilarLinearPMaps hU

end SimilarOperators

/-! ### Section 3: Admissible Triples $(A, \mathfrak{U}, J, \Gamma)$ (Definition 7) -/

section AdmissibleTriple

variable {H U : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup U] [NormedSpace ℂ U]

theorem isUnit_one_add_of_norm_lt_one [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ < 1) :
    IsUnit (1 + T) := by
  have hneg : ‖-T‖ < 1 := by simpa using hT
  have hu : IsUnit (1 - (-T)) := isUnit_one_sub_of_norm_lt_one hneg
  rwa [sub_neg_eq_add] at hu

/-- Any nonzero bounded projection $J$ ($J^2 = J$, $J \ne 0$) satisfies $1 \le \|J\|$. -/
theorem one_le_norm_of_comp_self_ne_zero {J : U →L[ℂ] U} (hJ2 : J.comp J = J) (hJne : J ≠ 0) :
    1 ≤ ‖J‖ := by
  have hpos : 0 < ‖J‖ := norm_pos_iff.mpr hJne
  have hsq : ‖J‖ ≤ ‖J‖ * ‖J‖ := by
    calc ‖J‖ = ‖J.comp J‖ := by rw [hJ2]
      _ ≤ ‖J‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le J J
  nlinarith

/-- Definition 7 (and Equation `(4.1)`, lines 514–546) for a
general complex Banach subspace $\mathfrak{U} \subseteq \mathfrak{L}_A(H)$ continuously embedded
via $\iota : U \to_{\mathbb{C}} (\mathfrak{D}(A) \to_{\mathbb{C}} H)$. -/
def IsGeneralAdmissibleTriple (A : H →ₗ.[ℂ] H) (ι : U →ₗ[ℂ] (A.domain →ₗ[ℂ] H))
    (J : U →L[ℂ] U) (Γ : U →L[ℂ] (H →L[ℂ] H)) (γ : ℝ) : Prop :=
  (A.IsClosed ∧ Dense (A.domain : Set H)) ∧
  (Function.Injective ι ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : U, ∀ x : A.domain, ‖ι X x‖ ≤ C * ‖X‖ * (‖(x : H)‖ + ‖A x‖)) ∧
  (J.comp J = J ∧
    ∀ X : U, ∃ Z : U, (∀ x : A.domain, ι Z x = (Γ X) (x : H)) ∧ J Z = 0) ∧
  ((∀ X : U, ∀ x : A.domain, ∃ hx : (Γ X) (x : H) ∈ A.domain,
      A ⟨(Γ X) (x : H), hx⟩ - (Γ X) (A x) = ι (X - J X) x) ∧
    ∀ X : U, ∀ Y : H →L[ℂ] H,
      (∀ x : A.domain, ∃ hx : Y (x : H) ∈ A.domain,
        A ⟨Y (x : H), hx⟩ - Y (A x) = ι (X - J X) x) →
      (∃ Z : U, (∀ x : A.domain, ι Z x = Y (x : H)) ∧ J Z = 0) →
      Y = Γ X) ∧
  ((0 < γ ∧ ‖Γ‖ ≤ γ) ∧
    (∀ X Y : U, ∃ Z₁ : U,
      (∀ x : A.domain, ∃ hx : (Γ Y) (x : H) ∈ A.domain,
        ι Z₁ x = ι X ⟨(Γ Y) (x : H), hx⟩) ∧
      ‖Z₁‖ ≤ γ * ‖X‖ * ‖Y‖) ∧
    (∀ X Y : U, ∃ Z₂ : U,
      (∀ x : A.domain, ι Z₂ x = (Γ X) (ι Y x)) ∧
      ‖Z₂‖ ≤ γ * ‖X‖ * ‖Y‖)) ∧
  (∀ X : U, ∀ δ : ℝ, 0 < δ →
    ∃ z : ℂ, ∃ hz : z ∈ A.resolventSet, ∃ c : ℝ, 0 ≤ c ∧ c < δ ∧
      ∀ y : H, ‖ι X ⟨A.resolvent z y, A.resolvent_mem_domain hz y⟩‖ ≤ c * ‖y‖)

theorem isGeneralAdmissibleTriple_def (A : H →ₗ.[ℂ] H) (ι : U →ₗ[ℂ] (A.domain →ₗ[ℂ] H))
    (J : U →L[ℂ] U) (Γ : U →L[ℂ] (H →L[ℂ] H)) (γ : ℝ) :
    IsGeneralAdmissibleTriple A ι J Γ γ ↔
      (A.IsClosed ∧ Dense (A.domain : Set H)) ∧
      (Function.Injective ι ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ X : U, ∀ x : A.domain, ‖ι X x‖ ≤ C * ‖X‖ * (‖(x : H)‖ + ‖A x‖)) ∧
      (J.comp J = J ∧
        ∀ X : U, ∃ Z : U, (∀ x : A.domain, ι Z x = (Γ X) (x : H)) ∧ J Z = 0) ∧
      ((∀ X : U, ∀ x : A.domain, ∃ hx : (Γ X) (x : H) ∈ A.domain,
          A ⟨(Γ X) (x : H), hx⟩ - (Γ X) (A x) = ι (X - J X) x) ∧
        ∀ X : U, ∀ Y : H →L[ℂ] H,
          (∀ x : A.domain, ∃ hx : Y (x : H) ∈ A.domain,
            A ⟨Y (x : H), hx⟩ - Y (A x) = ι (X - J X) x) →
          (∃ Z : U, (∀ x : A.domain, ι Z x = Y (x : H)) ∧ J Z = 0) →
          Y = Γ X) ∧
      ((0 < γ ∧ ‖Γ‖ ≤ γ) ∧
        (∀ X Y : U, ∃ Z₁ : U,
          (∀ x : A.domain, ∃ hx : (Γ Y) (x : H) ∈ A.domain,
            ι Z₁ x = ι X ⟨(Γ Y) (x : H), hx⟩) ∧
          ‖Z₁‖ ≤ γ * ‖X‖ * ‖Y‖) ∧
        (∀ X Y : U, ∃ Z₂ : U,
          (∀ x : A.domain, ι Z₂ x = (Γ X) (ι Y x)) ∧
          ‖Z₂‖ ≤ γ * ‖X‖ * ‖Y‖)) ∧
      (∀ X : U, ∀ δ : ℝ, 0 < δ →
        ∃ z : ℂ, ∃ hz : z ∈ A.resolventSet, ∃ c : ℝ, 0 ≤ c ∧ c < δ ∧
          ∀ y : H, ‖ι X ⟨A.resolvent z y, A.resolvent_mem_domain hz y⟩‖ ≤ c * ‖y‖) := by rfl

section GeneralProjections

variable {A : H →ₗ.[ℂ] H} {ι : U →ₗ[ℂ] (A.domain →ₗ[ℂ] H)}
  {J : U →L[ℂ] U} {Γ : U →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}

theorem IsGeneralAdmissibleTriple.isClosed (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) :
    A.IsClosed := hadm.1.1

theorem IsGeneralAdmissibleTriple.dense_domain (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) :
    Dense (A.domain : Set H) := hadm.1.2

theorem IsGeneralAdmissibleTriple.inj (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) :
    Function.Injective ι := hadm.2.1.1

theorem IsGeneralAdmissibleTriple.subordinate_bound (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : U, ∀ x : A.domain, ‖ι X x‖ ≤ C * ‖X‖ * (‖(x : H)‖ + ‖A x‖) :=
  hadm.2.1.2

theorem IsGeneralAdmissibleTriple.proj_idem (hadm : IsGeneralAdmissibleTriple A ι J Γ γ)
    (X : U) : J (J X) = J X :=
  DFunLike.congr_fun hadm.2.2.1.1 X

theorem IsGeneralAdmissibleTriple.exists_normalized_rep (hadm : IsGeneralAdmissibleTriple A ι J Γ γ)
    (X : U) : ∃ Z : U, (∀ x : A.domain, ι Z x = (Γ X) (x : H)) ∧ J Z = 0 :=
  hadm.2.2.1.2 X

theorem IsGeneralAdmissibleTriple.gamma_apply_mem_domain
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (X : U) (x : A.domain) :
    (Γ X) (x : H) ∈ A.domain :=
  (hadm.2.2.2.1.1 X x).choose

theorem IsGeneralAdmissibleTriple.comm_apply (hadm : IsGeneralAdmissibleTriple A ι J Γ γ)
    (X : U) (x : A.domain) :
    A ⟨(Γ X) (x : H), hadm.gamma_apply_mem_domain X x⟩ - (Γ X) (A x) = ι (X - J X) x :=
  (hadm.2.2.2.1.1 X x).choose_spec

theorem IsGeneralAdmissibleTriple.eq_gamma_of_comm (hadm : IsGeneralAdmissibleTriple A ι J Γ γ)
    {X : U} {Y : H →L[ℂ] H}
    (hcomm : ∀ x : A.domain, ∃ hx : Y (x : H) ∈ A.domain,
      A ⟨Y (x : H), hx⟩ - Y (A x) = ι (X - J X) x)
    (hJY : ∃ Z : U, (∀ x : A.domain, ι Z x = Y (x : H)) ∧ J Z = 0) :
    Y = Γ X :=
  hadm.2.2.2.1.2 X Y hcomm hJY

theorem IsGeneralAdmissibleTriple.gamma_pos (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) :
    0 < γ := hadm.2.2.2.2.1.1.1

theorem IsGeneralAdmissibleTriple.norm_gamma_le (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) :
    ‖Γ‖ ≤ γ := hadm.2.2.2.2.1.1.2

theorem IsGeneralAdmissibleTriple.mul_right_exists (hadm : IsGeneralAdmissibleTriple A ι J Γ γ)
    (X Y : U) :
    ∃ Z₁ : U, (∀ x : A.domain, ∃ hx : (Γ Y) (x : H) ∈ A.domain,
      ι Z₁ x = ι X ⟨(Γ Y) (x : H), hx⟩) ∧ ‖Z₁‖ ≤ γ * ‖X‖ * ‖Y‖ :=
  hadm.2.2.2.2.1.2.1 X Y

theorem IsGeneralAdmissibleTriple.mul_left_exists (hadm : IsGeneralAdmissibleTriple A ι J Γ γ)
    (X Y : U) :
    ∃ Z₂ : U, (∀ x : A.domain, ι Z₂ x = (Γ X) (ι Y x)) ∧ ‖Z₂‖ ≤ γ * ‖X‖ * ‖Y‖ :=
  hadm.2.2.2.2.1.2.2 X Y

theorem IsGeneralAdmissibleTriple.resolvent_decay (hadm : IsGeneralAdmissibleTriple A ι J Γ γ)
    (X : U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : ℂ, ∃ hz : z ∈ A.resolventSet, ∃ c : ℝ, 0 ≤ c ∧ c < δ ∧
      ∀ y : H, ‖ι X ⟨A.resolvent z y, A.resolvent_mem_domain hz y⟩‖ ≤ c * ‖y‖ :=
  hadm.2.2.2.2.2 X δ hδ

theorem IsGeneralAdmissibleTriple.norm_gamma_apply_lt_one
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) {X : U} (hX : ‖X‖ < 1 / γ) :
    ‖Γ X‖ < 1 := by
  calc ‖Γ X‖
      ≤ ‖Γ‖ * ‖X‖ := Γ.le_opNorm X
    _ ≤ γ * ‖X‖ := mul_le_mul_of_nonneg_right hadm.norm_gamma_le (norm_nonneg X)
    _ < γ * (1 / γ) := mul_lt_mul_of_pos_left hX hadm.gamma_pos
    _ = 1 := mul_one_div_cancel hadm.gamma_pos.ne'

theorem IsGeneralAdmissibleTriple.one_add_gamma_mem_domain
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (X : U) (x : A.domain) :
    (1 + Γ X) (x : H) ∈ A.domain := by
  rw [add_apply, one_apply_eq_self]
  exact A.domain.add_mem x.2 (hadm.gamma_apply_mem_domain X x)

/-- Theorem-level domain preservation `(I + Γ X)⁻¹ D(A) ⊆ D(A)` derived from Properties 3–5 of
`IsGeneralAdmissibleTriple` for any `‖X‖ < 1 / γ`. -/
theorem IsGeneralAdmissibleTriple.mem_domain_iff [CompleteSpace H]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) {X : U} (hX : ‖X‖ < 1 / γ) (u : H) :
    u ∈ A.domain ↔ (1 + Γ X) u ∈ A.domain := by
  constructor
  · intro hu
    exact hadm.one_add_gamma_mem_domain X ⟨u, hu⟩
  · intro hu1T
    set T : H →L[ℂ] H := Γ X
    have hT : ‖T‖ < 1 := hadm.norm_gamma_apply_lt_one hX
    set S : U := X - J X
    set δ : ℝ := (1 - ‖T‖) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨z, hz, c, hc0, hcδ, hιS⟩ := hadm.resolvent_decay S hδ
    let SR_lin : H →ₗ[ℂ] H :=
      { toFun := fun y ↦ ι S ⟨A.resolvent z y, A.resolvent_mem_domain hz y⟩
        map_add' := fun y₁ y₂ ↦ by
          have hsub : (⟨A.resolvent z (y₁ + y₂), A.resolvent_mem_domain hz (y₁ + y₂)⟩ :
              A.domain) =
              ⟨A.resolvent z y₁, A.resolvent_mem_domain hz y₁⟩ +
                ⟨A.resolvent z y₂, A.resolvent_mem_domain hz y₂⟩ :=
            Subtype.ext (map_add (A.resolvent z) y₁ y₂)
          rw [hsub, map_add]
        map_smul' := fun a y ↦ by
          have hsub : (⟨A.resolvent z (a • y), A.resolvent_mem_domain hz (a • y)⟩ : A.domain) =
              a • ⟨A.resolvent z y, A.resolvent_mem_domain hz y⟩ :=
            Subtype.ext (map_smul (A.resolvent z) a y)
          rw [hsub, map_smul, RingHom.id_apply] }
    let SR : H →L[ℂ] H := LinearMap.mkContinuous SR_lin c hιS
    have hSR_norm : ‖SR‖ ≤ c := LinearMap.mkContinuous_norm_le _ hc0 hιS
    have hTSR_norm : ‖T - SR‖ < 1 := by
      have hsub := norm_sub_le T SR
      dsimp [δ] at hcδ
      linarith
    have hu_TSR : IsUnit (1 + (T - SR)) := isUnit_one_add_of_norm_lt_one hTSR_norm
    have hu_T : IsUnit (1 + T) := isUnit_one_add_of_norm_lt_one hT
    have h_inter : ∀ v : H, (1 + T) (A.resolvent z v) = A.resolvent z ((1 + T - SR) v) := by
      intro v
      let r : A.domain := ⟨A.resolvent z v, A.resolvent_mem_domain hz v⟩
      have h1Tr : (1 + T) (r : H) ∈ A.domain := hadm.one_add_gamma_mem_domain X r
      have hsplit : (⟨(1 + T) (r : H), h1Tr⟩ : A.domain) =
          r + ⟨T (r : H), hadm.gamma_apply_mem_domain X r⟩ := by
        ext; simp [add_apply]
      have hA_r : A r = z • (r : H) - v := A.apply_resolvent hz v
      have hA_Tr : A ⟨T (r : H), hadm.gamma_apply_mem_domain X r⟩ = T (A r) + ι S r :=
        eq_add_of_sub_eq' (hadm.comm_apply X r)
      have hSR_v : SR v = ι S r := rfl
      have hLHS : z • ((1 + T) (r : H)) - A ⟨(1 + T) (r : H), h1Tr⟩ = (1 + T - SR) v := by
        rw [hsplit, A.map_add, hA_Tr, hA_r, ← hSR_v]
        simp only [add_apply, sub_apply, one_apply_eq_self, map_sub, map_smul, smul_add]
        abel
      rw [← hLHS]
      exact (A.resolvent_smul_sub_apply hz ⟨(1 + T) (r : H), h1Tr⟩).symm
    let w : H := z • ((1 + T) u) - A ⟨(1 + T) u, hu1T⟩
    let y : H := ((hu_TSR.unit⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) w
    have hyw : (1 + T - SR) y = w := by
      have h1 : (1 + (T - SR)) y = w := by
        change (((hu_TSR.unit : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) *
            ((hu_TSR.unit⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) w = w
        rw [Units.mul_inv, one_apply_eq_self]
      rwa [add_sub_assoc]
    have hT_eq : (1 + T) (A.resolvent z y) = (1 + T) u := by
      calc (1 + T) (A.resolvent z y)
          = A.resolvent z ((1 + T - SR) y) := h_inter y
        _ = A.resolvent z w := by rw [hyw]
        _ = (1 + T) u := A.resolvent_smul_sub_apply hz ⟨(1 + T) u, hu1T⟩
    have hu_eq : A.resolvent z y = u := by
      have h := congrArg (fun v : H ↦ ((hu_T.unit⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) v) hT_eq
      change (((hu_T.unit⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) *
          ((hu_T.unit : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) (A.resolvent z y) =
          (((hu_T.unit⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) *
          ((hu_T.unit : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) u at h
      simpa [Units.inv_mul] using h
    rw [← hu_eq]
    exact A.resolvent_mem_domain hz y

/-- Invertible similarity transform $I + \Gamma X : H \simeq_L H$ for $\|X\| < 1 / \gamma$. -/
def IsGeneralAdmissibleTriple.similarityEquiv [CompleteSpace H]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) {X : U} (hX : ‖X‖ < 1 / γ) :
    H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofUnit
    (isUnit_one_add_of_norm_lt_one (hadm.norm_gamma_apply_lt_one hX)).unit

@[simp] theorem IsGeneralAdmissibleTriple.similarityEquiv_apply [CompleteSpace H]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) {X : U} (hX : ‖X‖ < 1 / γ) (u : H) :
    hadm.similarityEquiv hX u = (1 + Γ X) u := by rfl

theorem IsGeneralAdmissibleTriple.mem_domain_iff_similarityEquiv_symm [CompleteSpace H]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) {X : U} (hX : ‖X‖ < 1 / γ) (u : H) :
    u ∈ A.domain ↔ (hadm.similarityEquiv hX).symm u ∈ A.domain := by
  have hdom := hadm.mem_domain_iff hX ((hadm.similarityEquiv hX).symm u)
  have happ : (1 + Γ X) ((hadm.similarityEquiv hX).symm u) = u :=
    (hadm.similarityEquiv hX).apply_symm_apply u
  rw [happ] at hdom
  exact hdom.symm

end GeneralProjections

/-- Clean $B(H)$ specialization of Definition 7 (and Equation `(4.1)`):
an admissible triple $(A, J, \Gamma)$ on $\mathfrak{U} = B(H)$ with constant $\gamma > 0$. -/
def IsAdmissibleTriple (A : H →ₗ.[ℂ] H)
    (J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (γ : ℝ) : Prop :=
  (A.IsClosed ∧ Dense (A.domain : Set H)) ∧
  (0 < γ ∧ ‖Γ‖ ≤ γ) ∧
  (J.comp J = J ∧ ∀ X : H →L[ℂ] H, J (Γ X) = 0) ∧
  (∀ X : H →L[ℂ] H, ∀ x : A.domain,
    ∃ hx : (Γ X) (x : H) ∈ A.domain,
      A ⟨(Γ X) (x : H), hx⟩ - (Γ X) (A x) = (X - J X) (x : H)) ∧
  (∀ X Y : H →L[ℂ] H,
    (∀ x : A.domain, ∃ hx : Y (x : H) ∈ A.domain,
      A ⟨Y (x : H), hx⟩ - Y (A x) = (X - J X) (x : H)) →
    J Y = 0 → Y = Γ X) ∧
  (∀ X : H →L[ℂ] H, ∀ δ : ℝ, 0 < δ →
    ∃ z ∈ A.resolventSet, ‖X.comp (A.resolvent z)‖ < δ)

theorem isAdmissibleTriple_def (A : H →ₗ.[ℂ] H)
    (J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (γ : ℝ) :
    IsAdmissibleTriple A J Γ γ ↔
      (A.IsClosed ∧ Dense (A.domain : Set H)) ∧
      (0 < γ ∧ ‖Γ‖ ≤ γ) ∧
      (J.comp J = J ∧ ∀ X : H →L[ℂ] H, J (Γ X) = 0) ∧
      (∀ X : H →L[ℂ] H, ∀ x : A.domain,
        ∃ hx : (Γ X) (x : H) ∈ A.domain,
          A ⟨(Γ X) (x : H), hx⟩ - (Γ X) (A x) = (X - J X) (x : H)) ∧
      (∀ X Y : H →L[ℂ] H,
        (∀ x : A.domain, ∃ hx : Y (x : H) ∈ A.domain,
          A ⟨Y (x : H), hx⟩ - Y (A x) = (X - J X) (x : H)) →
        J Y = 0 → Y = Γ X) ∧
      (∀ X : H →L[ℂ] H, ∀ δ : ℝ, 0 < δ →
        ∃ z ∈ A.resolventSet, ‖X.comp (A.resolvent z)‖ < δ) := by rfl

section BoundedProjections

variable {A : H →ₗ.[ℂ] H} {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}

theorem IsAdmissibleTriple.isClosed (hadm : IsAdmissibleTriple A J Γ γ) : A.IsClosed :=
  hadm.1.1

theorem IsAdmissibleTriple.dense_domain (hadm : IsAdmissibleTriple A J Γ γ) :
    Dense (A.domain : Set H) :=
  hadm.1.2

theorem IsAdmissibleTriple.gamma_pos (hadm : IsAdmissibleTriple A J Γ γ) : 0 < γ :=
  hadm.2.1.1

theorem IsAdmissibleTriple.norm_gamma_le (hadm : IsAdmissibleTriple A J Γ γ) : ‖Γ‖ ≤ γ :=
  hadm.2.1.2

theorem IsAdmissibleTriple.proj_idem (hadm : IsAdmissibleTriple A J Γ γ) (X : H →L[ℂ] H) :
    J (J X) = J X :=
  DFunLike.congr_fun hadm.2.2.1.1 X

theorem IsAdmissibleTriple.proj_gamma_eq_zero (hadm : IsAdmissibleTriple A J Γ γ)
    (X : H →L[ℂ] H) : J (Γ X) = 0 := hadm.2.2.1.2 X

theorem IsAdmissibleTriple.gamma_apply_mem_domain (hadm : IsAdmissibleTriple A J Γ γ)
    (X : H →L[ℂ] H) (x : A.domain) : (Γ X) (x : H) ∈ A.domain :=
  (hadm.2.2.2.1 X x).choose

theorem IsAdmissibleTriple.comm_apply (hadm : IsAdmissibleTriple A J Γ γ)
    (X : H →L[ℂ] H) (x : A.domain) :
    A ⟨(Γ X) (x : H), hadm.gamma_apply_mem_domain X x⟩ - (Γ X) (A x) = (X - J X) (x : H) :=
  (hadm.2.2.2.1 X x).choose_spec

theorem IsAdmissibleTriple.eq_gamma_of_comm (hadm : IsAdmissibleTriple A J Γ γ)
    {X Y : H →L[ℂ] H}
    (hcomm : ∀ x : A.domain, ∃ hx : Y (x : H) ∈ A.domain,
      A ⟨Y (x : H), hx⟩ - Y (A x) = (X - J X) (x : H))
    (hJY : J Y = 0) : Y = Γ X :=
  hadm.2.2.2.2.1 X Y hcomm hJY

theorem IsAdmissibleTriple.resolvent_decay (hadm : IsAdmissibleTriple A J Γ γ)
    (X : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ A.resolventSet, ‖X.comp (A.resolvent z)‖ < δ :=
  hadm.2.2.2.2.2 X δ hδ

/-- Every $B(H)$-admissible triple induces a general Banach-subspace admissible triple via
`boundedEmbed A`. -/
theorem IsAdmissibleTriple.toGeneral (hadm : IsAdmissibleTriple A J Γ γ) :
    IsGeneralAdmissibleTriple A (boundedEmbed A) J Γ γ := by
  refine ⟨hadm.1, ⟨fun X Y hXY ↦ ?_, ⟨1, zero_le_one, fun X x ↦ ?_⟩⟩,
    ⟨hadm.2.2.1.1, fun X ↦ ⟨Γ X, fun _ ↦ rfl, hadm.proj_gamma_eq_zero X⟩⟩,
    ⟨hadm.2.2.2.1, fun X Y hcomm ⟨Z, hZY, hJZ⟩ ↦ ?_⟩,
    ⟨hadm.2.1, fun X Y ↦ ⟨X.comp (Γ Y), ?_, ?_⟩, fun X Y ↦ ⟨(Γ X).comp Y, ?_, ?_⟩⟩,
    fun X δ hδ ↦ ?_⟩
  · exact ContinuousLinearMap.ext fun v ↦
      congrFun (Continuous.ext_on hadm.dense_domain X.continuous Y.continuous
        (fun x hx ↦ by
          have h := DFunLike.congr_fun hXY ⟨x, hx⟩
          simpa [boundedEmbed_apply] using h)) v
  · rw [boundedEmbed_apply, one_mul]
    exact (X.le_opNorm (x : H)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg (A x))) (norm_nonneg X))
  · have hZYeq : Z = Y := ContinuousLinearMap.ext fun v ↦
      congrFun (Continuous.ext_on hadm.dense_domain Z.continuous Y.continuous
        (fun x hx ↦ by simpa [boundedEmbed_apply] using hZY ⟨x, hx⟩)) v
    exact hadm.eq_gamma_of_comm hcomm (hZYeq ▸ hJZ)
  · exact fun x ↦ ⟨hadm.gamma_apply_mem_domain Y x, rfl⟩
  · calc ‖X.comp (Γ Y)‖ ≤ ‖X‖ * ‖Γ Y‖ := ContinuousLinearMap.opNorm_comp_le X (Γ Y)
      _ ≤ ‖X‖ * (‖Γ‖ * ‖Y‖) := mul_le_mul_of_nonneg_left (Γ.le_opNorm Y) (norm_nonneg X)
      _ ≤ ‖X‖ * (γ * ‖Y‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hadm.norm_gamma_le (norm_nonneg Y))
            (norm_nonneg X)
      _ = γ * ‖X‖ * ‖Y‖ := by ring
  · exact fun _ ↦ rfl
  · calc ‖(Γ X).comp Y‖ ≤ ‖Γ X‖ * ‖Y‖ := ContinuousLinearMap.opNorm_comp_le (Γ X) Y
      _ ≤ (‖Γ‖ * ‖X‖) * ‖Y‖ := mul_le_mul_of_nonneg_right (Γ.le_opNorm X) (norm_nonneg Y)
      _ ≤ (γ * ‖X‖) * ‖Y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hadm.norm_gamma_le (norm_nonneg X))
            (norm_nonneg Y)
  · obtain ⟨z, hz, hnorm⟩ := hadm.resolvent_decay X hδ
    exact ⟨z, hz, ‖X.comp (A.resolvent z)‖, norm_nonneg _, hnorm,
      fun y ↦ (X.comp (A.resolvent z)).le_opNorm y⟩

theorem IsAdmissibleTriple.one_add_gamma_mem_domain (hadm : IsAdmissibleTriple A J Γ γ)
    (X : H →L[ℂ] H) (x : A.domain) :
    (1 + Γ X) (x : H) ∈ A.domain :=
  hadm.toGeneral.one_add_gamma_mem_domain X x

theorem IsAdmissibleTriple.mem_domain_iff [CompleteSpace H] (hadm : IsAdmissibleTriple A J Γ γ)
    {X : H →L[ℂ] H} (hX : ‖X‖ < 1 / γ) (u : H) :
    u ∈ A.domain ↔ (1 + Γ X) u ∈ A.domain :=
  hadm.toGeneral.mem_domain_iff hX u

/-- The bounded linear equivalence $U = I + \Gamma X : H \simeq_L H$ associated to any
$X \in B(H)$ with $\|X\| < 1 / \gamma$ in an admissible triple. -/
def IsAdmissibleTriple.similarityEquiv [CompleteSpace H] (hadm : IsAdmissibleTriple A J Γ γ)
    {X : H →L[ℂ] H} (hX : ‖X‖ < 1 / γ) : H ≃L[ℂ] H :=
  hadm.toGeneral.similarityEquiv hX

@[simp] theorem IsAdmissibleTriple.similarityEquiv_apply [CompleteSpace H]
    (hadm : IsAdmissibleTriple A J Γ γ) {X : H →L[ℂ] H} (hX : ‖X‖ < 1 / γ) (u : H) :
    hadm.similarityEquiv hX u = (1 + Γ X) u := by rfl

theorem IsAdmissibleTriple.mem_domain_iff_similarityEquiv_symm [CompleteSpace H]
    (hadm : IsAdmissibleTriple A J Γ γ) {X : H →L[ℂ] H} (hX : ‖X‖ < 1 / γ) (u : H) :
    u ∈ A.domain ↔ (hadm.similarityEquiv hX).symm u ∈ A.domain :=
  hadm.toGeneral.mem_domain_iff_similarityEquiv_symm hX u

end BoundedProjections

end AdmissibleTriple

/-! ### Section 4: Nonlinear Fixed-Point Maps $\Phi$, Contraction, and Theorem 8 -/

section FixedPointAndSimilarity

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem norm_le_one_add_mul_norm_of_mem_closedBall {E : Type*} [NormedAddCommGroup E]
    {B X : E} {r : ℝ} (hX : X ∈ Metric.closedBall B (r * ‖B‖)) :
    ‖X‖ ≤ (1 + r) * ‖B‖ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hX
  have h1 : ‖X‖ ≤ ‖B‖ + ‖X - B‖ := norm_le_insert' X B
  linarith

section GeneralFixedPoint

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {A : H →ₗ.[ℂ] H} {ι : U →ₗ[ℂ] (A.domain →ₗ[ℂ] H)}
  {J : U →L[ℂ] U} {Γ : U →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}

/-- The product $X \Gamma Y \in \mathfrak{U}$ extracted from Property 4 of
`IsGeneralAdmissibleTriple`. -/
def generalMulRightΓ (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (X Y : U) : U :=
  (hadm.mul_right_exists X Y).choose

theorem generalMulRightΓ_apply (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (X Y : U)
    (x : A.domain) :
    ι (generalMulRightΓ hadm X Y) x =
      ι X ⟨(Γ Y) (x : H), hadm.gamma_apply_mem_domain Y x⟩ :=
  ((hadm.mul_right_exists X Y).choose_spec.1 x).choose_spec

theorem norm_generalMulRightΓ_le (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (X Y : U) :
    ‖generalMulRightΓ hadm X Y‖ ≤ γ * ‖X‖ * ‖Y‖ :=
  (hadm.mul_right_exists X Y).choose_spec.2

private lemma generalMulRightΓ_sub_right (hadm : IsGeneralAdmissibleTriple A ι J Γ γ)
    (B X Y : U) :
    generalMulRightΓ hadm B X - generalMulRightΓ hadm B Y = generalMulRightΓ hadm B (X - Y) := by
  refine hadm.inj ?_
  ext x
  rw [map_sub, LinearMap.sub_apply, generalMulRightΓ_apply, generalMulRightΓ_apply,
    generalMulRightΓ_apply, ← map_sub]
  congr 1
  ext
  simp [map_sub]

private lemma generalMulRightΓ_zero_right (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U) :
    generalMulRightΓ hadm B 0 = 0 := by
  refine hadm.inj ?_
  ext x
  rw [map_zero, LinearMap.zero_apply, generalMulRightΓ_apply]
  have hz : (⟨(Γ 0) (x : H), hadm.gamma_apply_mem_domain 0 x⟩ : A.domain) = 0 := by
    ext; simp
  rw [hz, map_zero]

/-- The product $(\Gamma X) Y \in \mathfrak{U}$ extracted from Property 4 of
`IsGeneralAdmissibleTriple`. -/
def generalMulLeftΓ (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (X Y : U) : U :=
  (hadm.mul_left_exists X Y).choose

theorem generalMulLeftΓ_apply (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (X Y : U)
    (x : A.domain) :
    ι (generalMulLeftΓ hadm X Y) x = (Γ X) (ι Y x) :=
  (hadm.mul_left_exists X Y).choose_spec.1 x

theorem norm_generalMulLeftΓ_le (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (X Y : U) :
    ‖generalMulLeftΓ hadm X Y‖ ≤ γ * ‖X‖ * ‖Y‖ :=
  (hadm.mul_left_exists X Y).choose_spec.2

private lemma generalMulLeftΓ_sub_pair (hadm : IsGeneralAdmissibleTriple A ι J Γ γ)
    (X Y : U) :
    generalMulLeftΓ hadm X (J X) - generalMulLeftΓ hadm Y (J Y) =
      generalMulLeftΓ hadm X (J (X - Y)) + generalMulLeftΓ hadm (X - Y) (J Y) := by
  refine hadm.inj ?_
  ext x
  rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, generalMulLeftΓ_apply,
    generalMulLeftΓ_apply, generalMulLeftΓ_apply, generalMulLeftΓ_apply]
  calc (Γ X) (ι (J X) x) - (Γ Y) (ι (J Y) x)
      = ((Γ X) (ι (J X) x) - (Γ X) (ι (J Y) x)) +
          ((Γ X) (ι (J Y) x) - (Γ Y) (ι (J Y) x)) := by abel
    _ = (Γ X) (ι (J (X - Y)) x) + (Γ (X - Y)) (ι (J Y) x) := by
        rw [← map_sub (Γ X), ← LinearMap.sub_apply, ← map_sub ι, ← map_sub J,
          ← sub_apply, ← map_sub Γ]

private lemma generalMulLeftΓ_zero_left (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (Y : U) :
    generalMulLeftΓ hadm 0 Y = 0 := by
  refine hadm.inj ?_
  ext x
  rw [map_zero, LinearMap.zero_apply, generalMulLeftΓ_apply, map_zero, zero_apply]

/-- Nonlinear fixed-point operator $\Phi(X) = B\Gamma X - (\Gamma X) J X + B$ on $\mathfrak{U}$. -/
def generalPhiMap (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B X : U) : U :=
  generalMulRightΓ hadm B X - generalMulLeftΓ hadm X (J X) + B

theorem generalPhiMap_def (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B X : U) :
    generalPhiMap hadm B X = generalMulRightΓ hadm B X - generalMulLeftΓ hadm X (J X) + B := by rfl

@[simp] theorem generalPhiMap_zero (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U) :
    generalPhiMap hadm B 0 = B := by
  rw [generalPhiMap_def, generalMulRightΓ_zero_right, generalMulLeftΓ_zero_left, sub_zero, zero_add]

theorem generalPhiMap_sub (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B X Y : U) :
    generalPhiMap hadm B X - generalPhiMap hadm B Y =
      generalMulRightΓ hadm B (X - Y) - generalMulLeftΓ hadm X (J (X - Y)) -
        generalMulLeftΓ hadm (X - Y) (J Y) := by
  rw [generalPhiMap_def, generalPhiMap_def]
  have hR := generalMulRightΓ_sub_right hadm B X Y
  have hL := generalMulLeftΓ_sub_pair hadm X Y
  calc (generalMulRightΓ hadm B X - generalMulLeftΓ hadm X (J X) + B) -
        (generalMulRightΓ hadm B Y - generalMulLeftΓ hadm Y (J Y) + B)
      = (generalMulRightΓ hadm B X - generalMulRightΓ hadm B Y) -
          (generalMulLeftΓ hadm X (J X) - generalMulLeftΓ hadm Y (J Y)) := by abel
    _ = generalMulRightΓ hadm B (X - Y) -
          (generalMulLeftΓ hadm X (J (X - Y)) + generalMulLeftΓ hadm (X - Y) (J Y)) := by
        rw [hR, hL]
    _ = generalMulRightΓ hadm B (X - Y) - generalMulLeftΓ hadm X (J (X - Y)) -
          generalMulLeftΓ hadm (X - Y) (J Y) := by abel

theorem norm_generalPhiMap_sub_le (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U)
    {r : ℝ} (hr : 0 ≤ r) {X Y : U}
    (hX : X ∈ Metric.closedBall B (r * ‖B‖)) (hY : Y ∈ Metric.closedBall B (r * ‖B‖)) :
    ‖generalPhiMap hadm B X - generalPhiMap hadm B Y‖ ≤
      (1 + 2 * (1 + r) * ‖J‖) * γ * ‖B‖ * ‖X - Y‖ := by
  have hγ0 : 0 ≤ γ := hadm.gamma_pos.le
  have hXn : ‖X‖ ≤ (1 + r) * ‖B‖ := norm_le_one_add_mul_norm_of_mem_closedBall hX
  have hYn : ‖Y‖ ≤ (1 + r) * ‖B‖ := norm_le_one_add_mul_norm_of_mem_closedBall hY
  have h1 : ‖generalMulRightΓ hadm B (X - Y)‖ ≤ γ * ‖B‖ * ‖X - Y‖ :=
    norm_generalMulRightΓ_le hadm B (X - Y)
  have h2 : ‖generalMulLeftΓ hadm X (J (X - Y))‖ ≤ ((1 + r) * ‖B‖) * ‖J‖ * (γ * ‖X - Y‖) :=
    (norm_generalMulLeftΓ_le hadm X (J (X - Y))).trans (by
      calc γ * ‖X‖ * ‖J (X - Y)‖
          ≤ γ * ((1 + r) * ‖B‖) * (‖J‖ * ‖X - Y‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hXn hγ0) (J.le_opNorm (X - Y))
              (norm_nonneg _) (mul_nonneg hγ0 (by positivity))
        _ = ((1 + r) * ‖B‖) * ‖J‖ * (γ * ‖X - Y‖) := by ring)
  have h3 : ‖generalMulLeftΓ hadm (X - Y) (J Y)‖ ≤ ((1 + r) * ‖B‖) * ‖J‖ * (γ * ‖X - Y‖) :=
    (norm_generalMulLeftΓ_le hadm (X - Y) (J Y)).trans (by
      calc γ * ‖X - Y‖ * ‖J Y‖
          ≤ γ * ‖X - Y‖ * (‖J‖ * ((1 + r) * ‖B‖)) :=
            mul_le_mul_of_nonneg_left
              ((J.le_opNorm Y).trans (mul_le_mul_of_nonneg_left hYn (norm_nonneg J)))
              (mul_nonneg hγ0 (norm_nonneg (X - Y)))
        _ = ((1 + r) * ‖B‖) * ‖J‖ * (γ * ‖X - Y‖) := by ring)
  rw [generalPhiMap_sub]
  have htri1 := norm_sub_le (generalMulRightΓ hadm B (X - Y) - generalMulLeftΓ hadm X (J (X - Y)))
    (generalMulLeftΓ hadm (X - Y) (J Y))
  have htri2 := norm_sub_le (generalMulRightΓ hadm B (X - Y)) (generalMulLeftΓ hadm X (J (X - Y)))
  have _ := hr
  linarith

theorem norm_generalPhiMap_sub_center_le (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U)
    {r : ℝ} (hr : 0 ≤ r) {X : U} (hX : X ∈ Metric.closedBall B (r * ‖B‖)) :
    ‖generalPhiMap hadm B X - B‖ ≤ (1 + (1 + r) * ‖J‖) * (1 + r) * γ * ‖B‖ ^ 2 := by
  have hγ0 : 0 ≤ γ := hadm.gamma_pos.le
  have hXn : ‖X‖ ≤ (1 + r) * ‖B‖ := norm_le_one_add_mul_norm_of_mem_closedBall hX
  have h1 : ‖generalMulRightΓ hadm B X‖ ≤ γ * ‖B‖ * ((1 + r) * ‖B‖) :=
    (norm_generalMulRightΓ_le hadm B X).trans
      (mul_le_mul_of_nonneg_left hXn (mul_nonneg hγ0 (norm_nonneg B)))
  have h2 : ‖generalMulLeftΓ hadm X (J X)‖ ≤ γ * ((1 + r) * ‖B‖) * (‖J‖ * ((1 + r) * ‖B‖)) :=
    (norm_generalMulLeftΓ_le hadm X (J X)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hXn hγ0)
        ((J.le_opNorm X).trans (mul_le_mul_of_nonneg_left hXn (norm_nonneg J)))
        (norm_nonneg _) (mul_nonneg hγ0 (mul_nonneg (by linarith) (norm_nonneg B))))
  have hsub : generalPhiMap hadm B X - B =
      generalMulRightΓ hadm B X - generalMulLeftΓ hadm X (J X) := by
    rw [generalPhiMap_def, add_sub_cancel_right]
  rw [hsub]
  calc ‖generalMulRightΓ hadm B X - generalMulLeftΓ hadm X (J X)‖
      ≤ ‖generalMulRightΓ hadm B X‖ + ‖generalMulLeftΓ hadm X (J X)‖ := norm_sub_le _ _
    _ ≤ γ * ‖B‖ * ((1 + r) * ‖B‖) + γ * ((1 + r) * ‖B‖) * (‖J‖ * ((1 + r) * ‖B‖)) :=
        add_le_add h1 h2
    _ = (1 + (1 + r) * ‖J‖) * (1 + r) * γ * ‖B‖ ^ 2 := by ring

theorem generalPhiMap_mem_closedBall_three (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U)
    (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) {X : U} (hX : X ∈ Metric.closedBall B (3 * ‖B‖)) :
    generalPhiMap hadm B X ∈ Metric.closedBall B (3 * ‖B‖) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h1 : (1 : ℝ) ≤ max 1 ‖J‖ := le_max_left 1 ‖J‖
  have h2 : ‖J‖ ≤ max 1 ‖J‖ := le_max_right 1 ‖J‖
  have hγB : 0 ≤ γ * ‖B‖ := mul_nonneg hadm.gamma_pos.le (norm_nonneg B)
  have hcoeff : (1 + (1 + 3) * ‖J‖) * (1 + 3) * γ * ‖B‖ ≤ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hγB]
  calc ‖generalPhiMap hadm B X - B‖
      ≤ (1 + (1 + 3) * ‖J‖) * (1 + 3) * γ * ‖B‖ ^ 2 :=
        norm_generalPhiMap_sub_center_le hadm B (by norm_num) hX
    _ = ((1 + (1 + 3) * ‖J‖) * (1 + 3) * γ * ‖B‖) * ‖B‖ := by ring
    _ ≤ 3 * ‖B‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg B)

/-- Restriction of `generalPhiMap hadm B` to $\mathcal{B}_3 \subseteq \mathfrak{U}$. -/
def generalPhiMapOnBall3 (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U)
    (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1)
    (X : Metric.closedBall B (3 * ‖B‖)) : Metric.closedBall B (3 * ‖B‖) :=
  ⟨generalPhiMap hadm B X.1, generalPhiMap_mem_closedBall_three hadm B hsmall X.2⟩

/-- Contraction Lipschitz constant $9 \gamma \max(1, \|J\|) \|B\|$ on $\mathcal{B}_3$. -/
def generalPhiBall3LipNNReal (J : U →L[ℂ] U) (B : U) {γ : ℝ} (hγ : 0 < γ) : ℝ≥0 :=
  ⟨9 * γ * max 1 ‖J‖ * ‖B‖, by positivity⟩

theorem contractingWith_generalPhiMapOnBall3 (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U)
    (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    ContractingWith (generalPhiBall3LipNNReal J B hadm.gamma_pos)
      (generalPhiMapOnBall3 hadm B hsmall) := by
  refine ⟨by exact_mod_cast hsmall, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro X Y
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  dsimp only [generalPhiMapOnBall3, generalPhiBall3LipNNReal]
  have h1 : (1 : ℝ) ≤ max 1 ‖J‖ := le_max_left 1 ‖J‖
  have h2 : ‖J‖ ≤ max 1 ‖J‖ := le_max_right 1 ‖J‖
  have hγB : 0 ≤ γ * ‖B‖ := mul_nonneg hadm.gamma_pos.le (norm_nonneg B)
  calc ‖generalPhiMap hadm B X.1 - generalPhiMap hadm B Y.1‖
      ≤ (1 + 2 * (1 + 3) * ‖J‖) * γ * ‖B‖ * ‖X.1 - Y.1‖ :=
        norm_generalPhiMap_sub_le hadm B (by norm_num) X.2 Y.2
    _ ≤ (9 * γ * max 1 ‖J‖ * ‖B‖) * ‖X.1 - Y.1‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg (X.1 - Y.1))

private instance instCompleteSpaceClosedBall3General [CompleteSpace U] (B : U) :
    CompleteSpace ↥(Metric.closedBall B (3 * ‖B‖)) :=
  Metric.isClosed_closedBall.completeSpace_coe

private instance instNonemptyClosedBall3General (B : U) :
    Nonempty ↥(Metric.closedBall B (3 * ‖B‖)) :=
  ⟨⟨B, Metric.mem_closedBall_self (by positivity)⟩⟩

/-- Unique fixed point of `generalPhiMap hadm B` in $\mathcal{B}_3 \subseteq \mathfrak{U}$. -/
def generalFixedPointBall3 [CompleteSpace U] (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U)
    (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) : U :=
  (ContractingWith.fixedPoint (generalPhiMapOnBall3 hadm B hsmall)
    (contractingWith_generalPhiMapOnBall3 hadm B hsmall)).1

theorem generalFixedPointBall3_mem_closedBall [CompleteSpace U]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    generalFixedPointBall3 hadm B hsmall ∈ Metric.closedBall B (3 * ‖B‖) :=
  (ContractingWith.fixedPoint (generalPhiMapOnBall3 hadm B hsmall)
    (contractingWith_generalPhiMapOnBall3 hadm B hsmall)).2

theorem generalPhiMap_generalFixedPointBall3 [CompleteSpace U]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    generalPhiMap hadm B (generalFixedPointBall3 hadm B hsmall) =
      generalFixedPointBall3 hadm B hsmall :=
  congrArg Subtype.val
    (ContractingWith.fixedPoint_isFixedPt (contractingWith_generalPhiMapOnBall3 hadm B hsmall))

theorem generalFixedPointBall3_unique [CompleteSpace U]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1)
    {X : U} (hX : X ∈ Metric.closedBall B (3 * ‖B‖)) (hfp : generalPhiMap hadm B X = X) :
    X = generalFixedPointBall3 hadm B hsmall := by
  have hsub : generalPhiMapOnBall3 hadm B hsmall ⟨X, hX⟩ = ⟨X, hX⟩ := Subtype.ext hfp
  exact congrArg Subtype.val
    ((contractingWith_generalPhiMapOnBall3 hadm B hsmall).fixedPoint_unique hsub)

theorem tendsto_iterate_zero_generalPhiMap [CompleteSpace U]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    Tendsto (fun n ↦ (generalPhiMap hadm B)^[n] 0) atTop
      (𝓝 (generalFixedPointBall3 hadm B hsmall)) := by
  have hB : B ∈ Metric.closedBall B (3 * ‖B‖) := Metric.mem_closedBall_self (by positivity)
  have ht := (contractingWith_generalPhiMapOnBall3 hadm B hsmall).tendsto_iterate_fixedPoint
    ⟨B, hB⟩
  have hval : Tendsto (fun n ↦ ((generalPhiMapOnBall3 hadm B hsmall)^[n] ⟨B, hB⟩).1) atTop
      (𝓝 (generalFixedPointBall3 hadm B hsmall)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ht
  have hiter : ∀ n : ℕ, ((generalPhiMapOnBall3 hadm B hsmall)^[n] ⟨B, hB⟩).1 =
      (generalPhiMap hadm B)^[n] B := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', generalPhiMapOnBall3, ih]
  have hshift : (fun n : ℕ ↦ (generalPhiMap hadm B)^[n + 1] 0) =
      fun n : ℕ ↦ ((generalPhiMapOnBall3 hadm B hsmall)^[n] ⟨B, hB⟩).1 := by
    ext n
    rw [hiter n, Function.iterate_succ_apply, generalPhiMap_zero]
  rw [← tendsto_add_atTop_iff_nat 1, hshift]
  exact hval

theorem norm_generalFixedPointBall3_le [CompleteSpace U]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    ‖generalFixedPointBall3 hadm B hsmall‖ ≤ 4 * ‖B‖ := by
  have h := norm_le_one_add_mul_norm_of_mem_closedBall
    (generalFixedPointBall3_mem_closedBall hadm B hsmall)
  linarith

theorem norm_generalFixedPointBall3_lt_inv_gamma [CompleteSpace U]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    ‖generalFixedPointBall3 hadm B hsmall‖ < 1 / γ := by
  have hle := norm_generalFixedPointBall3_le hadm B hsmall
  have h1 : (1 : ℝ) ≤ max 1 ‖J‖ := le_max_left 1 ‖J‖
  have hγB : 0 ≤ γ * ‖B‖ := mul_nonneg hadm.gamma_pos.le (norm_nonneg B)
  have h0 : 1 * (γ * ‖B‖) ≤ max 1 ‖J‖ * (γ * ‖B‖) := mul_le_mul_of_nonneg_right h1 hγB
  have h4 : γ * (4 * ‖B‖) < 1 := by linarith
  exact hle.trans_lt ((lt_div_iff₀' hadm.gamma_pos).mpr h4)

theorem intertwining_diff_eq_sub_generalPhiMap (hadm : IsGeneralAdmissibleTriple A ι J Γ γ)
    (B X : U) (x : A.domain) :
    subLinearMapPMap A (ι B) ⟨(1 + Γ X) (x : H), hadm.one_add_gamma_mem_domain X x⟩ -
      (1 + Γ X) (subLinearMapPMap A (ι (J X)) x) =
      ι (X - generalPhiMap hadm B X) x := by
  rw [subLinearMapPMap_apply, subLinearMapPMap_apply]
  have hadd : (⟨(1 + Γ X) (x : H), hadm.one_add_gamma_mem_domain X x⟩ : A.domain) =
      x + ⟨(Γ X) (x : H), hadm.gamma_apply_mem_domain X x⟩ := by
    ext; simp [add_apply]
  rw [hadd, A.map_add, map_add (ι B), eq_add_of_sub_eq' (hadm.comm_apply X x),
    ← generalMulRightΓ_apply hadm B X x, generalPhiMap_def]
  simp only [add_apply, one_apply_eq_self, map_sub, map_add, LinearMap.sub_apply,
    LinearMap.add_apply, ← generalMulLeftΓ_apply hadm X (J X) x]
  abel

theorem nonlocal_similarity_of_generalFixedPoint [CompleteSpace H]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) {B Xstar : U}
    (hfp : generalPhiMap hadm B Xstar = Xstar) (hX : ‖Xstar‖ < 1 / γ) :
    AreSimilarLinearPMaps (subLinearMapPMap A (ι B)) (subLinearMapPMap A (ι (J Xstar)))
      (hadm.similarityEquiv hX) := by
  refine ⟨fun u ↦ hadm.mem_domain_iff_similarityEquiv_symm hX u, fun x hx ↦ ?_⟩
  have hcongr : (⟨(hadm.similarityEquiv hX) (x : H), hx⟩ : A.domain) =
      ⟨(1 + Γ Xstar) (x : H), hadm.one_add_gamma_mem_domain Xstar x⟩ := by
    ext; simp
  rw [hcongr, IsGeneralAdmissibleTriple.similarityEquiv_apply, ← sub_eq_zero,
    intertwining_diff_eq_sub_generalPhiMap hadm B Xstar x, hfp, sub_self, map_zero,
    LinearMap.zero_apply]

/-- General Theorem 8 (lines 556–573) over any complex Banach subspace
$\mathfrak{U} \subseteq \mathfrak{L}_A(H)$: under $9\gamma\max(1, \|J\|)\|B\| < 1$,
$\Phi(X) = B\Gamma X - (\Gamma X)J X + B$ has a unique fixed point $X_*$ in
$\mathrm{closedBall}(B, 3\|B\|)$, found as the limit of simple iterations $X_0 = 0$, $X_{n+1} =
\Phi(X_n)$, and $I + \Gamma X_*$ is a similarity transform of $A - B$ into $A - J X_*$. -/
theorem theorem4_similarity_general [CompleteSpace H] [CompleteSpace U]
    (hadm : IsGeneralAdmissibleTriple A ι J Γ γ) (B : U) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    let Xstar := generalFixedPointBall3 hadm B hsmall
    let hXstar := norm_generalFixedPointBall3_lt_inv_gamma hadm B hsmall
    Xstar ∈ Metric.closedBall B (3 * ‖B‖) ∧
      generalPhiMap hadm B Xstar = Xstar ∧
      (∀ Y ∈ Metric.closedBall B (3 * ‖B‖), generalPhiMap hadm B Y = Y → Y = Xstar) ∧
      Tendsto (fun n ↦ (generalPhiMap hadm B)^[n] 0) atTop (𝓝 Xstar) ∧
      AreSimilarLinearPMaps (subLinearMapPMap A (ι B)) (subLinearMapPMap A (ι (J Xstar)))
        (hadm.similarityEquiv hXstar) ∧
      (subLinearMapPMap A (ι B)).spectrum = (subLinearMapPMap A (ι (J Xstar))).spectrum ∧
      (subLinearMapPMap A (ι B)).pointSpectrum =
        (subLinearMapPMap A (ι (J Xstar))).pointSpectrum ∧
      continuousSpectrum (subLinearMapPMap A (ι B)) =
        continuousSpectrum (subLinearMapPMap A (ι (J Xstar))) := by
  dsimp only
  have hfp := generalPhiMap_generalFixedPointBall3 hadm B hsmall
  have hXstar := norm_generalFixedPointBall3_lt_inv_gamma hadm B hsmall
  have hsim := nonlocal_similarity_of_generalFixedPoint hadm hfp hXstar
  exact ⟨generalFixedPointBall3_mem_closedBall hadm B hsmall,
    hfp,
    fun _ hY hYfp ↦ generalFixedPointBall3_unique hadm B hsmall hY hYfp,
    tendsto_iterate_zero_generalPhiMap hadm B hsmall,
    hsim,
    spectrum_eq_of_areSimilarLinearPMaps hsim,
    pointSpectrum_eq_of_areSimilarLinearPMaps hsim,
    continuousSpectrum_eq_of_areSimilarLinearPMaps hsim⟩

end GeneralFixedPoint

/-- The nonlinear similarity fixed-point operator
$\Phi(X) = B \Gamma X - (\Gamma X) J X + B$ on $B(H)$ from Theorem 8 (line 565). -/
def similarityPhiMap (B : H →L[ℂ] H) (J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (X : H →L[ℂ] H) : H →L[ℂ] H :=
  B.comp (Γ X) - (Γ X).comp (J X) + B

theorem similarityPhiMap_def (B : H →L[ℂ] H) (J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (X : H →L[ℂ] H) :
    similarityPhiMap B J Γ X = B.comp (Γ X) - (Γ X).comp (J X) + B := by rfl

@[simp] theorem similarityPhiMap_zero (B : H →L[ℂ] H) (J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) :
    similarityPhiMap B J Γ 0 = B := by
  simp [similarityPhiMap_def]

theorem similarityPhiMap_sub (B : H →L[ℂ] H) (J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (X Y : H →L[ℂ] H) :
    similarityPhiMap B J Γ X - similarityPhiMap B J Γ Y =
      B.comp (Γ (X - Y)) - (Γ X).comp (J (X - Y)) - (Γ (X - Y)).comp (J Y) := by
  rw [similarityPhiMap_def, similarityPhiMap_def, map_sub, map_sub, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  abel

theorem norm_similarityPhiMap_sub_le {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ r : ℝ}
    (hΓ : ‖Γ‖ ≤ γ) (hr : 0 ≤ r)
    {X Y : H →L[ℂ] H} (hX : X ∈ Metric.closedBall B (r * ‖B‖))
    (hY : Y ∈ Metric.closedBall B (r * ‖B‖)) :
    ‖similarityPhiMap B J Γ X - similarityPhiMap B J Γ Y‖ ≤
      (1 + 2 * (1 + r) * ‖J‖) * γ * ‖B‖ * ‖X - Y‖ := by
  have hγ0 : 0 ≤ γ := (norm_nonneg Γ).trans hΓ
  have hXn : ‖X‖ ≤ (1 + r) * ‖B‖ := norm_le_one_add_mul_norm_of_mem_closedBall hX
  have hYn : ‖Y‖ ≤ (1 + r) * ‖B‖ := norm_le_one_add_mul_norm_of_mem_closedBall hY
  have hΓXY : ‖Γ (X - Y)‖ ≤ γ * ‖X - Y‖ :=
    (Γ.le_opNorm (X - Y)).trans (mul_le_mul_of_nonneg_right hΓ (norm_nonneg (X - Y)))
  have h1 : ‖B.comp (Γ (X - Y))‖ ≤ ‖B‖ * (γ * ‖X - Y‖) :=
    (ContinuousLinearMap.opNorm_comp_le B (Γ (X - Y))).trans
      (mul_le_mul_of_nonneg_left hΓXY (norm_nonneg B))
  have h2 : ‖(Γ X).comp (J (X - Y))‖ ≤ ((1 + r) * ‖B‖) * ‖J‖ * (γ * ‖X - Y‖) :=
    (ContinuousLinearMap.opNorm_comp_le (Γ X) (J (X - Y))).trans (by
      calc ‖Γ X‖ * ‖J (X - Y)‖
          ≤ (γ * ((1 + r) * ‖B‖)) * (‖J‖ * ‖X - Y‖) :=
            mul_le_mul
              ((Γ.le_opNorm X).trans ((mul_le_mul_of_nonneg_right hΓ (norm_nonneg X)).trans
                (mul_le_mul_of_nonneg_left hXn hγ0)))
              (J.le_opNorm (X - Y)) (norm_nonneg _) (mul_nonneg hγ0 (by positivity))
        _ = ((1 + r) * ‖B‖) * ‖J‖ * (γ * ‖X - Y‖) := by ring)
  have h3 : ‖(Γ (X - Y)).comp (J Y)‖ ≤ ((1 + r) * ‖B‖) * ‖J‖ * (γ * ‖X - Y‖) :=
    (ContinuousLinearMap.opNorm_comp_le (Γ (X - Y)) (J Y)).trans (by
      calc ‖Γ (X - Y)‖ * ‖J Y‖
          ≤ (γ * ‖X - Y‖) * (‖J‖ * ((1 + r) * ‖B‖)) :=
            mul_le_mul hΓXY
              ((J.le_opNorm Y).trans (mul_le_mul_of_nonneg_left hYn (norm_nonneg J)))
              (norm_nonneg _) (mul_nonneg hγ0 (norm_nonneg (X - Y)))
        _ = ((1 + r) * ‖B‖) * ‖J‖ * (γ * ‖X - Y‖) := by ring)
  rw [similarityPhiMap_sub]
  have htri1 := norm_sub_le (B.comp (Γ (X - Y)) - (Γ X).comp (J (X - Y))) ((Γ (X - Y)).comp (J Y))
  have htri2 := norm_sub_le (B.comp (Γ (X - Y))) ((Γ X).comp (J (X - Y)))
  have _ := hr
  linarith

theorem norm_similarityPhiMap_sub_center_le {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ r : ℝ}
    (hΓ : ‖Γ‖ ≤ γ) (hr : 0 ≤ r)
    {X : H →L[ℂ] H} (hX : X ∈ Metric.closedBall B (r * ‖B‖)) :
    ‖similarityPhiMap B J Γ X - B‖ ≤ (1 + (1 + r) * ‖J‖) * (1 + r) * γ * ‖B‖ ^ 2 := by
  have hγ0 : 0 ≤ γ := (norm_nonneg Γ).trans hΓ
  have hXn : ‖X‖ ≤ (1 + r) * ‖B‖ := norm_le_one_add_mul_norm_of_mem_closedBall hX
  have hΓX : ‖Γ X‖ ≤ γ * ((1 + r) * ‖B‖) :=
    (Γ.le_opNorm X).trans ((mul_le_mul_of_nonneg_right hΓ (norm_nonneg X)).trans
      (mul_le_mul_of_nonneg_left hXn hγ0))
  have h1 : ‖B.comp (Γ X)‖ ≤ ‖B‖ * (γ * ((1 + r) * ‖B‖)) :=
    (ContinuousLinearMap.opNorm_comp_le B (Γ X)).trans
      (mul_le_mul_of_nonneg_left hΓX (norm_nonneg B))
  have h2 : ‖(Γ X).comp (J X)‖ ≤ (γ * ((1 + r) * ‖B‖)) * (‖J‖ * ((1 + r) * ‖B‖)) :=
    (ContinuousLinearMap.opNorm_comp_le (Γ X) (J X)).trans
      (mul_le_mul hΓX
        ((J.le_opNorm X).trans (mul_le_mul_of_nonneg_left hXn (norm_nonneg J)))
        (norm_nonneg _) (mul_nonneg hγ0 (mul_nonneg (by linarith) (norm_nonneg B))))
  have hsub : similarityPhiMap B J Γ X - B = B.comp (Γ X) - (Γ X).comp (J X) := by
    rw [similarityPhiMap_def, add_sub_cancel_right]
  rw [hsub]
  calc ‖B.comp (Γ X) - (Γ X).comp (J X)‖
      ≤ ‖B.comp (Γ X)‖ + ‖(Γ X).comp (J X)‖ := norm_sub_le _ _
    _ ≤ ‖B‖ * (γ * ((1 + r) * ‖B‖)) + (γ * ((1 + r) * ‖B‖)) * (‖J‖ * ((1 + r) * ‖B‖)) :=
        add_le_add h1 h2
    _ = (1 + (1 + r) * ‖J‖) * (1 + r) * γ * ‖B‖ ^ 2 := by ring

theorem similarityPhiMap_mem_closedBall {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ r : ℝ}
    (hΓ : ‖Γ‖ ≤ γ) (hr : 0 ≤ r)
    (hball : (1 + (1 + r) * ‖J‖) * (1 + r) * γ * ‖B‖ ≤ r)
    {X : H →L[ℂ] H} (hX : X ∈ Metric.closedBall B (r * ‖B‖)) :
    similarityPhiMap B J Γ X ∈ Metric.closedBall B (r * ‖B‖) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc ‖similarityPhiMap B J Γ X - B‖
      ≤ (1 + (1 + r) * ‖J‖) * (1 + r) * γ * ‖B‖ ^ 2 :=
        norm_similarityPhiMap_sub_center_le hΓ hr hX
    _ = ((1 + (1 + r) * ‖J‖) * (1 + r) * γ * ‖B‖) * ‖B‖ := by ring
    _ ≤ r * ‖B‖ := mul_le_mul_of_nonneg_right hball (norm_nonneg B)

/-- At any fixed point $X_* = \Phi(X_*)$ satisfying $J((\Gamma X_*)(J X_*)) = 0$, applying $J$
yields $J X_* = J(B \Gamma X_*) + J B$ (Section 4/5, line 696). -/
theorem diag_fixedPoint_similarityPhiMap {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {Xstar : H →L[ℂ] H}
    (hJΓJ : J ((Γ Xstar).comp (J Xstar)) = 0)
    (hfp : similarityPhiMap B J Γ Xstar = Xstar) :
    J Xstar = J (B.comp (Γ Xstar)) + J B := by
  have hJ := congrArg J hfp.symm
  rw [similarityPhiMap_def, map_add, map_sub, hJΓJ, sub_zero] at hJ
  exact hJ

/-- At any fixed point $X_* = \Phi(X_*)$ satisfying $J((\Gamma X_*)(J X_*)) = 0$, the
second-order diagonal residual satisfies $J(X_* - B - B \Gamma B) = J(B \Gamma(X_* - B))$
(Section 6, line 782). -/
theorem diag_sub_second_iter_similarityPhiMap {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {Xstar : H →L[ℂ] H}
    (hJΓJ : J ((Γ Xstar).comp (J Xstar)) = 0)
    (hfp : similarityPhiMap B J Γ Xstar = Xstar) :
    J (Xstar - B - B.comp (Γ B)) = J (B.comp (Γ (Xstar - B))) := by
  rw [map_sub, map_sub, diag_fixedPoint_similarityPhiMap hJΓJ hfp, add_sub_cancel_right,
    ← map_sub, ← ContinuousLinearMap.comp_sub, ← map_sub]

theorem one_add_gamma_apply_mem_domain {A : H →ₗ.[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hadm : IsAdmissibleTriple A J Γ γ) (X : H →L[ℂ] H) (x : A.domain) :
    (1 + Γ X) (x : H) ∈ A.domain :=
  hadm.one_add_gamma_mem_domain X x

/-- Fundamental operator intertwining identity for an admissible triple $(A, J, \Gamma)$:
$((A - B)(I + \Gamma X) - (I + \Gamma X)(A - J X)) x = (X - \Phi(X)) x$. -/
theorem intertwining_diff_eq_sub_similarityPhiMap {A : H →ₗ.[ℂ] H} (B : H →L[ℂ] H)
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hadm : IsAdmissibleTriple A J Γ γ) (X : H →L[ℂ] H) (x : A.domain) :
    subBoundedLinearPMap A B ⟨(1 + Γ X) (x : H), one_add_gamma_apply_mem_domain hadm X x⟩ -
      (1 + Γ X) (subBoundedLinearPMap A (J X) x) =
      (X - similarityPhiMap B J Γ X) (x : H) := by
  rw [subBoundedLinearPMap_apply, subBoundedLinearPMap_apply]
  have hadd : (⟨(1 + Γ X) (x : H), one_add_gamma_apply_mem_domain hadm X x⟩ : A.domain) =
      x + ⟨(Γ X) (x : H), hadm.gamma_apply_mem_domain X x⟩ := by
    ext; simp [add_apply]
  rw [hadd, A.map_add, eq_add_of_sub_eq' (hadm.comm_apply X x), similarityPhiMap_def]
  simp only [Submodule.coe_add, add_apply, sub_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, map_sub, map_add]
  abel

theorem intertwining_of_fixedPoint_similarityPhiMap {A : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hadm : IsAdmissibleTriple A J Γ γ) {Xstar : H →L[ℂ] H}
    (hfp : similarityPhiMap B J Γ Xstar = Xstar) (x : A.domain) :
    subBoundedLinearPMap A B ⟨(1 + Γ Xstar) (x : H), one_add_gamma_apply_mem_domain hadm Xstar x⟩ =
      (1 + Γ Xstar) (subBoundedLinearPMap A (J Xstar) x) := by
  rw [← sub_eq_zero, intertwining_diff_eq_sub_similarityPhiMap B hadm Xstar x, hfp, sub_self,
    zero_apply]

/-- Theorem 8 (lines 556–573): for any fixed point $X_*$ of `similarityPhiMap`
satisfying $\|X_*\| < 1 / \gamma$, $U = I + \Gamma X_* : H \simeq_L H$ is a similarity transform
of $A - B$ into $A - J X_*$. -/
theorem nonlocal_similarity_of_fixedPoint [CompleteSpace H] {A : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hadm : IsAdmissibleTriple A J Γ γ) {Xstar : H →L[ℂ] H}
    (hfp : similarityPhiMap B J Γ Xstar = Xstar) (hX : ‖Xstar‖ < 1 / γ) :
    AreSimilarLinearPMaps (subBoundedLinearPMap A B) (subBoundedLinearPMap A (J Xstar))
      (hadm.similarityEquiv hX) := by
  refine ⟨fun u ↦ hadm.mem_domain_iff_similarityEquiv_symm hX u, fun x hx ↦ ?_⟩
  have hcongr : (⟨(hadm.similarityEquiv hX) (x : H), hx⟩ : A.domain) =
      ⟨(1 + Γ Xstar) (x : H), one_add_gamma_apply_mem_domain hadm Xstar x⟩ := by
    ext; simp
  rw [hcongr, IsAdmissibleTriple.similarityEquiv_apply]
  exact intertwining_of_fixedPoint_similarityPhiMap hadm hfp x

theorem isSimilarLinearPMap_of_fixedPoint [CompleteSpace H] {A : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hadm : IsAdmissibleTriple A J Γ γ) {Xstar : H →L[ℂ] H}
    (hfp : similarityPhiMap B J Γ Xstar = Xstar) (hX : ‖Xstar‖ < 1 / γ) :
    IsSimilarLinearPMap (subBoundedLinearPMap A B) (subBoundedLinearPMap A (J Xstar)) :=
  ⟨hadm.similarityEquiv hX, nonlocal_similarity_of_fixedPoint hadm hfp hX⟩

theorem spectrum_subBoundedLinearPMap_eq_of_fixedPoint [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hadm : IsAdmissibleTriple A J Γ γ) {Xstar : H →L[ℂ] H}
    (hfp : similarityPhiMap B J Γ Xstar = Xstar) (hX : ‖Xstar‖ < 1 / γ) :
    (subBoundedLinearPMap A B).spectrum = (subBoundedLinearPMap A (J Xstar)).spectrum :=
  spectrum_eq_of_areSimilarLinearPMaps (nonlocal_similarity_of_fixedPoint hadm hfp hX)

theorem pointSpectrum_subBoundedLinearPMap_eq_of_fixedPoint [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hadm : IsAdmissibleTriple A J Γ γ) {Xstar : H →L[ℂ] H}
    (hfp : similarityPhiMap B J Γ Xstar = Xstar) (hX : ‖Xstar‖ < 1 / γ) :
    (subBoundedLinearPMap A B).pointSpectrum = (subBoundedLinearPMap A (J Xstar)).pointSpectrum :=
  pointSpectrum_eq_of_areSimilarLinearPMaps (nonlocal_similarity_of_fixedPoint hadm hfp hX)

theorem continuousSpectrum_subBoundedLinearPMap_eq_of_fixedPoint [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hadm : IsAdmissibleTriple A J Γ γ) {Xstar : H →L[ℂ] H}
    (hfp : similarityPhiMap B J Γ Xstar = Xstar) (hX : ‖Xstar‖ < 1 / γ) :
    continuousSpectrum (subBoundedLinearPMap A B) =
      continuousSpectrum (subBoundedLinearPMap A (J Xstar)) :=
  continuousSpectrum_eq_of_areSimilarLinearPMaps (nonlocal_similarity_of_fixedPoint hadm hfp hX)

theorem similarityPhiMap_mem_closedBall_three {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1)
    {X : H →L[ℂ] H} (hX : X ∈ Metric.closedBall B (3 * ‖B‖)) :
    similarityPhiMap B J Γ X ∈ Metric.closedBall B (3 * ‖B‖) := by
  refine similarityPhiMap_mem_closedBall hΓ (by norm_num) ?_ hX
  have h1 : (1 : ℝ) ≤ max 1 ‖J‖ := le_max_left 1 ‖J‖
  have h2 : ‖J‖ ≤ max 1 ‖J‖ := le_max_right 1 ‖J‖
  have hγB : 0 ≤ γ * ‖B‖ := mul_nonneg hγ.le (norm_nonneg B)
  nlinarith [mul_le_mul_of_nonneg_right h2 hγB]

/-- Restriction of `similarityPhiMap B J Γ` to the closed ball $\mathcal{B}_3$. -/
def similarityPhiMapOnBall3 {B : H →L[ℂ] H} {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1)
    (X : Metric.closedBall B (3 * ‖B‖)) : Metric.closedBall B (3 * ‖B‖) :=
  ⟨similarityPhiMap B J Γ X.1, similarityPhiMap_mem_closedBall_three hγ hΓ hsmall X.2⟩

/-- Contraction Lipschitz constant $9 \gamma \max(1, \|J\|) \|B\|$ on $\mathcal{B}_3$. -/
def similarityPhiBall3LipNNReal (B : H →L[ℂ] H) (J : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    {γ : ℝ} (hγ : 0 < γ) : ℝ≥0 :=
  ⟨9 * γ * max 1 ‖J‖ * ‖B‖, by positivity⟩

theorem contractingWith_similarityPhiMapOnBall3 {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    ContractingWith (similarityPhiBall3LipNNReal B J hγ)
      (similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall) := by
  refine ⟨by exact_mod_cast hsmall, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro X Y
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  dsimp only [similarityPhiMapOnBall3, similarityPhiBall3LipNNReal]
  have h1 : (1 : ℝ) ≤ max 1 ‖J‖ := le_max_left 1 ‖J‖
  have h2 : ‖J‖ ≤ max 1 ‖J‖ := le_max_right 1 ‖J‖
  have hγB : 0 ≤ γ * ‖B‖ := mul_nonneg hγ.le (norm_nonneg B)
  calc ‖similarityPhiMap B J Γ X.1 - similarityPhiMap B J Γ Y.1‖
      ≤ (1 + 2 * (1 + 3) * ‖J‖) * γ * ‖B‖ * ‖X.1 - Y.1‖ :=
        norm_similarityPhiMap_sub_le (J := J) hΓ (by norm_num) X.2 Y.2
    _ ≤ (9 * γ * max 1 ‖J‖ * ‖B‖) * ‖X.1 - Y.1‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg (X.1 - Y.1))

private instance instCompleteSpaceClosedBall3 [CompleteSpace H] (B : H →L[ℂ] H) :
    CompleteSpace ↥(Metric.closedBall B (3 * ‖B‖)) :=
  Metric.isClosed_closedBall.completeSpace_coe

private instance instNonemptyClosedBall3 (B : H →L[ℂ] H) :
    Nonempty ↥(Metric.closedBall B (3 * ‖B‖)) :=
  ⟨⟨B, Metric.mem_closedBall_self (by positivity)⟩⟩

/-- The unique fixed point $X_* \in \mathcal{B}_3 = \mathrm{closedBall}(B, 3\|B\|)$ of
`similarityPhiMap B J Γ` obtained by Banach's contraction mapping theorem. -/
def similarityFixedPointBall3 [CompleteSpace H] {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    H →L[ℂ] H :=
  (ContractingWith.fixedPoint (similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall)
    (contractingWith_similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall)).1

theorem similarityFixedPointBall3_mem_closedBall [CompleteSpace H] {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    similarityFixedPointBall3 (Γ := Γ) hγ hΓ hsmall ∈ Metric.closedBall B (3 * ‖B‖) :=
  (ContractingWith.fixedPoint (similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall)
    (contractingWith_similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall)).2

theorem similarityPhiMap_similarityFixedPointBall3 [CompleteSpace H] {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    similarityPhiMap B J Γ (similarityFixedPointBall3 (Γ := Γ) hγ hΓ hsmall) =
      similarityFixedPointBall3 (Γ := Γ) hγ hΓ hsmall :=
  congrArg Subtype.val
    (ContractingWith.fixedPoint_isFixedPt
      (contractingWith_similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall))

theorem similarityFixedPointBall3_unique [CompleteSpace H] {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1)
    {X : H →L[ℂ] H} (hX : X ∈ Metric.closedBall B (3 * ‖B‖))
    (hfp : similarityPhiMap B J Γ X = X) :
    X = similarityFixedPointBall3 (Γ := Γ) hγ hΓ hsmall := by
  have hsub : similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall ⟨X, hX⟩ = ⟨X, hX⟩ :=
    Subtype.ext hfp
  exact congrArg Subtype.val
    ((contractingWith_similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall).fixedPoint_unique hsub)

theorem tendsto_iterate_zero_similarityPhiMap [CompleteSpace H] {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    Tendsto (fun n ↦ (similarityPhiMap B J Γ)^[n] 0) atTop
      (𝓝 (similarityFixedPointBall3 (Γ := Γ) hγ hΓ hsmall)) := by
  have hB : B ∈ Metric.closedBall B (3 * ‖B‖) := Metric.mem_closedBall_self (by positivity)
  have ht := (contractingWith_similarityPhiMapOnBall3 (Γ :=
    Γ) hγ hΓ hsmall).tendsto_iterate_fixedPoint
    ⟨B, hB⟩
  have hval : Tendsto (fun n ↦ ((similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall)^[n] ⟨B, hB⟩).1)
      atTop (𝓝 (similarityFixedPointBall3 (Γ := Γ) hγ hΓ hsmall)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ht
  have hiter : ∀ n : ℕ, ((similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall)^[n] ⟨B, hB⟩).1 =
      (similarityPhiMap B J Γ)^[n] B := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', similarityPhiMapOnBall3, ih]
  have hshift : (fun n : ℕ ↦ (similarityPhiMap B J Γ)^[n + 1] 0) =
      fun n : ℕ ↦ ((similarityPhiMapOnBall3 (Γ := Γ) hγ hΓ hsmall)^[n] ⟨B, hB⟩).1 := by
    ext n
    rw [hiter n, Function.iterate_succ_apply, similarityPhiMap_zero]
  rw [← tendsto_add_atTop_iff_nat 1, hshift]
  exact hval

theorem norm_similarityFixedPointBall3_le [CompleteSpace H] {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    ‖similarityFixedPointBall3 (Γ := Γ) hγ hΓ hsmall‖ ≤ 4 * ‖B‖ := by
  have h := norm_le_one_add_mul_norm_of_mem_closedBall
    (similarityFixedPointBall3_mem_closedBall (Γ := Γ) hγ hΓ hsmall)
  linarith

theorem norm_similarityFixedPointBall3_lt_inv_gamma [CompleteSpace H] {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    ‖similarityFixedPointBall3 (Γ := Γ) hγ hΓ hsmall‖ < 1 / γ := by
  have hle := norm_similarityFixedPointBall3_le (Γ := Γ) hγ hΓ hsmall
  have h1 : (1 : ℝ) ≤ max 1 ‖J‖ := le_max_left 1 ‖J‖
  have hγB : 0 ≤ γ * ‖B‖ := mul_nonneg hγ.le (norm_nonneg B)
  have h0 : 1 * (γ * ‖B‖) ≤ max 1 ‖J‖ * (γ * ‖B‖) := mul_le_mul_of_nonneg_right h1 hγB
  have h4 : γ * (4 * ‖B‖) < 1 := by linarith
  exact hle.trans_lt ((lt_div_iff₀' hγ).mpr h4)

/-- Complete $B(H)$-specialized statement of Theorem 8 (lines 556–573):
under an admissible triple $(A, J, \Gamma)$ with $9\gamma\max(1, \|J\|)\|B\| < 1$,
$\Phi(X) = B\Gamma X - (\Gamma X)J X + B$ has a unique fixed point $X_*$ in
$\mathcal{B}_3 = \{X : \|X - B\| \le 3\|B\|\}$, attained as the limit of simple iterations
$X_0 = 0, X_{n+1} = \Phi(X_n)$, and $I + \Gamma X_*$ is a similarity transform of $A - B$ into
$A - J X_*$, whence $\sigma$, $\sigma_p$, and $\sigma_c$ coincide. -/
theorem theorem4_similarity_on_ball3 [CompleteSpace H] {A : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hadm : IsAdmissibleTriple A J Γ γ) (hsmall : 9 * γ * max 1 ‖J‖ * ‖B‖ < 1) :
    let Xstar := similarityFixedPointBall3 (Γ := Γ) hadm.gamma_pos hadm.norm_gamma_le hsmall
    let hXstar := norm_similarityFixedPointBall3_lt_inv_gamma
      (Γ := Γ) hadm.gamma_pos hadm.norm_gamma_le hsmall
    Xstar ∈ Metric.closedBall B (3 * ‖B‖) ∧
      similarityPhiMap B J Γ Xstar = Xstar ∧
      (∀ Y ∈ Metric.closedBall B (3 * ‖B‖), similarityPhiMap B J Γ Y = Y → Y = Xstar) ∧
      Tendsto (fun n ↦ (similarityPhiMap B J Γ)^[n] 0) atTop (𝓝 Xstar) ∧
      AreSimilarLinearPMaps (subBoundedLinearPMap A B) (subBoundedLinearPMap A (J Xstar))
        (hadm.similarityEquiv hXstar) ∧
      (subBoundedLinearPMap A B).spectrum = (subBoundedLinearPMap A (J Xstar)).spectrum ∧
      (subBoundedLinearPMap A B).pointSpectrum =
        (subBoundedLinearPMap A (J Xstar)).pointSpectrum ∧
      continuousSpectrum (subBoundedLinearPMap A B) =
        continuousSpectrum (subBoundedLinearPMap A (J Xstar)) := by
  dsimp only
  have hfp := similarityPhiMap_similarityFixedPointBall3
    (Γ := Γ) hadm.gamma_pos hadm.norm_gamma_le hsmall
  have hXstar := norm_similarityFixedPointBall3_lt_inv_gamma
    (Γ := Γ) hadm.gamma_pos hadm.norm_gamma_le hsmall
  have hsim := nonlocal_similarity_of_fixedPoint hadm hfp hXstar
  exact ⟨similarityFixedPointBall3_mem_closedBall
      (Γ := Γ) hadm.gamma_pos hadm.norm_gamma_le hsmall,
    hfp,
    fun _ hY hYfp ↦
      similarityFixedPointBall3_unique
        (Γ := Γ) hadm.gamma_pos hadm.norm_gamma_le hsmall hY hYfp,
    tendsto_iterate_zero_similarityPhiMap (Γ := Γ) hadm.gamma_pos hadm.norm_gamma_le hsmall,
    hsim,
    spectrum_eq_of_areSimilarLinearPMaps hsim,
    pointSpectrum_eq_of_areSimilarLinearPMaps hsim,
    continuousSpectrum_eq_of_areSimilarLinearPMaps hsim⟩

theorem similarityPhiMap_mem_closedBall_one {B : H →L[ℂ] H}
    {J Γ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} {γ : ℝ}
    (hγ : 0 < γ) (hΓ : ‖Γ‖ ≤ γ) (hsmall : 6 * γ * max 1 ‖J‖ * ‖B‖ < 1)
    {X : H →L[ℂ] H} (hX : X ∈ Metric.closedBall B (1 * ‖B‖)) :
    similarityPhiMap B J Γ X ∈ Metric.closedBall B (1 * ‖B‖) := by
  refine similarityPhiMap_mem_closedBall hΓ (by norm_num) ?_ hX
  have h1 : (1 : ℝ) ≤ max 1 ‖J‖ := le_max_left 1 ‖J‖
  have h2 : ‖J‖ ≤ max 1 ‖J‖ := le_max_right 1 ‖J‖
  have hγB : 0 ≤ γ * ‖B‖ := mul_nonneg hγ.le (norm_nonneg B)
  nlinarith [mul_le_mul_of_nonneg_right h2 hγB]

end FixedPointAndSimilarity

end Papers.arxiv_2606_21263
