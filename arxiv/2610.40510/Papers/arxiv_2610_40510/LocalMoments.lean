module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Section 5.1 (Definition 5.4 and Lemma 5.5(1)–(2)) and Appendix D.3
(Proof of Lemma 5.5(1)–(2)).
-/

public import Papers.arxiv_2610_40510.GraphTruncationCore
public import Papers.arxiv_2610_40510.MomentBoundsAsymp

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Local Moment Asymptotics and Paired Rate Gap (Definition 5.4 and Lemma 5.5(1)–(2))

Formalization of Definition 5.4 (`def:local-second-moment`) and Parts (1)–(2) of Lemma 5.5
(`lem:local-profile-moments`) of Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2).

## Main declarations

* `BetheKernel.pullback`, `openOverlapBox`, `pairedBetheRate`, `pairedBetheRateEReal`,
  `tensorCenteredKernel`, `kroneckerCenteredKernel`:
  alphabet pullback, open overlap boxes around `π(t) ⊗ π(t)`, paired Bethe rate function `Φ_{s,u}`
  (Definition 5.4), and centered tensor-product operators `R_z ⊗ R_w` and `K₁ ⊗ K₂ - J₁ ⊗ J₂`.
* `cmFirstMomentOnSet_eq_sum_fixedDensityWeight`,
  `cmLocalSecondMoment_eq_sum_fixedDensityWeight`:
  exact bridge identities rewriting restricted first moments and `cmLocalSecondMoment` as box sums
  of `fixedDensityWeight`.
* `det_one_sub_kroneckerCenteredKernel`, `det_paired_centeredKernel_eq`:
  algebraic tensor-product determinant factorization
  `det(I - c R^{(2)}) = det(I - c R₁) det(I - c R₂) det(I - c (R₁ ⊗ R₂))` over any commutative
  ring, specialized to `BetheKernel` over `ℂ`.
* `lem_first_moment_asymp`:
  locally uniform convergence `a_n(z) → det(I - (d - 1) R_z)^{-1/2}` on a complex disk `ball t r₀`
  with holomorphic nowhere-zero limit having positive real part, plus eventual nonvanishing of
  `a_n(z)` on compact subsets.
* `LocalProfileMomentsProp`, `lem_local_profile_moments_part1_part2`,
  `lem_local_profile_moments_of_nonpos`:
  **Lemma 5.5(1)–(2)** for general Bethe kernels on arbitrary finite nonempty spin spaces `Ω`:
  locally uniform first-moment convergence on `D₀`, locally uniform normalized paired local
  second-moment convergence to `det(I - (d - 1)(R_z ⊗ R_w))^{-1/2}` on `D₀ ×ˢ D₀`, and the paired
  local quadratic rate gap on `B`.
* `lem_local_profile_moments_hardcore`, `lem_local_profile_moments_potts`:
  explicit specializations to `hardcoreKernel d` (`d ≥ 3`, `α ∈ (0, 1/2)`) and
  `pottsKernel d q` (`d ≥ 3`, `q ≥ 2`, `β ∈ [0, 1]`).
-/

public section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset Matrix

namespace Papers.arxiv_2610_40510

/-! ### 1. Alphabet Pullback, Overlap Boxes, Paired Local Second Moment, and Definition 5.4 -/

section OverlapAndPairedDefs

/-- Pullback of a `BetheKernel Ω` along an equivalence `e : Ω' ≃ Ω`. -/
@[expose] def BetheKernel.pullback {Ω Ω' : Type*} (bk : BetheKernel Ω) (e : Ω' ≃ Ω) :
    BetheKernel Ω' where
  P z a b := bk.P z (e a) (e b)
  P_symm z a b := bk.P_symm z (e a) (e b)
  φ := bk.φ

theorem BetheKernel.pullback_π {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (bk : BetheKernel Ω) (e : Ω' ≃ Ω) (z : ℂ) (a : Ω') :
    (bk.pullback e).π z a = bk.π z (e a) := by
  simpa [BetheKernel.π, BetheKernel.pullback] using e.sum_comp (bk.P z (e a))

theorem BetheKernel.pullback_M {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (bk : BetheKernel Ω) (e : Ω' ≃ Ω) (z : ℂ) (a b : Ω') :
    (bk.pullback e).M z a b = bk.M z (e a) (e b) := by
  rw [BetheKernel.M, bk.pullback_π, bk.pullback_π]; rfl

theorem BetheKernel.pullback_K {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (bk : BetheKernel Ω) (e : Ω' ≃ Ω) (z : ℂ) (a b : Ω') :
    (bk.pullback e).K z a b = bk.K z (e a) (e b) := by
  rw [BetheKernel.K, bk.pullback_π]; rfl

theorem BetheKernel.pullback_RMat {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (bk : BetheKernel Ω) (e : Ω' ≃ Ω) (z : ℂ) :
    (bk.pullback e).RMat z = (bk.RMat z).submatrix e e := by
  ext a b
  simp [BetheKernel.RMat, BetheKernel.KMat, BetheKernel.JMat, bk.pullback_K, bk.pullback_π]

theorem isNonconstantEigenvalue_pullback_iff {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (bk : BetheKernel Ω) (e : Ω' ≃ Ω) (z κ : ℂ) :
    IsNonconstantEigenvalue (bk.pullback e) z κ ↔ IsNonconstantEigenvalue bk z κ := by
  constructor
  · rintro ⟨v, hv0, hvorth, hveig⟩
    refine ⟨v ∘ e.symm, fun h0 ↦ hv0 (funext fun a ↦ by simpa using congrFun h0 (e a)), ?_,
      fun a ↦ ?_⟩
    · rw [← e.sum_comp]; simpa [Function.comp, bk.pullback_π] using hvorth
    · rw [← e.sum_comp]
      have h' := hveig (e.symm a)
      simp only [bk.pullback_K, Equiv.apply_symm_apply] at h'
      simpa [Function.comp] using h'
  · rintro ⟨v, hv0, hvorth, hveig⟩
    refine ⟨v ∘ e, fun h0 ↦ hv0 (funext fun a ↦ by simpa using congrFun h0 (e.symm a)), ?_,
      fun a ↦ ?_⟩
    · simp only [Function.comp, bk.pullback_π]
      exact (e.sum_comp fun b ↦ bk.π z b * v b).trans hvorth
    · simp only [Function.comp, bk.pullback_K]
      exact (e.sum_comp fun b ↦ bk.K z (e a) b * v b).trans (hveig (e a))

theorem strictKS_pullback_iff {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (bk : BetheKernel Ω) (e : Ω' ≃ Ω) (d : ℕ) (t : ℝ) :
    StrictKS (bk.pullback e) d t ↔ StrictKS bk d t := by
  simp only [StrictKS, isNonconstantEigenvalue_pullback_iff]

theorem cmFirstMoment_pullback (d n : ℕ) {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (bk : BetheKernel Ω) (e : Ω' ≃ Ω) (z : ℂ) :
    cmFirstMoment d n (bk.pullback e) z = cmFirstMoment d n bk z := by
  unfold cmFirstMoment
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only; unfold normPartitionFnPairing
  let φ : (Fin n → Ω') ≃ (Fin n → Ω) := Equiv.arrowCongr (Equiv.refl (Fin n)) e
  rw [← φ.sum_comp (normConfigWeightPairing bk g z)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [normConfigWeightPairing, φ, Equiv.arrowCongr_apply, Equiv.refl_symm, bk.pullback_π]
  congr 1
  refine Finset.prod_congr rfl fun edge _ ↦ ?_
  induction edge using Sym2.ind with
  | _ x y => exact bk.pullback_M e z (τ x.1) (τ y.1)

/-- Open overlap box `B ⊆ (Ω → Ω → ℝ)` defined by coordinate bounds `a < ρ_{e₂(i)} < b` on the
first `k₂` paired spin states (Section 4.3, `eq:local-second-moment-sum`). -/
@[expose] def openOverlapBox {Ω : Type*} {k₂ : ℕ} (e₂ : Fin (k₂ + 1) ≃ Ω × Ω)
    (a b : Fin k₂ → ℝ) : Set (Ω → Ω → ℝ) :=
  {ρ | (fun i : Fin k₂ ↦ ρ (e₂ i.castSucc).1 (e₂ i.castSucc).2) ∈ openBox a b}

/-- Real-valued paired Bethe rate function `Φ_{s,u}(ρ, Q)` on `Ω × Ω` (Definition 5.4):
`(d - 1) D_KL(ρ ‖ π₁ ⊗ π₂) - (d / 2) D_KL(Q ‖ P₁ ⊗ P₂)`. -/
@[expose] noncomputable def pairedBetheRate {Ω : Type*} [Fintype Ω] (d : ℕ)
    (π₁ π₂ : Ω → ℝ) (P₁ P₂ : Ω → Ω → ℝ)
    (ρ : Ω × Ω → ℝ) (Q : Ω × Ω → Ω × Ω → ℝ) : ℝ :=
  profileBetheRate d (fun p ↦ π₁ p.1 * π₂ p.2) (fun p q ↦ P₁ p.1 q.1 * P₂ p.2 q.2) ρ Q

/-- Extended-real paired Bethe rate function `Φ_{s,u}(ρ, Q) ∈ EReal` (Definition 5.4), equal to `⊥`
whenever `Q` assigns positive mass to a zero entry of `P₁ ⊗ P₂`. -/
@[expose] noncomputable def pairedBetheRateEReal {Ω : Type*} [Fintype Ω] (d : ℕ)
    (π₁ π₂ : Ω → ℝ) (P₁ P₂ : Ω → Ω → ℝ)
    (ρ : Ω × Ω → ℝ) (Q : Ω × Ω → Ω × Ω → ℝ) : EReal :=
  profileBetheRateEReal d (fun p ↦ π₁ p.1 * π₂ p.2) (fun p q ↦ P₁ p.1 q.1 * P₂ p.2 q.2) ρ Q

/-- Tensor-product centered broadcasting matrix `R_z ⊗ R_w` on `Ω × Ω`. -/
@[expose] noncomputable def tensorCenteredKernel {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (z w : ℂ) : Matrix (Ω × Ω) (Ω × Ω) ℂ :=
  pairedEdgeMatrix (bk.RMat z) (bk.RMat w)

/-- Paired centered broadcasting matrix `R^{(2)} = K₁ ⊗ K₂ - J₁ ⊗ J₂` on `Ω × Ω` over an arbitrary
commutative ring `R`. -/
@[expose] def kroneckerCenteredKernel {Ω R : Type*} [CommRing R]
    (π₁ π₂ : Ω → R) (K₁ K₂ : Matrix Ω Ω R) : Matrix (Ω × Ω) (Ω × Ω) R :=
  Matrix.of fun p q ↦ K₁ p.1 q.1 * K₂ p.2 q.2 - π₁ q.1 * π₂ q.2

/-- Exact box-sum identity bridging `cmFirstMomentOnSet` to `fixedDensityWeight` over
`boxVertexCounts`. -/
theorem cmFirstMomentOnSet_eq_sum_fixedDensityWeight {k : ℕ} (d n : ℕ)
    (bk : BetheKernel (Fin (k + 1))) (a₁ b₁ : Fin k → ℝ) (z : ℂ) :
    let P₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.of (bk.P z)
    cmFirstMomentOnSet d n (k + 1) bk {ρ | headCoords ρ ∈ openBox a₁ b₁} z =
      ∑ v ∈ boxVertexCounts a₁ b₁ n,
        fixedDensityWeight n d v (vertexMarginal P₁) (symmNormInteraction P₁)
          (symmNormInteraction_symm P₁) := by
  classical
  intro P₁
  have hP₁_symm : P₁.IsSymm := by ext i j; exact bk.P_symm z j i
  have hπ : vertexMarginal P₁ = bk.π z := rfl
  have hM : symmNormInteraction P₁ = bk.M z := funext fun i ↦ funext fun j ↦
    (symmNormInteraction_eq_of_isSymm hP₁_symm i j).trans rfl
  rw [sum_fixedDensityWeight_boxVertexCounts_eq n d a₁ b₁ (vertexMarginal P₁)
    (symmNormInteraction P₁) (symmNormInteraction_symm P₁)]
  unfold cmFirstMomentOnSet cmMeasure
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  refine Finset.sum_congr ?_ fun σ _ ↦ ?_
  · ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  · simp only [normConfigWeightPairing, pairingEdgeWeight, hπ, hM]; rfl

/-- Exact box-sum identity bridging `cmLocalSecondMoment` on an `openOverlapBox` to
`fixedDensityWeight` over `boxVertexCounts` for the paired edge matrix `P(z) ⊗ P(w)`. -/
theorem cmLocalSecondMoment_eq_sum_fixedDensityWeight {k₂ : ℕ} (d n : ℕ)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (bk : BetheKernel Ω)
    (e₂ : Fin (k₂ + 1) ≃ Ω × Ω) (a b : Fin k₂ → ℝ) (z w : ℂ) :
    let P₂ : Matrix (Fin (k₂ + 1)) (Fin (k₂ + 1)) ℂ :=
      (pairedEdgeMatrix (Matrix.of (bk.P z)) (Matrix.of (bk.P w))).submatrix e₂ e₂
    cmLocalSecondMoment d n bk (openOverlapBox e₂ a b) z w =
      ∑ v ∈ boxVertexCounts a b n,
        fixedDensityWeight n d v (vertexMarginal P₂) (symmNormInteraction P₂)
          (symmNormInteraction_symm P₂) := by
  classical
  intro P₂
  have hP₂_symm : P₂.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, P₂, Matrix.submatrix_apply, pairedEdgeMatrix,
      Matrix.of_apply, bk.P_symm z (e₂ j).1 (e₂ i).1, bk.P_symm w (e₂ j).2 (e₂ i).2]
  have hπ₂ : ∀ i : Fin (k₂ + 1), vertexMarginal P₂ i = bk.π z (e₂ i).1 * bk.π w (e₂ i).2 := by
    intro i
    simp only [vertexMarginal, P₂, Matrix.submatrix_apply, pairedEdgeMatrix, Matrix.of_apply]
    rw [e₂.sum_comp fun q : Ω × Ω ↦ bk.P z (e₂ i).1 q.1 * bk.P w (e₂ i).2 q.2,
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
  have hM₂ : ∀ i j : Fin (k₂ + 1),
      symmNormInteraction P₂ i j = bk.M z (e₂ i).1 (e₂ j).1 * bk.M w (e₂ i).2 (e₂ j).2 := by
    intro i j
    rw [symmNormInteraction_eq_of_isSymm hP₂_symm i j, hπ₂ i, hπ₂ j]
    simp only [P₂, Matrix.submatrix_apply, pairedEdgeMatrix, Matrix.of_apply, BetheKernel.M,
      div_mul_div_comm]
    congr 1; ring
  rw [sum_fixedDensityWeight_boxVertexCounts_eq n d a b (vertexMarginal P₂)
    (symmNormInteraction P₂) (symmNormInteraction_symm P₂)]
  unfold cmLocalSecondMoment cmMeasure
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  unfold localSecondMomentPairing
  let φ : ((Fin n → Ω) × (Fin n → Ω)) ≃ (Fin n → Fin (k₂ + 1)) :=
    { toFun := fun p v ↦ e₂.symm (p.1 v, p.2 v)
      invFun := fun τ ↦ (fun v ↦ (e₂ (τ v)).1, fun v ↦ (e₂ (τ v)).2)
      left_inv := fun p ↦ Prod.ext (funext fun v ↦ by simp) (funext fun v ↦ by simp)
      right_inv := fun τ ↦ funext fun v ↦ by simp }
  have hoverlap : ∀ (p : (Fin n → Ω) × (Fin n → Ω)) (i : Fin (k₂ + 1)),
      empiricalOverlap p.1 p.2 (e₂ i).1 (e₂ i).2 = (vertexSpinCount (φ p) i : ℝ) / (n : ℝ) := by
    intro p i
    simp only [empiricalOverlap, vertexSpinCount, Fintype.card_fin, one_div_mul_eq_div,
      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hiff : (p.1 v = (e₂ i).1 ∧ p.2 v = (e₂ i).2) ↔ φ p v = i := by
      simp [φ, Equiv.symm_apply_eq, Prod.ext_iff]
    simp [hiff]
  refine Finset.sum_nbij φ (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
    (fun τ hτ ↦ ?_) (fun p _ ↦ ?_)
  · rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmem : (fun i : Fin k₂ ↦ empiricalOverlap p.1 p.2 (e₂ i.castSucc).1 (e₂ i.castSucc).2) ∈
        openBox a b := hp.2
    simpa only [hoverlap] using hmem
  · rw [Finset.mem_coe, Finset.mem_filter] at hτ
    refine ⟨φ.symm τ, ?_, φ.apply_symm_apply τ⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change (fun i : Fin k₂ ↦ empiricalOverlap (φ.symm τ).1 (φ.symm τ).2
        (e₂ i.castSucc).1 (e₂ i.castSucc).2) ∈ openBox a b
    simpa only [hoverlap, φ.apply_symm_apply] using hτ.2
  · simp only [normConfigWeightPairing, pairingEdgeWeight]
    have hV : (∏ v : Fin n, bk.π z (p.1 v)) * (∏ v : Fin n, bk.π w (p.2 v)) =
        ∏ v : Fin n, vertexMarginal P₂ (φ p v) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [hπ₂]; simp [φ]
    have hE : (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : RegHalfEdge d n ↦
          bk.M z (p.1 x.1) (p.1 y.1), fun _ _ ↦ bk.M_symm z _ _⟩ e) *
        (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : RegHalfEdge d n ↦
          bk.M w (p.2 x.1) (p.2 y.1), fun _ _ ↦ bk.M_symm w _ _⟩ e) =
        ∏ e ∈ pairingEdgeFinset g, Sym2.lift ⟨fun x y : RegHalfEdge d n ↦
          symmNormInteraction P₂ (φ p x.1) (φ p y.1),
          fun _ _ ↦ symmNormInteraction_symm P₂ _ _⟩ e := by
      change _ = ∏ e ∈ pairingEdges g, _
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ x y => simp only [Sym2.lift_mk, hM₂, φ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    linear_combination
      (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : RegHalfEdge d n ↦
          bk.M z (p.1 x.1) (p.1 y.1), fun _ _ ↦ bk.M_symm z _ _⟩ e) *
        (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : RegHalfEdge d n ↦
          bk.M w (p.2 x.1) (p.2 y.1), fun _ _ ↦ bk.M_symm w _ _⟩ e) * hV +
      (∏ v : Fin n, vertexMarginal P₂ (φ p v)) * hE

end OverlapAndPairedDefs

/-! ### 2. Algebraic Tensor-Product Determinant Factorization -/

section TensorDetFactorization

private lemma pairedEdgeMatrix_mul {Ω R : Type*} [Fintype Ω] [CommSemiring R]
    (A₁ B₁ A₂ B₂ : Matrix Ω Ω R) :
    pairedEdgeMatrix A₁ B₁ * pairedEdgeMatrix A₂ B₂ =
      pairedEdgeMatrix (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, pairedEdgeMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pairedEdgeMatrix_one {Ω R : Type*} [DecidableEq Ω] [MulZeroOneClass R] :
    pairedEdgeMatrix (1 : Matrix Ω Ω R) (1 : Matrix Ω Ω R) = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;>
    simp [pairedEdgeMatrix, Matrix.one_apply, h1, h2]

private lemma pairedEdgeMatrix_zero_left {Ω R : Type*} [MulZeroClass R] (B : Matrix Ω Ω R) :
    pairedEdgeMatrix (0 : Matrix Ω Ω R) B = 0 := by ext p q; simp [pairedEdgeMatrix]

private lemma pairedEdgeMatrix_zero_right {Ω R : Type*} [MulZeroClass R] (A : Matrix Ω Ω R) :
    pairedEdgeMatrix A (0 : Matrix Ω Ω R) = 0 := by ext p q; simp [pairedEdgeMatrix]

private lemma det_one_sub_tensor_rankOne_right {Ω R : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] [CommRing R] (π : Ω → R) (hπ : ∑ a : Ω, π a = 1)
    (A : Matrix Ω Ω R) (c : R) :
    (1 - c • pairedEdgeMatrix A (Matrix.of fun _ b ↦ π b)).det = (1 - c • A).det := by
  let a₀ : Ω := Classical.arbitrary Ω
  let J : Matrix Ω Ω R := Matrix.of fun _ b ↦ π b
  let V : Matrix Ω Ω R := Matrix.of fun i k ↦
    if i = a₀ then π k else (if i = k then 1 else 0) - (if a₀ = k then 1 else 0)
  let U : Matrix Ω Ω R := Matrix.of fun k j ↦
    if j = a₀ then 1 else (if k = j then 1 else 0) - π j
  let E : Matrix Ω Ω R := Matrix.of fun i j ↦ if i = a₀ ∧ j = a₀ then 1 else 0
  have hVU : V * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, V, U, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : i = a₀ <;> by_cases hj : j = a₀
    · simp [hi, hj, hπ]
    · simp only [hi, hj, ↓reduceIte, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ← Finset.sum_mul, hπ, one_mul, sub_self,
        show a₀ ≠ j from fun h ↦ hj h.symm]
    · simp only [hi, hj, ↓reduceIte, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, sub_self]
    · simp only [hi, hj, ↓reduceIte, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∀ x : Ω, ∑ k : Ω, (if x = k then (1 : R) else 0) *
          ((if k = j then 1 else 0) - π j) = (if x = j then 1 else 0) - π j := fun x ↦ by
        simp [ite_mul]
      rw [h1 i, h1 a₀]
      simp [show a₀ ≠ j from fun h ↦ hj h.symm]
  have hVJU : V * J * U = E := by
    have hVJ : V * J = Matrix.of fun i k ↦ if i = a₀ then π k else 0 := by
      ext i k
      simp only [Matrix.mul_apply, V, J, Matrix.of_apply, ← Finset.sum_mul]
      by_cases hi : i = a₀ <;> simp [hi, hπ, Finset.sum_sub_distrib]
    ext i j; rw [hVJ]; simp only [Matrix.mul_apply, Matrix.of_apply, E]
    by_cases hi : i = a₀
    · simp only [hi, ↓reduceIte, true_and]
      have hrow := congrArg (fun M : Matrix Ω Ω R ↦ M a₀ j) hVU
      simp only [Matrix.mul_apply, V, Matrix.of_apply, ↓reduceIte, Matrix.one_apply] at hrow
      simpa [eq_comm] using hrow
    · simp [hi]
  have hconj : pairedEdgeMatrix (1 : Matrix Ω Ω R) V *
      (1 - c • pairedEdgeMatrix A J) * pairedEdgeMatrix (1 : Matrix Ω Ω R) U =
      1 - c • pairedEdgeMatrix A E := by
    rw [mul_sub, sub_mul, mul_one, pairedEdgeMatrix_mul, Matrix.one_mul, hVU,
      pairedEdgeMatrix_one, Matrix.mul_smul, Matrix.smul_mul, pairedEdgeMatrix_mul,
      pairedEdgeMatrix_mul, Matrix.one_mul, Matrix.mul_one, hVJU]
  have hdet_VU : (pairedEdgeMatrix (1 : Matrix Ω Ω R) V).det *
      (pairedEdgeMatrix (1 : Matrix Ω Ω R) U).det = 1 := by
    rw [← Matrix.det_mul, pairedEdgeMatrix_mul, Matrix.one_mul, hVU, pairedEdgeMatrix_one,
      Matrix.det_one]
  have hdet_eq : (1 - c • pairedEdgeMatrix A J).det = (1 - c • pairedEdgeMatrix A E).det := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul]
    linear_combination (1 - c • pairedEdgeMatrix A J).det * hdet_VU.symm
  have hblk : 1 - c • pairedEdgeMatrix A E =
      Matrix.blockDiagonal (fun b : Ω ↦ if b = a₀ then 1 - c • A else 1) := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      pairedEdgeMatrix, Matrix.of_apply, E, Matrix.blockDiagonal_apply]
    by_cases hkk' : k = k'
    · subst hkk'; by_cases hk : k = a₀ <;> simp [hk, Matrix.one_apply]
    · simp [hkk', show ¬ (k = a₀ ∧ k' = a₀) from fun ⟨h1, h2⟩ ↦ hkk' (h1.trans h2.symm)]
  rw [hdet_eq, hblk, Matrix.det_blockDiagonal]
  have hprod : (∏ b : Ω, (if b = a₀ then 1 - c • A else (1 : Matrix Ω Ω R)).det) =
      ∏ b : Ω, if b = a₀ then (1 - c • A).det else 1 :=
    Finset.prod_congr rfl fun b _ ↦ by by_cases hb : b = a₀ <;> simp [hb]
  rw [hprod, Finset.prod_ite_eq']; simp

/-- **Algebraic tensor-product determinant factorization**: for stationary row-stochastic matrices
`K₁, K₂` on a nonempty finite state space `Ω` over any commutative ring `R`,
`det(I - c (K₁ ⊗ K₂ - J₁ ⊗ J₂)) = det(I - c R₁) · det(I - c R₂) · det(I - c (R₁ ⊗ R₂))`,
where `R_i = K_i - 1 π_iᵀ`. -/
theorem det_one_sub_kroneckerCenteredKernel {Ω R : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] [CommRing R] {π₁ π₂ : Ω → R} {K₁ K₂ : Matrix Ω Ω R}
    (hπ₁ : ∑ a : Ω, π₁ a = 1) (hπ₂ : ∑ a : Ω, π₂ a = 1)
    (hrow₁ : ∀ a : Ω, ∑ b : Ω, K₁ a b = 1)
    (hstat₁ : ∀ b : Ω, ∑ a : Ω, π₁ a * K₁ a b = π₁ b)
    (hstat₂ : ∀ b : Ω, ∑ a : Ω, π₂ a * K₂ a b = π₂ b) (c : R) :
    (1 - c • kroneckerCenteredKernel π₁ π₂ K₁ K₂).det =
      (1 - c • (K₁ - Matrix.of fun _ b ↦ π₁ b)).det *
      (1 - c • (K₂ - Matrix.of fun _ b ↦ π₂ b)).det *
      (1 - c • pairedEdgeMatrix (K₁ - Matrix.of fun _ b ↦ π₁ b)
        (K₂ - Matrix.of fun _ b ↦ π₂ b)).det := by
  let J₁ : Matrix Ω Ω R := Matrix.of fun _ b ↦ π₁ b
  let J₂ : Matrix Ω Ω R := Matrix.of fun _ b ↦ π₂ b
  let R₁ : Matrix Ω Ω R := K₁ - J₁
  let R₂ : Matrix Ω Ω R := K₂ - J₂
  have hR₁J₁ : R₁ * J₁ = 0 := by
    ext a b
    simp only [Matrix.mul_apply, R₁, J₁, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply,
      sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow₁ a, hπ₁, one_mul, sub_self]
  have hJ₁R₁ : J₁ * R₁ = 0 := by
    ext a b
    simp only [Matrix.mul_apply, R₁, J₁, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply,
      mul_sub, Finset.sum_sub_distrib, hstat₁ b, ← Finset.sum_mul, hπ₁, one_mul, sub_self]
  have hJ₂R₂ : J₂ * R₂ = 0 := by
    ext a b
    simp only [Matrix.mul_apply, R₂, J₂, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply,
      mul_sub, Finset.sum_sub_distrib, hstat₂ b, ← Finset.sum_mul, hπ₂, one_mul, sub_self]
  let X := pairedEdgeMatrix R₁ J₂
  let Y := pairedEdgeMatrix J₁ R₂
  let Z := pairedEdgeMatrix R₁ R₂
  have hXY : X * Y = 0 := by rw [pairedEdgeMatrix_mul, hR₁J₁, pairedEdgeMatrix_zero_left]
  have hXZ : X * Z = 0 := by rw [pairedEdgeMatrix_mul, hJ₂R₂, pairedEdgeMatrix_zero_right]
  have hYZ : Y * Z = 0 := by rw [pairedEdgeMatrix_mul, hJ₁R₁, pairedEdgeMatrix_zero_left]
  have hsum : kroneckerCenteredKernel π₁ π₂ K₁ K₂ = X + Y + Z := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [kroneckerCenteredKernel, X, Y, Z, R₁, R₂, J₁, J₂, Matrix.add_apply,
      Matrix.sub_apply, pairedEdgeMatrix, Matrix.of_apply]; ring
  have hfac : (1 - c • X) * (1 - c • Y) * (1 - c • Z) =
      1 - c • kroneckerCenteredKernel π₁ π₂ K₁ K₂ := by
    have h1 : (1 - c • X) * (1 - c • Y) = 1 - c • X - c • Y := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hXY,
        smul_zero, sub_zero]
    rw [h1]
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hXZ, hYZ,
      smul_zero, sub_zero, hsum, smul_add]
    abel
  have hdetX : (1 - c • X).det = (1 - c • R₁).det :=
    det_one_sub_tensor_rankOne_right π₂ hπ₂ R₁ c
  have hdetY : (1 - c • Y).det = (1 - c • R₂).det := by
    have hswap : (1 - c • Y).submatrix (Equiv.prodComm Ω Ω) (Equiv.prodComm Ω Ω) =
        1 - c • pairedEdgeMatrix R₂ J₁ := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Y,
        pairedEdgeMatrix, Matrix.of_apply, Prod.mk.injEq, and_comm, mul_comm]
    rw [← Matrix.det_submatrix_equiv_self (Equiv.prodComm Ω Ω), hswap]
    exact det_one_sub_tensor_rankOne_right π₁ hπ₁ R₂ c
  rw [← hfac, Matrix.det_mul, Matrix.det_mul, hdetX, hdetY]

/-- Complex specialization of `det_one_sub_kroneckerCenteredKernel` for the paired edge matrix
`P(z) ⊗ P(w)` of a `BetheKernel Ω` reindexed onto `Fin (k₂ + 1)`. -/
theorem det_paired_centeredKernel_eq {k₂ : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] (bk : BetheKernel Ω) (e₂ : Fin (k₂ + 1) ≃ Ω × Ω) {z w : ℂ}
    (hπz_ne : ∀ a : Ω, bk.π z a ≠ 0) (hπw_ne : ∀ a : Ω, bk.π w a ≠ 0)
    (hπz_sum : ∑ a : Ω, bk.π z a = 1) (hπw_sum : ∑ a : Ω, bk.π w a = 1) (c : ℂ) :
    let P₂ : Matrix (Fin (k₂ + 1)) (Fin (k₂ + 1)) ℂ :=
      (pairedEdgeMatrix (Matrix.of (bk.P z)) (Matrix.of (bk.P w))).submatrix e₂ e₂
    (1 - c • centeredKernel (vertexMarginal P₂) P₂).det =
      (1 - c • bk.RMat z).det * (1 - c • bk.RMat w).det *
        (1 - c • tensorCenteredKernel bk z w).det := by
  intro P₂
  have hπ₂ : ∀ i : Fin (k₂ + 1), vertexMarginal P₂ i = bk.π z (e₂ i).1 * bk.π w (e₂ i).2 := by
    intro i
    simp only [vertexMarginal, P₂, Matrix.submatrix_apply, pairedEdgeMatrix, Matrix.of_apply]
    rw [e₂.sum_comp fun q : Ω × Ω ↦ bk.P z (e₂ i).1 q.1 * bk.P w (e₂ i).2 q.2,
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
  have hsub : 1 - c • centeredKernel (vertexMarginal P₂) P₂ =
      (1 - c • kroneckerCenteredKernel (bk.π z) (bk.π w) (bk.KMat z) (bk.KMat w)).submatrix
        e₂ e₂ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      centeredKernel, Matrix.of_apply, Matrix.submatrix_apply, kroneckerCenteredKernel,
      BetheKernel.KMat, BetheKernel.K, e₂.injective.eq_iff, hπ₂]
    simp only [P₂, Matrix.submatrix_apply, pairedEdgeMatrix, Matrix.of_apply, div_mul_div_comm]
  rw [hsub, Matrix.det_submatrix_equiv_self]
  exact det_one_sub_kroneckerCenteredKernel hπz_sum hπw_sum
    (fun a ↦ bk.sum_K_eq_one (hπz_ne a))
    (fun _ ↦ bk.sum_π_mul_K hπz_ne) (fun _ ↦ bk.sum_π_mul_K hπw_ne) c

end TensorDetFactorization

/-! ### 3. Global First-Moment Asymptotics -/

section FirstMomentAsymp

/-- If `bk.P (t : ℂ)` is real symmetric with strictly positive vertex marginal `π(t)`, then every
nonconstant complex eigenvalue of `K_t` is real. -/
theorem nonconstant_eigenvalue_im_eq_zero {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    {κ : ℂ} (hκ : IsNonconstantEigenvalue bk (t : ℂ) κ) : κ.im = 0 := by
  rcases hκ with ⟨v, hv0, _, hveig⟩
  have hπ_im : ∀ a : Ω, (bk.π (t : ℂ) a).im = 0 := fun a ↦ by simp [BetheKernel.π, hPreal]
  have hπ_ne : ∀ a : Ω, bk.π (t : ℂ) a ≠ 0 := fun a h0 ↦ (hπpos a).ne' (by simp [h0])
  let D : ℂ := ∑ a : Ω, bk.π (t : ℂ) a * (star (v a) * v a)
  let S : ℂ := ∑ a : Ω, ∑ b : Ω, bk.P (t : ℂ) a b * star (v a) * v b
  have hκD : κ * D = S := by
    simp only [D, S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc κ * (bk.π (t : ℂ) a * (star (v a) * v a))
        = bk.π (t : ℂ) a * star (v a) * (κ * v a) := by ring
      _ = bk.π (t : ℂ) a * star (v a) * ∑ b : Ω, bk.K (t : ℂ) a b * v b := by rw [← hveig a]
      _ = ∑ b : Ω, bk.P (t : ℂ) a b * star (v a) * v b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hmul : bk.π (t : ℂ) a * bk.K (t : ℂ) a b = bk.P (t : ℂ) a b :=
            mul_div_cancel₀ _ (hπ_ne a)
          linear_combination (star (v a) * v b) * hmul
  have hS_star : star S = S := by
    simp only [S, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hPs : star (bk.P (t : ℂ) a b) = bk.P (t : ℂ) b a := by
      rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (hPreal a b), bk.P_symm]
    rw [hPs]; ring
  have hS_im : S.im = 0 := Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hS_star)
  have hD_eq : D = ((∑ a : Ω, (bk.π (t : ℂ) a).re * ‖v a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [D, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    exact congrArg (· * _) (Complex.ext rfl (hπ_im a))
  have hD_im : D.im = 0 := by rw [hD_eq, Complex.ofReal_im]
  have hD_pos : 0 < D.re := by
    rw [hD_eq, Complex.ofReal_re]
    obtain ⟨a₀, ha₀⟩ : ∃ a : Ω, v a ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
    have hterm : 0 < (bk.π (t : ℂ) a₀).re * ‖v a₀‖ ^ 2 :=
      mul_pos (hπpos a₀) (pow_pos (norm_pos_iff.mpr ha₀) 2)
    exact hterm.trans_le (Finset.single_le_sum (f := fun a : Ω ↦ (bk.π (t : ℂ) a).re * ‖v a‖ ^ 2)
      (fun a _ ↦ mul_nonneg (hπpos a).le (sq_nonneg _)) (Finset.mem_univ a₀))
  have him := congrArg Complex.im hκD
  simp only [Complex.mul_im, hD_im, mul_zero, zero_add, hS_im] at him
  exact (mul_eq_zero.mp him).resolve_right hD_pos.ne'

/-- Under real symmetric `P(t)` and positive `π(t)`, nonpositivity of real nonconstant eigenvalues
implies `((d : ℝ) - 1) * κ.re < 1` for every complex nonconstant eigenvalue `κ` (`d ≥ 2`). -/
theorem nonconstant_eigenvalue_upper_of_nonpos {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω}
    {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hnonpos : ∀ κ : ℝ, IsNonconstantEigenvalue bk (t : ℂ) (κ : ℂ) → κ ≤ 0) :
    ∀ κ : ℂ, IsNonconstantEigenvalue bk (t : ℂ) κ → ((d : ℝ) - 1) * κ.re < 1 := by
  intro κ hκ
  have him : κ.im = 0 := nonconstant_eigenvalue_im_eq_zero hPreal hπpos hκ
  have hκ_le : κ.re ≤ 0 := hnonpos κ.re (by rwa [show (κ.re : ℂ) = κ from Complex.ext rfl him.symm])
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith

/-- If a complex square root `ζ` of a real number `x` has strictly positive real part, then `x > 0`
and `ζ = (Real.sqrt x : ℂ)`. -/
theorem eq_ofReal_sqrt_of_sq_eq_of_re_pos {ζ : ℂ} {x : ℝ}
    (hre : 0 < ζ.re) (hsq : ζ ^ 2 = (x : ℂ)) :
    0 < x ∧ ζ = (Real.sqrt x : ℂ) := by
  have him : (ζ ^ 2).im = 0 := by rw [hsq]; simp
  simp only [sq, Complex.mul_im] at him
  have hζim : ζ.im = 0 := by nlinarith
  have hxeq : x = ζ.re ^ 2 := by
    have hre_sq := congrArg Complex.re hsq
    simp only [sq, Complex.mul_re, hζim, mul_zero, sub_zero, Complex.ofReal_re] at hre_sq
    exact hre_sq.symm.trans (sq ζ.re).symm
  exact ⟨by rw [hxeq]; positivity,
    Complex.ext (by rw [hxeq, Real.sqrt_sq hre.le, Complex.ofReal_re]) hζim⟩

/-- Perturbing a locally uniformly convergent sequence by an error uniformly bounded by a vanishing
real sequence preserves locally uniform convergence. -/
private lemma tendstoLocallyUniformlyOn_of_norm_sub_le {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {l : Filter ℕ} {U : Set X} (hU : IsOpen U) {F G : ℕ → X → ℂ}
    {L : X → ℂ} {b : ℕ → ℝ} (hF : TendstoLocallyUniformlyOn F L l U)
    (hdiff : ∀ᶠ n in l, ∀ x ∈ U, ‖G n x - F n x‖ ≤ b n) (hb : Tendsto b l (𝓝 0)) :
    TendstoLocallyUniformlyOn G L l U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hF ⊢
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 := Metric.tendstoUniformlyOn_iff.mp (hF K hKU hK) (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ n in l, b n < ε / 2 := hb.eventually (Iio_mem_nhds (half_pos hε))
  filter_upwards [h1, hdiff, h2] with n hn1 hn2 hn3 x hx
  have hd1 : ‖L x - F n x‖ < ε / 2 := by simpa [dist_eq_norm] using hn1 x hx
  have hd2 : ‖F n x - G n x‖ ≤ b n := by rw [norm_sub_rev]; exact hn2 x (hKU hx)
  rw [dist_eq_norm, show L x - G n x = (L x - F n x) + (F n x - G n x) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Locally uniform convergence to a continuous nowhere-zero limit implies eventual uniform
nonvanishing on every compact subset of the open domain. -/
theorem eventually_ne_zero_of_tendstoLocallyUniformlyOn {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {l : Filter ℕ} {U : Set X} (hU : IsOpen U) {F : ℕ → X → ℂ} {L : X → ℂ}
    (hF : TendstoLocallyUniformlyOn F L l U) (hL_cont : ContinuousOn L U)
    (hL_ne : ∀ x ∈ U, L x ≠ 0) :
    ∀ K ⊆ U, IsCompact K → ∀ᶠ n in l, ∀ x ∈ K, F n x ≠ 0 := by
  intro K hKU hK
  by_cases hKne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ :=
      hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn (hL_cont.mono hKU))
    have hm : 0 < ‖L x₀‖ := norm_pos_iff.mpr (hL_ne x₀ (hKU hx₀))
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hF
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hF K hKU hK) (‖L x₀‖ / 2) (half_pos hm)]
      with n hn x hx h0
    have hlt := hn x hx
    rw [h0, dist_zero_right] at hlt
    have hle : ‖L x₀‖ ≤ ‖L x‖ := hmin hx
    linarith
  · exact Filter.Eventually.of_forall fun _ x hx ↦ False.elim (hKne ⟨x, hx⟩)

/-- **Global first-moment asymptotics (Lemma 5.5(1), first-moment half)**:
for `d ≥ 3` and a Bethe kernel `bk` on any finite nonempty spin space `Ω` holomorphic near real
`t`, satisfying `StrictKS bk d t`, `(d - 1) κ.re < 1`, and the Proposition 5.3(2) quadratic bound
`ρᵀ M(t) ρ ≤ 1`, there exist `r₀ > 0` and a holomorphic branch `sqrtDetR` of
`√(det(I - (d - 1) R_z))` on `D₀ = ball (t : ℂ) r₀` with strictly positive real part on `D₀` such
that `cmFirstMoment d n bk z → (sqrtDetR z)⁻¹` locally uniformly on `D₀` along even `d * n`, and
`cmFirstMoment d n bk` is eventually nonzero on every compact subset of `D₀`. -/
theorem lem_first_moment_asymp {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {d : ℕ} (hd : 3 ≤ d) {bk : BetheKernel Ω} {U₀ : Set ℂ} (hU₀ : IsOpen U₀)
    {t : ℝ} (ht : (t : ℂ) ∈ U₀)
    (hP_an : ∀ a b : Ω, AnalyticOnNhd ℂ (fun z ↦ bk.P z a b) U₀)
    (hP_sum : ∀ z ∈ U₀, ∑ a : Ω, ∑ b : Ω, bk.P z a b = 1)
    (hP_real : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hP_nn : ∀ a b : Ω, 0 ≤ (bk.P (t : ℂ) a b).re)
    (hπ_pos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hKS : StrictKS bk d t)
    (hupper : ∀ κ : ℂ, IsNonconstantEigenvalue bk (t : ℂ) κ → ((d : ℝ) - 1) * κ.re < 1)
    (hquad : ∀ ρ : Ω → ℝ, (∀ a : Ω, 0 ≤ ρ a) → ∑ a : Ω, ρ a = 1 →
      ∑ a : Ω, ∑ b : Ω,
        ρ a * ((bk.P (t : ℂ) a b).re / ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re)) * ρ b ≤ 1) :
    ∃ (r₀ : ℝ) (sqrtDetR : ℂ → ℂ),
      0 < r₀ ∧ Metric.ball (t : ℂ) r₀ ⊆ U₀ ∧
      DifferentiableOn ℂ sqrtDetR (Metric.ball (t : ℂ) r₀) ∧
      (∀ z ∈ Metric.ball (t : ℂ) r₀, ∀ a : Ω, bk.π z a ≠ 0) ∧
      (∀ z ∈ Metric.ball (t : ℂ) r₀, 0 < (sqrtDetR z).re ∧ sqrtDetR z ≠ 0) ∧
      (∀ z ∈ Metric.ball (t : ℂ) r₀,
        sqrtDetR z ^ 2 = (1 - ((d : ℂ) - 1) • bk.RMat z).det) ∧
      sqrtDetR (t : ℂ) =
        (Real.sqrt ((1 - ((d : ℂ) - 1) • bk.RMat (t : ℂ)).det).re : ℂ) ∧
      TendstoLocallyUniformlyOn (cmFirstMoment d · bk) (fun z ↦ (sqrtDetR z)⁻¹)
        (atTop ⊓ Filter.principal {n | Even (d * n)}) (Metric.ball (t : ℂ) r₀) ∧
      (∀ K ⊆ Metric.ball (t : ℂ) r₀, IsCompact K →
        ∀ᶠ n in atTop ⊓ Filter.principal {n | Even (d * n)},
          ∀ z ∈ K, cmFirstMoment d n bk z ≠ 0) := by
  let k₁ : ℕ := Fintype.card Ω - 1
  have hcard : Fintype.card Ω = k₁ + 1 := by have := Fintype.card_pos (α := Ω); omega
  let e₁ : Fin (k₁ + 1) ≃ Ω := (Fintype.equivFinOfCardEq hcard).symm
  let bk₁ : BetheKernel (Fin (k₁ + 1)) := bk.pullback e₁
  let toP1 : ℂ → (Fin 1 → ℂ) := fun z _ ↦ z
  let U₀₁ : Set (Fin 1 → ℂ) := {ζ | ζ 0 ∈ U₀}
  let P₁ : (Fin 1 → ℂ) → Matrix (Fin (k₁ + 1)) (Fin (k₁ + 1)) ℂ := fun ζ ↦ Matrix.of (bk₁.P (ζ 0))
  have hU₀₁_open : IsOpen U₀₁ := hU₀.preimage (continuous_apply 0)
  have ht₁_mem : ofRealVec (fun _ : Fin 1 ↦ t) ∈ U₀₁ := ht
  have hP₁_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P₁ ζ a b) U₀₁ := fun a b ζ hζ ↦
    (hP_an (e₁ a) (e₁ b) (ζ 0) hζ).comp
      (f := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).analyticAt ζ)
  have hP₁_symm : ∀ ζ ∈ U₀₁, (P₁ ζ).IsSymm := fun ζ _ ↦ by
    ext a b; exact bk.P_symm (ζ 0) (e₁ b) (e₁ a)
  have hP₁_sum : ∀ ζ ∈ U₀₁, ∑ a : Fin (k₁ + 1), ∑ b : Fin (k₁ + 1), P₁ ζ a b = 1 := fun ζ hζ ↦ by
    simp only [P₁, Matrix.of_apply, bk₁, BetheKernel.pullback]
    rw [e₁.sum_comp fun x ↦ ∑ b : Fin (k₁ + 1), bk.P (ζ 0) x (e₁ b)]
    simp_rw [e₁.sum_comp (bk.P (ζ 0) _)]; exact hP_sum (ζ 0) hζ
  have hπ_sum_real : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1 := by
    simpa [BetheKernel.π, Complex.re_sum] using congrArg Complex.re (hP_sum (t : ℂ) ht)
  have hπ₁_eq : ∀ a : Fin (k₁ + 1),
      (vertexMarginal (P₁ (ofRealVec fun _ : Fin 1 ↦ t)) a).re = (bk.π (t : ℂ) (e₁ a)).re :=
    fun a ↦ congrArg Complex.re (bk.pullback_π e₁ (t : ℂ) a)
  have hspec₁ : LocalSpectrumCond d
      (fun a ↦ (vertexMarginal (P₁ (ofRealVec fun _ : Fin 1 ↦ t)) a).re)
      (Matrix.of fun a b ↦ (P₁ (ofRealVec fun _ : Fin 1 ↦ t) a b).re) := by
    have hbase := localSpectrumCond_of_strictKS (by omega) hP_real hπ_pos hπ_sum_real hKS hupper
    convert localSpectrumCond_reindex hbase e₁ using 1
    · funext a; exact hπ₁_eq a
    · ext a b; rfl
  obtain ⟨δ₀, _, _, _, _, hδ₀, _, _, _, _, hU₁_U₀₁, _, hπ₁_ne, _, _, _, _, hloc⟩ :=
    lem_local_moments (k := k₁) (k_par := 1) (d := d) (by omega) hU₀₁_open ht₁_mem
      hP₁_an hP₁_symm hP₁_sum (fun a b ↦ hP_real (e₁ a) (e₁ b)) (fun a b ↦ hP_nn (e₁ a) (e₁ b))
      hspec₁
  let π₁₀ : Fin (k₁ + 1) → ℝ := fun a ↦ (vertexMarginal (P₁ (ofRealVec fun _ : Fin 1 ↦ t)) a).re
  let x₁₀ : Fin k₁ → ℝ := headCoords π₁₀
  let a₁ : Fin k₁ → ℝ := fun i ↦ x₁₀ i - δ₀ / 2
  let b₁ : Fin k₁ → ℝ := fun i ↦ x₁₀ i + δ₀ / 2
  have hx₁₀_box : x₁₀ ∈ openBox a₁ b₁ := fun i _ ↦
    ⟨by dsimp only [a₁]; linarith, by dsimp only [b₁]; linarith⟩
  have hbox_sub : openBox a₁ b₁ ⊆ Metric.ball x₁₀ δ₀ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ₀]
    intro i; rcases hx i (Set.mem_univ i) with ⟨hlo, hhi⟩
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_lt_iff]
    dsimp only [a₁, b₁] at hlo hhi; constructor <;> linarith
  obtain ⟨U_B, sqrtDetR_p, hUB_open, ht_UB, hUB_U₁, hsqrt_diff_p, hsqrt_ne_p, hsqrt_sq_p,
      hsqrt_base_p, _, hbox_lim⟩ := hloc a₁ b₁ hx₁₀_box hbox_sub
  let U_box : Set (Fin (k₁ + 1) → ℝ) := {ρ | headCoords ρ ∈ openBox a₁ b₁}
  have hU_box_open : IsOpen U_box :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (continuous_pi fun i ↦ continuous_apply i.castSucc)
  have hP₁₀_eq : ∀ a b : Fin (k₁ + 1), bk₁.P (t : ℂ) a b = ((bk₁.P (t : ℂ) a b).re : ℂ) :=
    fun a b ↦ Complex.ext rfl (hP_real (e₁ a) (e₁ b))
  have hrow₁₀ : ∀ a : Fin (k₁ + 1), ∑ b : Fin (k₁ + 1), (bk₁.P (t : ℂ) a b).re = π₁₀ a :=
    fun a ↦ by simp [π₁₀, vertexMarginal, P₁, Complex.re_sum, ofRealVec]
  have hπ₁₀_sum : ∑ a : Fin (k₁ + 1), π₁₀ a = 1 := by
    dsimp only [π₁₀]; simp_rw [hπ₁_eq]
    exact (e₁.sum_comp fun a ↦ (bk.π (t : ℂ) a).re).trans hπ_sum_real
  have hquad₁ : ∀ ρ : Fin (k₁ + 1) → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a, ρ a = 1 →
      ∑ a, ∑ b, ρ a * ((bk₁.P (t : ℂ) a b).re / (π₁₀ a * π₁₀ b)) * ρ b ≤ 1 := by
    intro ρ hρ_nn hρ_sum
    have h1 := hquad (ρ ∘ e₁.symm) (fun a ↦ hρ_nn (e₁.symm a))
      (by rw [← e₁.sum_comp]; simpa using hρ_sum)
    have hreidx : ∑ a : Ω, ∑ b : Ω, (ρ ∘ e₁.symm) a * ((bk.P (t : ℂ) a b).re /
          ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re)) * (ρ ∘ e₁.symm) b =
        ∑ a : Fin (k₁ + 1), ∑ b : Fin (k₁ + 1),
          ρ a * ((bk₁.P (t : ℂ) a b).re / (π₁₀ a * π₁₀ b)) * ρ b := by
      rw [← e₁.sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← e₁.sum_comp]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [π₁₀]; rw [hπ₁_eq a, hπ₁_eq b]; simp [Function.comp, bk₁, BetheKernel.pullback]
    rwa [← hreidx]
  obtain ⟨r_cut, hr_cut, η, _, C, _, _, _, hcut_bd, hcut_zero⟩ :=
    complex_outer_box_cutoff hd hP₁₀_eq (fun a b ↦ hP_nn (e₁ a) (e₁ b))
      (fun a ↦ by dsimp only [π₁₀]; rw [hπ₁_eq]; exact hπ_pos (e₁ a)) hπ₁₀_sum hrow₁₀
      (fun a b ↦ (hP_an (e₁ a) (e₁ b) (t : ℂ) ht).continuousAt) hquad₁ hU_box_open hx₁₀_box
  have htoP1_cont : Continuous toP1 := continuous_pi fun _ ↦ continuous_id
  have htoP1_diff : Differentiable ℂ toP1 := differentiable_pi.mpr fun _ ↦ differentiable_id
  obtain ⟨r_B, hr_B, hrB_sub⟩ := Metric.isOpen_iff.mp (hUB_open.preimage htoP1_cont) (t : ℂ) ht_UB
  let sqrtDetR : ℂ → ℂ := fun z ↦ sqrtDetR_p (toP1 z)
  have hsqrtR_diff_B : DifferentiableOn ℂ sqrtDetR (Metric.ball (t : ℂ) r_B) :=
    hsqrt_diff_p.comp htoP1_diff.differentiableOn hrB_sub
  have hsqrtR_re_t : 0 < (sqrtDetR (t : ℂ)).re := by
    have hne : sqrtDetR (t : ℂ) ≠ 0 := hsqrt_ne_p (toP1 (t : ℂ)) ht_UB
    have hbase : sqrtDetR (t : ℂ) =
        (Real.sqrt (1 - ((d : ℝ) - 1) • centeredKernel π₁₀
          (Matrix.of fun a b ↦ (P₁ (ofRealVec fun _ : Fin 1 ↦ t) a b).re)).det : ℂ) :=
      hsqrt_base_p
    rw [hbase, Complex.ofReal_re]
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm fun h0 ↦ hne (by rw [hbase, h0]; simp))
  obtain ⟨r_re, hr_re, hrre_sub⟩ := Metric.mem_nhds_iff.mp <|
    (Complex.continuous_re.continuousAt.comp
      (hsqrtR_diff_B.continuousOn.continuousAt (Metric.ball_mem_nhds _ hr_B))).eventually
      (isOpen_Ioi.mem_nhds hsqrtR_re_t)
  let r₀ : ℝ := min (min r_B r_cut) r_re
  have hr₀ : 0 < r₀ := lt_min (lt_min hr_B hr_cut) hr_re
  have hr₀_B : Metric.ball (t : ℂ) r₀ ⊆ Metric.ball (t : ℂ) r_B :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hr₀_cut : Metric.ball (t : ℂ) r₀ ⊆ Metric.ball (t : ℂ) r_cut :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hr₀_re : Metric.ball (t : ℂ) r₀ ⊆ Metric.ball (t : ℂ) r_re :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hsq : ∀ z ∈ Metric.ball (t : ℂ) r₀,
      sqrtDetR z ^ 2 = (1 - ((d : ℂ) - 1) • bk.RMat z).det := by
    intro z hz
    rw [show sqrtDetR z ^ 2 =
        (1 - ((d : ℂ) - 1) • centeredKernel (vertexMarginal (P₁ (toP1 z))) (P₁ (toP1 z))).det
        from hsqrt_sq_p (toP1 z) (hrB_sub (hr₀_B hz))]
    have hvm : ∀ c, vertexMarginal (P₁ (toP1 z)) c = bk.π z (e₁ c) := fun c ↦ bk.pullback_π e₁ z c
    have hsub : 1 - ((d : ℂ) - 1) • centeredKernel (vertexMarginal (P₁ (toP1 z))) (P₁ (toP1 z)) =
        (1 - ((d : ℂ) - 1) • bk.RMat z).submatrix e₁ e₁ := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        centeredKernel, Matrix.of_apply, Matrix.submatrix_apply, BetheKernel.RMat,
        BetheKernel.KMat, BetheKernel.JMat, BetheKernel.K, e₁.injective.eq_iff, hvm]
      rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hdet_t_im : ((1 - ((d : ℂ) - 1) • bk.RMat (t : ℂ)).det).im = 0 := by
    have hbase : sqrtDetR (t : ℂ) =
        (Real.sqrt (1 - ((d : ℝ) - 1) • centeredKernel π₁₀
          (Matrix.of fun a b ↦ (P₁ (ofRealVec fun _ : Fin 1 ↦ t) a b).re)).det : ℂ) :=
      hsqrt_base_p
    rw [← hsq (t : ℂ) (Metric.mem_ball_self hr₀), hbase, ← Complex.ofReal_pow, Complex.ofReal_im]
  have hbase_t : sqrtDetR (t : ℂ) =
      (Real.sqrt ((1 - ((d : ℂ) - 1) • bk.RMat (t : ℂ)).det).re : ℂ) :=
    (eq_ofReal_sqrt_of_sq_eq_of_re_pos hsqrtR_re_t
      ((hsq (t : ℂ) (Metric.mem_ball_self hr₀)).trans (Complex.ext rfl hdet_t_im))).2
  have honset_lim : TendstoLocallyUniformlyOn
      (fun n z ↦ cmFirstMomentOnSet d n (k₁ + 1) bk₁ U_box z)
      (fun z ↦ (sqrtDetR z)⁻¹) (atTop ⊓ Filter.principal {n | Even (d * n)})
      (Metric.ball (t : ℂ) r₀) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUB_open] at hbox_lim
    intro K hK_sub hK_cpt
    have hK_img : toP1 '' K ⊆ U_B := by
      rintro _ ⟨z, hz, rfl⟩; exact hrB_sub (hr₀_B (hK_sub hz))
    have hlimK := hbox_lim (toP1 '' K) hK_img (hK_cpt.image htoP1_cont)
    rw [Metric.tendstoUniformlyOn_iff] at hlimK ⊢
    intro ε hε
    filter_upwards [hlimK ε hε] with n hn z hz
    rw [cmFirstMomentOnSet_eq_sum_fixedDensityWeight d n bk₁ a₁ b₁ z]
    exact hn (toP1 z) ⟨z, hz, rfl⟩
  have hglobal_lim : TendstoLocallyUniformlyOn (cmFirstMoment d · bk) (fun z ↦ (sqrtDetR z)⁻¹)
      (atTop ⊓ Filter.principal {n | Even (d * n)}) (Metric.ball (t : ℂ) r₀) := by
    refine tendstoLocallyUniformlyOn_of_norm_sub_le Metric.isOpen_ball honset_lim ?_
      (hcut_zero.mono_left inf_le_left)
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn hS z hz
    rw [← cmFirstMoment_pullback d n bk e₁ z]
    exact hcut_bd n hn hS z (hr₀_cut hz)
  have hsqrtR_diff : DifferentiableOn ℂ sqrtDetR (Metric.ball (t : ℂ) r₀) :=
    hsqrtR_diff_B.mono hr₀_B
  have hsqrtR_pos_ne : ∀ z ∈ Metric.ball (t : ℂ) r₀, 0 < (sqrtDetR z).re ∧ sqrtDetR z ≠ 0 :=
    fun z hz ↦ ⟨hrre_sub (hr₀_re hz), hsqrt_ne_p (toP1 z) (hrB_sub (hr₀_B hz))⟩
  refine ⟨r₀, sqrtDetR, hr₀, fun z hz ↦ hU₁_U₀₁ (hUB_U₁ (hrB_sub (hr₀_B hz))), hsqrtR_diff,
    fun z hz a ↦ by
      have h := hπ₁_ne (toP1 z) (hUB_U₁ (hrB_sub (hr₀_B hz))) (e₁.symm a)
      have hvm : vertexMarginal (P₁ (toP1 z)) (e₁.symm a) = bk.π z a :=
        (bk.pullback_π e₁ z (e₁.symm a)).trans (by simp)
      rwa [hvm] at h,
    hsqrtR_pos_ne, hsq, hbase_t, hglobal_lim, ?_⟩
  exact eventually_ne_zero_of_tendstoLocallyUniformlyOn Metric.isOpen_ball hglobal_lim
    (hsqrtR_diff.continuousOn.inv₀ fun z hz ↦ (hsqrtR_pos_ne z hz).2)
    (fun z hz ↦ inv_ne_zero (hsqrtR_pos_ne z hz).2)

end FirstMomentAsymp

/-! ### 4. Lemma 5.5(1)–(2): Paired Local Moments and Paired Quadratic Rate Gap -/

section LocalProfileMoments

private lemma continuous_simplexLift_real {k : ℕ} :
    Continuous (simplexLift (k := k) (R := ℝ)) :=
  continuous_pi fun j ↦ Fin.lastCases
    (by
      have hs : Continuous fun x : Fin k → ℝ ↦ ∑ i : Fin k, x i := by fun_prop
      simpa [simplexLift] using continuous_const.fun_sub hs)
    (fun i ↦ by simpa [simplexLift] using continuous_apply i) j

/-- Locally uniform convergence of `F n (z, w) / (a n z * a n w)` on a product `U ×ˢ U` when
`F n → L` locally uniformly on `U ×ˢ U` and `a n → a_lim` locally uniformly on `U` with continuous
nowhere-zero `a_lim`. -/
private lemma tendstoLocallyUniformlyOn_div_prod {l : Filter ℕ} {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ × ℂ → ℂ} {L : ℂ × ℂ → ℂ} {a : ℕ → ℂ → ℂ} {a_lim : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F L l (U ×ˢ U)) (hL_cont : ContinuousOn L (U ×ˢ U))
    (ha : TendstoLocallyUniformlyOn a a_lim l U) (ha_cont : ContinuousOn a_lim U)
    (ha_ne : ∀ z ∈ U, a_lim z ≠ 0) :
    TendstoLocallyUniformlyOn
      (fun n p ↦ F n p / (a n p.1 * a n p.2))
      (fun p ↦ L p / (a_lim p.1 * a_lim p.2)) l (U ×ˢ U) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (hU.prod hU)] at hF ⊢
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at ha
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hKne : K.Nonempty
  · let K₀ : Set ℂ := (Prod.fst '' K) ∪ (Prod.snd '' K)
    have hK₀_cpt : IsCompact K₀ :=
      (hK.image continuous_fst).union (hK.image continuous_snd)
    have hK₀_sub : K₀ ⊆ U := by
      rintro z (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact (hKU hp).1
      · exact (hKU hp).2
    have hK₀_ne : K₀.Nonempty := let ⟨p, hp⟩ := hKne; ⟨p.1, Or.inl ⟨p, hp, rfl⟩⟩
    obtain ⟨z₀, hz₀, hmin⟩ :=
      hK₀_cpt.exists_isMinOn hK₀_ne (continuous_norm.comp_continuousOn (ha_cont.mono hK₀_sub))
    obtain ⟨M_a, hMa⟩ := hK₀_cpt.exists_bound_of_continuousOn (ha_cont.mono hK₀_sub)
    obtain ⟨M_L, hML⟩ := hK.exists_bound_of_continuousOn (hL_cont.mono hKU)
    set m : ℝ := ‖a_lim z₀‖
    have hm : 0 < m := norm_pos_iff.mpr (ha_ne z₀ (hK₀_sub hz₀))
    set Ma : ℝ := max M_a 1; set ML : ℝ := max M_L 1
    have hMa_pos : 0 < Ma := by positivity
    have hML_pos : 0 < ML := by positivity
    set den_min : ℝ := m ^ 4 / 4
    have hden_pos : 0 < den_min := by positivity
    set δ_F : ℝ := ε * den_min / (2 * Ma ^ 2)
    set δ_a : ℝ := min (m / 2) (ε * den_min / (2 * ML * (2 * Ma + m / 2)))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hF K hKU hK) δ_F (by positivity),
        Metric.tendstoUniformlyOn_iff.mp (ha K₀ hK₀_sub hK₀_cpt) δ_a
          (lt_min (half_pos hm) (by positivity))] with n hnF hna p hp
    have hp1 : p.1 ∈ K₀ := Or.inl ⟨p, hp, rfl⟩
    have hp2 : p.2 ∈ K₀ := Or.inr ⟨p, hp, rfl⟩
    have hF_bd : ‖L p - F n p‖ < δ_F := by simpa [dist_eq_norm] using hnF p hp
    have ha1_bd : ‖a_lim p.1 - a n p.1‖ < δ_a := by simpa [dist_eq_norm] using hna p.1 hp1
    have ha2_bd : ‖a_lim p.2 - a n p.2‖ < δ_a := by simpa [dist_eq_norm] using hna p.2 hp2
    have hlim1_lo : m ≤ ‖a_lim p.1‖ := hmin hp1
    have hlim2_lo : m ≤ ‖a_lim p.2‖ := hmin hp2
    have hlim1_hi : ‖a_lim p.1‖ ≤ Ma := (hMa p.1 hp1).trans (le_max_left _ _)
    have hlim2_hi : ‖a_lim p.2‖ ≤ Ma := (hMa p.2 hp2).trans (le_max_left _ _)
    have hL_hi : ‖L p‖ ≤ ML := (hML p hp).trans (le_max_left _ _)
    have hδa_le1 : δ_a ≤ m / 2 := min_le_left _ _
    have ha1_lo : m / 2 ≤ ‖a n p.1‖ := by linarith [norm_sub_norm_le (a_lim p.1) (a n p.1)]
    have ha2_lo : m / 2 ≤ ‖a n p.2‖ := by linarith [norm_sub_norm_le (a_lim p.2) (a n p.2)]
    have ha1_hi : ‖a n p.1‖ ≤ Ma + m / 2 := by
      have htri : ‖a n p.1‖ ≤ ‖a_lim p.1‖ + ‖a_lim p.1 - a n p.1‖ := by
        rw [norm_sub_rev, add_comm]
        simpa [sub_add_cancel] using norm_add_le (a n p.1 - a_lim p.1) (a_lim p.1)
      linarith
    have han1_ne : a n p.1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have han2_ne : a n p.2 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hsub_eq : L p / (a_lim p.1 * a_lim p.2) - F n p / (a n p.1 * a n p.2) =
        ((L p - F n p) * (a_lim p.1 * a_lim p.2) -
          L p * (a_lim p.1 * a_lim p.2 - a n p.1 * a n p.2)) /
        ((a_lim p.1 * a_lim p.2) * (a n p.1 * a n p.2)) := by
      field_simp [ha_ne p.1 (hKU hp).1, ha_ne p.2 (hKU hp).2, han1_ne, han2_ne]; ring
    have hprod_diff : ‖a_lim p.1 * a_lim p.2 - a n p.1 * a n p.2‖ ≤ δ_a * (2 * Ma + m / 2) := by
      rw [show a_lim p.1 * a_lim p.2 - a n p.1 * a n p.2 =
          (a_lim p.1 - a n p.1) * a_lim p.2 + a n p.1 * (a_lim p.2 - a n p.2) by ring]
      calc ‖(a_lim p.1 - a n p.1) * a_lim p.2 + a n p.1 * (a_lim p.2 - a n p.2)‖
          ≤ ‖a_lim p.1 - a n p.1‖ * ‖a_lim p.2‖ + ‖a n p.1‖ * ‖a_lim p.2 - a n p.2‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
        _ ≤ δ_a * Ma + (Ma + m / 2) * δ_a := by gcongr
        _ = δ_a * (2 * Ma + m / 2) := by ring
    have hden_ge : den_min ≤ ‖(a_lim p.1 * a_lim p.2) * (a n p.1 * a n p.2)‖ := by
      rw [norm_mul, norm_mul, norm_mul]
      calc den_min = (m * m) * ((m / 2) * (m / 2)) := by dsimp only [den_min]; ring
        _ ≤ (‖a_lim p.1‖ * ‖a_lim p.2‖) * (‖a n p.1‖ * ‖a n p.2‖) := by gcongr
    have hterm1 : ‖L p - F n p‖ * (‖a_lim p.1‖ * ‖a_lim p.2‖) < ε * den_min / 2 := by
      have h1 : ‖L p - F n p‖ * (‖a_lim p.1‖ * ‖a_lim p.2‖) < δ_F * Ma ^ 2 := by
        have hle : ‖a_lim p.1‖ * ‖a_lim p.2‖ ≤ Ma ^ 2 := by
          rw [sq]; exact mul_le_mul hlim1_hi hlim2_hi (norm_nonneg _) hMa_pos.le
        exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hF_bd (pow_pos hMa_pos 2))
      have h2 : δ_F * Ma ^ 2 = ε * den_min / 2 := by dsimp only [δ_F]; field_simp [hMa_pos.ne']
      linarith
    have hterm2 : ‖L p‖ * ‖a_lim p.1 * a_lim p.2 - a n p.1 * a n p.2‖ ≤ ε * den_min / 2 := by
      have hpos2 : (0 : ℝ) < 2 * Ma + m / 2 := by positivity
      have h2 : δ_a * (2 * Ma + m / 2) ≤ ε * den_min / (2 * ML) := by
        calc δ_a * (2 * Ma + m / 2)
            ≤ (ε * den_min / (2 * ML * (2 * Ma + m / 2))) * (2 * Ma + m / 2) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hpos2.le
          _ = ε * den_min / (2 * ML) := by field_simp [hML_pos.ne', hpos2.ne']
      calc ‖L p‖ * ‖a_lim p.1 * a_lim p.2 - a n p.1 * a n p.2‖
          ≤ ML * (δ_a * (2 * Ma + m / 2)) := mul_le_mul hL_hi hprod_diff (norm_nonneg _) hML_pos.le
        _ ≤ ML * (ε * den_min / (2 * ML)) := mul_le_mul_of_nonneg_left h2 hML_pos.le
        _ = ε * den_min / 2 := by field_simp [hML_pos.ne']
    have hnum_lt : ‖(L p - F n p) * (a_lim p.1 * a_lim p.2) -
          L p * (a_lim p.1 * a_lim p.2 - a n p.1 * a n p.2)‖ < ε * den_min := by
      calc ‖(L p - F n p) * (a_lim p.1 * a_lim p.2) -
              L p * (a_lim p.1 * a_lim p.2 - a n p.1 * a n p.2)‖
          ≤ ‖(L p - F n p) * (a_lim p.1 * a_lim p.2)‖ +
              ‖L p * (a_lim p.1 * a_lim p.2 - a n p.1 * a n p.2)‖ := norm_sub_le _ _
        _ = ‖L p - F n p‖ * (‖a_lim p.1‖ * ‖a_lim p.2‖) +
              ‖L p‖ * ‖a_lim p.1 * a_lim p.2 - a n p.1 * a n p.2‖ := by simp only [norm_mul]
        _ < ε * den_min := by linarith
    rw [dist_eq_norm, hsub_eq, norm_div]
    exact (div_lt_iff₀ (hden_pos.trans_le hden_ge)).mpr
      (hnum_lt.trans_le (mul_le_mul_of_nonneg_left hden_ge hε.le))
  · exact Filter.Eventually.of_forall fun _ p hp ↦ False.elim (hKne ⟨p, hp⟩)

private lemma profileBetheRateEReal_reindex {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω' ≃ Ω) (d : ℕ) (π ρ : Ω → ℝ) (P Q : Ω → Ω → ℝ) :
    profileBetheRateEReal d (π ∘ e) (fun i j ↦ P (e i) (e j)) (ρ ∘ e) (fun i j ↦ Q (e i) (e j)) =
      profileBetheRateEReal d π P ρ Q := by
  have hsupp_iff : (∀ i j : Ω', P (e i) (e j) = 0 → Q (e i) (e j) = 0) ↔
      (∀ a b : Ω, P a b = 0 → Q a b = 0) :=
    ⟨fun h a b hab ↦ by simpa using h (e.symm a) (e.symm b) (by simpa using hab),
      fun h i j hij ↦ h (e i) (e j) hij⟩
  have hkl1 : finKLDivergence (ρ ∘ e) (π ∘ e) = finKLDivergence ρ π :=
    e.sum_comp fun a ↦ ρ a * Real.log (ρ a / π a)
  have hkl2 : finKLDivergence (Function.uncurry fun i j : Ω' ↦ Q (e i) (e j))
      (Function.uncurry fun i j : Ω' ↦ P (e i) (e j)) =
      finKLDivergence (Function.uncurry Q) (Function.uncurry P) :=
    (e.prodCongr e).sum_comp fun p : Ω × Ω ↦ Q p.1 p.2 * Real.log (Q p.1 p.2 / P p.1 p.2)
  unfold profileBetheRateEReal
  by_cases h : ∀ a b : Ω, P a b = 0 → Q a b = 0
  · rw [ite_eq_left (hsupp_iff.mpr h), ite_eq_left h]
    simp [profileBetheRate, hkl1, hkl2]
  · rw [ite_eq_right (mt hsupp_iff.mp h), ite_eq_right h]

/-- Helper constructing an open overlap box `openOverlapBox e₂ a b` centered at
`x₂₀ = headCoords π₂₀` inside both `Metric.ball x₂₀ δ₀` and (when intersected with probability
matrices) any open neighborhood `W` of `π(t) ⊗ π(t)`. -/
theorem exists_openOverlapBox_centered {k₂ : ℕ} {Ω : Type*} [Fintype Ω]
    (e₂ : Fin (k₂ + 1) ≃ Ω × Ω) {π₀ : Ω → ℝ} (hπ_sum : ∑ a : Ω, π₀ a = 1)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {W : Set (Ω → Ω → ℝ)} (hW_open : IsOpen W)
    (hW_mem : (fun x y : Ω ↦ π₀ x * π₀ y) ∈ W) :
    let x₂₀ : Fin k₂ → ℝ := headCoords fun i ↦ π₀ (e₂ i).1 * π₀ (e₂ i).2
    ∃ a b : Fin k₂ → ℝ,
      x₂₀ ∈ openBox a b ∧ openBox a b ⊆ Metric.ball x₂₀ δ₀ ∧
      ∀ ρ : Ω → Ω → ℝ, ∑ x : Ω, ∑ y : Ω, ρ x y = 1 → ρ ∈ openOverlapBox e₂ a b → ρ ∈ W := by
  intro x₂₀
  let toMat : (Fin k₂ → ℝ) → (Ω → Ω → ℝ) := fun x a b ↦ simplexLift x (e₂.symm (a, b))
  have htoMat_cont : Continuous toMat :=
    continuous_pi fun a ↦ continuous_pi fun b ↦
      (continuous_apply (e₂.symm (a, b))).comp continuous_simplexLift_real
  have hπ₂_sum : ∑ i : Fin (k₂ + 1), π₀ (e₂ i).1 * π₀ (e₂ i).2 = 1 := by
    rw [e₂.sum_comp fun p : Ω × Ω ↦ π₀ p.1 * π₀ p.2, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hπ_sum, mul_one]; exact hπ_sum
  have htoMat_base : toMat x₂₀ = fun x y ↦ π₀ x * π₀ y := by
    ext x y
    change simplexLift (headCoords fun i ↦ π₀ (e₂ i).1 * π₀ (e₂ i).2) (e₂.symm (x, y)) = _
    rw [simplexLift_headCoords hπ₂_sum]; simp
  obtain ⟨δ_W, hδW, hball_W⟩ :=
    Metric.isOpen_iff.mp (hW_open.preimage htoMat_cont) x₂₀ (by rwa [Set.mem_preimage, htoMat_base])
  let δ : ℝ := min δ₀ δ_W
  have hδ : 0 < δ := lt_min hδ₀ hδW
  refine ⟨fun i ↦ x₂₀ i - δ / 2, fun i ↦ x₂₀ i + δ / 2,
    fun i _ ↦ ⟨by linarith, by linarith⟩, fun x hx ↦ ?_, fun ρ hρ_sum hρ_box ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ₀]
    intro i; rcases hx i (Set.mem_univ i) with ⟨hlo, hhi⟩
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_lt_iff]
    have hle : δ ≤ δ₀ := min_le_left _ _
    constructor <;> linarith
  · let ρ' : Fin (k₂ + 1) → ℝ := fun i ↦ ρ (e₂ i).1 (e₂ i).2
    have hρ'_sum : ∑ i : Fin (k₂ + 1), ρ' i = 1 := by
      simpa [ρ', Fintype.sum_prod_type] using
        (e₂.sum_comp fun p : Ω × Ω ↦ ρ p.1 p.2).trans (by rwa [Fintype.sum_prod_type])
    have hmem_W : toMat (headCoords ρ') ∈ W := hball_W <| by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδW]
      intro i; rcases hρ_box i (Set.mem_univ i) with ⟨hlo, hhi⟩
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_lt_iff]
      dsimp only [headCoords, ρ'] at hlo hhi ⊢
      have hle : δ ≤ δ_W := min_le_right _ _
      constructor <;> linarith
    have heq : toMat (headCoords ρ') = ρ := by
      ext x y
      change simplexLift (headCoords ρ') (e₂.symm (x, y)) = ρ x y
      rw [simplexLift_headCoords hρ'_sum]; simp [ρ']
    rwa [heq] at hmem_W

/-- Bundled conclusion of **Lemma 5.5, Parts (1)–(2)** (`lem:local-profile-moments`) for a
`BetheKernel Ω` with paired state enumeration `e₂ : Fin (k₂ + 1) ≃ Ω × Ω` around real `t ∈ U₀`. -/
@[expose] def LocalProfileMomentsProp {k₂ : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (d : ℕ) (bk : BetheKernel Ω) (e₂ : Fin (k₂ + 1) ≃ Ω × Ω) (U₀ : Set ℂ) (t : ℝ) : Prop :=
  let x₂₀ : Fin k₂ → ℝ :=
    headCoords fun i ↦ (bk.π (t : ℂ) (e₂ i).1).re * (bk.π (t : ℂ) (e₂ i).2).re
  ∃ (δ₀ c : ℝ), 0 < δ₀ ∧ 0 < c ∧
    ∀ a b : Fin k₂ → ℝ, x₂₀ ∈ openBox a b → openBox a b ⊆ Metric.ball x₂₀ δ₀ →
      let B : Set (Ω → Ω → ℝ) := openOverlapBox e₂ a b
      ∃ (r₀ : ℝ) (sqrtDetR₁ : ℂ → ℂ) (sqrtDetTensor : ℂ × ℂ → ℂ),
        0 < r₀ ∧ Metric.ball (t : ℂ) r₀ ⊆ U₀ ∧
        DifferentiableOn ℂ sqrtDetR₁ (Metric.ball (t : ℂ) r₀) ∧
        DifferentiableOn ℂ sqrtDetTensor (Metric.ball (t : ℂ) r₀ ×ˢ Metric.ball (t : ℂ) r₀) ∧
        (∀ z ∈ Metric.ball (t : ℂ) r₀, ∀ x : Ω, bk.π z x ≠ 0) ∧
        (∀ z ∈ Metric.ball (t : ℂ) r₀, 0 < (sqrtDetR₁ z).re ∧ sqrtDetR₁ z ≠ 0) ∧
        (∀ p ∈ Metric.ball (t : ℂ) r₀ ×ˢ Metric.ball (t : ℂ) r₀,
          0 < (sqrtDetTensor p).re ∧ sqrtDetTensor p ≠ 0) ∧
        (∀ z ∈ Metric.ball (t : ℂ) r₀,
          sqrtDetR₁ z ^ 2 = (1 - ((d : ℂ) - 1) • bk.RMat z).det) ∧
        (∀ p ∈ Metric.ball (t : ℂ) r₀ ×ˢ Metric.ball (t : ℂ) r₀,
          sqrtDetTensor p ^ 2 =
            (1 - ((d : ℂ) - 1) • tensorCenteredKernel bk p.1 p.2).det) ∧
        sqrtDetR₁ (t : ℂ) =
          (Real.sqrt ((1 - ((d : ℂ) - 1) • bk.RMat (t : ℂ)).det).re : ℂ) ∧
        sqrtDetTensor ((t : ℂ), (t : ℂ)) =
          (Real.sqrt ((1 - ((d : ℂ) - 1) •
            tensorCenteredKernel bk (t : ℂ) (t : ℂ)).det).re : ℂ) ∧
        TendstoLocallyUniformlyOn (cmFirstMoment d · bk) (fun z ↦ (sqrtDetR₁ z)⁻¹)
          (atTop ⊓ Filter.principal {n | Even (d * n)}) (Metric.ball (t : ℂ) r₀) ∧
        (∀ K ⊆ Metric.ball (t : ℂ) r₀, IsCompact K →
          ∀ᶠ n in atTop ⊓ Filter.principal {n | Even (d * n)},
            ∀ z ∈ K, cmFirstMoment d n bk z ≠ 0) ∧
        TendstoLocallyUniformlyOn
          (fun n (p : ℂ × ℂ) ↦ cmLocalSecondMoment d n bk B p.1 p.2 /
            (cmFirstMoment d n bk p.1 * cmFirstMoment d n bk p.2))
          (fun p ↦ (sqrtDetTensor p)⁻¹)
          (atTop ⊓ Filter.principal {n | Even (d * n)})
          (Metric.ball (t : ℂ) r₀ ×ˢ Metric.ball (t : ℂ) r₀) ∧
        (∀ s u : ℝ, (s : ℂ) ∈ Metric.ball (t : ℂ) r₀ → (u : ℂ) ∈ Metric.ball (t : ℂ) r₀ →
          (∀ x y : Ω, (bk.P (s : ℂ) x y).im = 0) →
          (∀ x y : Ω, (bk.P (u : ℂ) x y).im = 0) →
          (∀ x y : Ω, 0 ≤ (bk.P (s : ℂ) x y).re) →
          (∀ x y : Ω, 0 ≤ (bk.P (u : ℂ) x y).re) →
          ∀ (ρ : Ω × Ω → ℝ) (Q : Ω × Ω → Ω × Ω → ℝ),
            IsEdgeMarginal ρ Q → (fun x y ↦ ρ (x, y)) ∈ B →
            pairedBetheRateEReal d
              (fun x ↦ (bk.π (s : ℂ) x).re) (fun x ↦ (bk.π (u : ℂ) x).re)
              (fun x y ↦ (bk.P (s : ℂ) x y).re) (fun x y ↦ (bk.P (u : ℂ) x y).re) ρ Q ≤
              ((-c * ((∑ p : Ω × Ω,
                  (ρ p - (bk.π (s : ℂ) p.1).re * (bk.π (u : ℂ) p.2).re) ^ 2) +
                ∑ p : Ω × Ω, ∑ q : Ω × Ω,
                  (Q p q - (bk.P (s : ℂ) p.1 q.1).re * (bk.P (u : ℂ) p.2 q.2).re) ^ 2) : ℝ) :
                EReal))

/-- **Lemma 5.5, Parts (1)–(2) (`lem:local-profile-moments`)**:
for `d ≥ 3` and any Bethe kernel `bk` on a finite nonempty spin space `Ω` holomorphic near real
`t`, satisfying `StrictKS bk d t`, `((d : ℝ) - 1) * κ.re < 1` for nonconstant `κ`, and the
Proposition 5.3(2) quadratic bound `ρᵀ M(t) ρ ≤ 1`, `LocalProfileMomentsProp d bk e₂ U₀ t`
holds. -/
theorem lem_local_profile_moments_part1_part2 {k₂ : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {d : ℕ} (hd : 3 ≤ d) {bk : BetheKernel Ω} (e₂ : Fin (k₂ + 1) ≃ Ω × Ω)
    {U₀ : Set ℂ} (hU₀ : IsOpen U₀) {t : ℝ} (ht : (t : ℂ) ∈ U₀)
    (hP_an : ∀ a b : Ω, AnalyticOnNhd ℂ (fun z ↦ bk.P z a b) U₀)
    (hP_sum : ∀ z ∈ U₀, ∑ a : Ω, ∑ b : Ω, bk.P z a b = 1)
    (hP_real : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hP_nn : ∀ a b : Ω, 0 ≤ (bk.P (t : ℂ) a b).re)
    (hπ_pos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hKS : StrictKS bk d t)
    (hupper : ∀ κ : ℂ, IsNonconstantEigenvalue bk (t : ℂ) κ → ((d : ℝ) - 1) * κ.re < 1)
    (hquad : ∀ ρ : Ω → ℝ, (∀ a : Ω, 0 ≤ ρ a) → ∑ a : Ω, ρ a = 1 →
      ∑ a : Ω, ∑ b : Ω,
        ρ a * ((bk.P (t : ℂ) a b).re / ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re)) * ρ b ≤ 1) :
    LocalProfileMomentsProp d bk e₂ U₀ t := by
  unfold LocalProfileMomentsProp
  intro x₂₀
  -- Step 1: First-moment asymptotics on `ball t r₁`.
  obtain ⟨r₁, sqrtDetR₁, hr₁, hr₁_U₀, hsqrtR₁_diff, hπ_ne_r₁, hsqrtR₁_pos, hsqrtR₁_sq,
      hsqrtR₁_base, hfirst_lim, hfirst_ne⟩ :=
    lem_first_moment_asymp hd hU₀ ht hP_an hP_sum hP_real hP_nn hπ_pos hKS hupper hquad
  -- Step 2: Paired kernel family `P₂` on `Fin (k₂ + 1)` parametrized by `ζ : Fin 2 → ℂ`.
  let U₀₂ : Set (Fin 2 → ℂ) := {ζ | ζ 0 ∈ U₀ ∧ ζ 1 ∈ U₀}
  let P₂ : (Fin 2 → ℂ) → Matrix (Fin (k₂ + 1)) (Fin (k₂ + 1)) ℂ := fun ζ ↦
    (pairedEdgeMatrix (Matrix.of (bk.P (ζ 0))) (Matrix.of (bk.P (ζ 1)))).submatrix e₂ e₂
  have hU₀₂_open : IsOpen U₀₂ :=
    (hU₀.preimage (continuous_apply 0)).inter (hU₀.preimage (continuous_apply 1))
  have ht₂_mem : ofRealVec (fun _ : Fin 2 ↦ t) ∈ U₀₂ := ⟨ht, ht⟩
  have hP₂_an : ∀ i j, AnalyticOnNhd ℂ (fun ζ ↦ P₂ ζ i j) U₀₂ := fun i j ζ hζ ↦
    ((hP_an (e₂ i).1 (e₂ j).1 (ζ 0) hζ.1).comp
      (f := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2)).analyticAt ζ)).mul
    ((hP_an (e₂ i).2 (e₂ j).2 (ζ 1) hζ.2).comp
      (f := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (1 : Fin 2))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (1 : Fin 2)).analyticAt ζ))
  have hP₂_symm : ∀ ζ ∈ U₀₂, (P₂ ζ).IsSymm := fun ζ _ ↦ by
    ext i j
    simp only [Matrix.transpose_apply, P₂, Matrix.submatrix_apply, pairedEdgeMatrix,
      Matrix.of_apply, bk.P_symm (ζ 0) (e₂ j).1 (e₂ i).1, bk.P_symm (ζ 1) (e₂ j).2 (e₂ i).2]
  have hP₂_vm : ∀ ζ i, vertexMarginal (P₂ ζ) i = bk.π (ζ 0) (e₂ i).1 * bk.π (ζ 1) (e₂ i).2 := by
    intro ζ i
    simp only [vertexMarginal, P₂, Matrix.submatrix_apply, pairedEdgeMatrix, Matrix.of_apply]
    rw [e₂.sum_comp fun q : Ω × Ω ↦ bk.P (ζ 0) (e₂ i).1 q.1 * bk.P (ζ 1) (e₂ i).2 q.2,
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
  have hP₂_sum : ∀ ζ ∈ U₀₂, ∑ i : Fin (k₂ + 1), ∑ j : Fin (k₂ + 1), P₂ ζ i j = 1 := fun ζ hζ ↦ by
    simp_rw [show ∀ i, ∑ j : Fin (k₂ + 1), P₂ ζ i j = bk.π (ζ 0) (e₂ i).1 * bk.π (ζ 1) (e₂ i).2
      from hP₂_vm ζ]
    rw [e₂.sum_comp fun p : Ω × Ω ↦ bk.π (ζ 0) p.1 * bk.π (ζ 1) p.2, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hs0 : ∑ x : Ω, bk.π (ζ 0) x = 1 := hP_sum (ζ 0) hζ.1
    have hs1 : ∑ x : Ω, bk.π (ζ 1) x = 1 := hP_sum (ζ 1) hζ.2
    simp [hs0, hs1]
  have hP₂_t_real : ∀ i j, (P₂ (ofRealVec fun _ : Fin 2 ↦ t) i j).im = 0 := fun i j ↦ by
    simp [P₂, pairedEdgeMatrix, ofRealVec, hP_real]
  have hP₂_t_nn : ∀ i j, 0 ≤ (P₂ (ofRealVec fun _ : Fin 2 ↦ t) i j).re := fun i j ↦ by
    simp only [P₂, Matrix.submatrix_apply, pairedEdgeMatrix, Matrix.of_apply, ofRealVec,
      Complex.mul_re, hP_real, mul_zero, sub_zero]
    exact mul_nonneg (hP_nn _ _) (hP_nn _ _)
  have hπ_sum_real : ∑ x : Ω, (bk.π (t : ℂ) x).re = 1 := by
    simpa [BetheKernel.π, Complex.re_sum] using congrArg Complex.re (hP_sum (t : ℂ) ht)
  have hπ_im_t : ∀ x : Ω, (bk.π (t : ℂ) x).im = 0 := fun x ↦ by simp [BetheKernel.π, hP_real]
  have hπ₂_t_re : ∀ i : Fin (k₂ + 1),
      (vertexMarginal (P₂ (ofRealVec fun _ : Fin 2 ↦ t)) i).re =
        (bk.π (t : ℂ) (e₂ i).1).re * (bk.π (t : ℂ) (e₂ i).2).re := fun i ↦ by
    rw [hP₂_vm, Complex.mul_re]; simp only [ofRealVec, hπ_im_t, mul_zero, sub_zero]
  have hspec₂ : LocalSpectrumCond d
      (fun i ↦ (vertexMarginal (P₂ (ofRealVec fun _ : Fin 2 ↦ t)) i).re)
      (Matrix.of fun i j ↦ (P₂ (ofRealVec fun _ : Fin 2 ↦ t) i j).re) := by
    have hbase := localSpectrumCond_paired_of_strictKS (by omega) hP_real hπ_pos hπ_sum_real
      hKS hupper
    convert localSpectrumCond_reindex hbase e₂ using 1
    · funext i; exact hπ₂_t_re i
    · ext i j; simp [P₂, pairedEdgeMatrix, ofRealVec, Complex.mul_re, hP_real]
  -- Step 3: Apply `lem_local_moments` and `lem_local_gap_ereal` to `P₂`.
  obtain ⟨δ_mom, _, _, _, _, hδ_mom, _, _, _, _, _, _, _, _, _, _, _, hloc₂⟩ :=
    lem_local_moments (k := k₂) (k_par := 2) (d := d) (by omega) hU₀₂_open ht₂_mem
      hP₂_an hP₂_symm hP₂_sum hP₂_t_real hP₂_t_nn hspec₂
  obtain ⟨B₀, U_R, c, hB₀_open, hπ₂₀_B₀, hUR_open, ht₂_UR, hc_pos, hgap₂⟩ :=
    lem_local_gap_ereal (k := k₂) (k_par := 2) (d := d) (by omega) hU₀₂_open ht₂_mem
      hP₂_an hP₂_symm hP₂_sum hP₂_t_real hspec₂
  have hx₂₀_eq : x₂₀ = headCoords fun i ↦
      (vertexMarginal (P₂ (ofRealVec fun _ : Fin 2 ↦ t)) i).re := by
    funext i; exact (hπ₂_t_re i.castSucc).symm
  have hlift_base : simplexLift x₂₀ =
      fun i ↦ (vertexMarginal (P₂ (ofRealVec fun _ : Fin 2 ↦ t)) i).re := by
    rw [hx₂₀_eq]; exact simplexLift_headCoords hspec₂.2.1
  obtain ⟨δ_gap, hδ_gap, hball_gap⟩ := Metric.isOpen_iff.mp
    (hB₀_open.preimage continuous_simplexLift_real) x₂₀ (by rwa [Set.mem_preimage, hlift_base])
  let toP2R : ℝ × ℝ → (Fin 2 → ℝ) := fun p i ↦ if i = 0 then p.1 else p.2
  have htoP2R_cont : Continuous toP2R :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have ht2R_eq : toP2R (t, t) = fun _ : Fin 2 ↦ t := funext fun i ↦ by fin_cases i <;> rfl
  obtain ⟨r_gap, hr_gap, hrgap_sub⟩ :=
    Metric.isOpen_iff.mp (hUR_open.preimage htoP2R_cont) (t, t) (by rwa [Set.mem_preimage, ht2R_eq])
  let δ₀ : ℝ := min δ_mom δ_gap
  refine ⟨δ₀, c, lt_min hδ_mom hδ_gap, hc_pos, fun a b hx₂₀_box hbox_sub ↦ ?_⟩
  intro B
  obtain ⟨U_B, sqrtDetR₂_p, hUB_open, ht₂_UB, _, hsqrtR₂_diff_p, hsqrtR₂_ne_p, hsqrtR₂_sq_p,
      hsqrtR₂_base_p, _, hbox₂_lim⟩ :=
    hloc₂ a b (by rwa [← hx₂₀_eq])
      ((hbox_sub.trans (Metric.ball_subset_ball (min_le_left _ _))).trans_eq
        (by rw [hx₂₀_eq]))
  let toP2 : ℂ × ℂ → (Fin 2 → ℂ) := fun p i ↦ if i = 0 then p.1 else p.2
  have htoP2_cont : Continuous toP2 :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have htoP2_diff : Differentiable ℂ toP2 :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i <;> [exact differentiable_fst; exact differentiable_snd]
  have ht₂_eq : toP2 ((t : ℂ), (t : ℂ)) = ofRealVec (fun _ : Fin 2 ↦ t) :=
    funext fun i ↦ by fin_cases i <;> rfl
  obtain ⟨r₂, hr₂, hr₂_sub⟩ :=
    Metric.isOpen_iff.mp (hUB_open.preimage htoP2_cont) ((t : ℂ), (t : ℂ))
      (by rwa [Set.mem_preimage, ht₂_eq])
  let sqrtDetR₂ : ℂ × ℂ → ℂ := fun p ↦ sqrtDetR₂_p (toP2 p)
  let r_init : ℝ := min (min r₁ r₂) r_gap
  have hr_init : 0 < r_init := lt_min (lt_min hr₁ hr₂) hr_gap
  have hrinit_1 : Metric.ball (t : ℂ) r_init ⊆ Metric.ball (t : ℂ) r₁ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hrinit_2 : Metric.ball (t : ℂ) r_init ×ˢ Metric.ball (t : ℂ) r_init ⊆ toP2 ⁻¹' U_B :=
    fun p hp ↦ hr₂_sub (Metric.mem_ball.mpr <| by
      rw [Prod.dist_eq]
      have hle : r_init ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
      exact max_lt ((Metric.mem_ball.mp hp.1).trans_le hle)
        ((Metric.mem_ball.mp hp.2).trans_le hle))
  let sqrtDetTensor : ℂ × ℂ → ℂ := fun p ↦ sqrtDetR₂ p / (sqrtDetR₁ p.1 * sqrtDetR₁ p.2)
  have hsqrtR₂_diff_init :
      DifferentiableOn ℂ sqrtDetR₂ (Metric.ball (t : ℂ) r_init ×ˢ Metric.ball (t : ℂ) r_init) :=
    hsqrtR₂_diff_p.comp htoP2_diff.differentiableOn hrinit_2
  have hsqrtT_diff_init :
      DifferentiableOn ℂ sqrtDetTensor
        (Metric.ball (t : ℂ) r_init ×ˢ Metric.ball (t : ℂ) r_init) := by
    have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ sqrtDetR₁ p.1)
        (Metric.ball (t : ℂ) r_init ×ˢ Metric.ball (t : ℂ) r_init) :=
      hsqrtR₁_diff.comp differentiableOn_fst fun _ hp ↦ hrinit_1 hp.1
    have h2 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ sqrtDetR₁ p.2)
        (Metric.ball (t : ℂ) r_init ×ˢ Metric.ball (t : ℂ) r_init) :=
      hsqrtR₁_diff.comp differentiableOn_snd fun _ hp ↦ hrinit_1 hp.2
    have hinv : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (sqrtDetR₁ p.1 * sqrtDetR₁ p.2)⁻¹)
        (Metric.ball (t : ℂ) r_init ×ˢ Metric.ball (t : ℂ) r_init) :=
      (h1.fun_mul h2).inv fun p hp ↦
        mul_ne_zero (hsqrtR₁_pos p.1 (hrinit_1 hp.1)).2 (hsqrtR₁_pos p.2 (hrinit_1 hp.2)).2
    exact (hsqrtR₂_diff_init.fun_mul hinv).congr fun p _ ↦ by simp [sqrtDetTensor, div_eq_mul_inv]
  have hsqrtR₂_re_t : 0 < (sqrtDetR₂ ((t : ℂ), (t : ℂ))).re ∧
      (sqrtDetR₂ ((t : ℂ), (t : ℂ))).im = 0 := by
    have hne : sqrtDetR₂ ((t : ℂ), (t : ℂ)) ≠ 0 := by
      dsimp only [sqrtDetR₂]; rw [ht₂_eq]; exact hsqrtR₂_ne_p _ ht₂_UB
    have hbase : sqrtDetR₂ ((t : ℂ), (t : ℂ)) =
        (Real.sqrt (1 - ((d : ℝ) - 1) • centeredKernel
          (fun i ↦ (vertexMarginal (P₂ (ofRealVec fun _ : Fin 2 ↦ t)) i).re)
          (Matrix.of fun i j ↦ (P₂ (ofRealVec fun _ : Fin 2 ↦ t) i j).re)).det : ℂ) := by
      dsimp only [sqrtDetR₂]; rw [ht₂_eq]; exact hsqrtR₂_base_p
    refine ⟨?_, by rw [hbase, Complex.ofReal_im]⟩
    rw [hbase, Complex.ofReal_re]
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm fun h0 ↦ hne (by rw [hbase, h0]; simp))
  have hsqrtT_re_t : 0 < (sqrtDetTensor ((t : ℂ), (t : ℂ))).re ∧
      (sqrtDetTensor ((t : ℂ), (t : ℂ))).im = 0 := by
    have h1 : sqrtDetR₁ (t : ℂ) = ((sqrtDetR₁ (t : ℂ)).re : ℂ) := by simp [hsqrtR₁_base]
    have h2 : sqrtDetR₂ ((t : ℂ), (t : ℂ)) = ((sqrtDetR₂ ((t : ℂ), (t : ℂ))).re : ℂ) :=
      Complex.ext rfl hsqrtR₂_re_t.2
    have h3 : sqrtDetTensor ((t : ℂ), (t : ℂ)) =
        (((sqrtDetR₂ ((t : ℂ), (t : ℂ))).re /
          ((sqrtDetR₁ (t : ℂ)).re * (sqrtDetR₁ (t : ℂ)).re) : ℝ) : ℂ) := by
      simp only [sqrtDetTensor]; conv_lhs => rw [h2, h1, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    have hr1_pos := (hsqrtR₁_pos (t : ℂ) (Metric.mem_ball_self hr₁)).1
    have hr2_pos := hsqrtR₂_re_t.1
    rw [h3, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩
  obtain ⟨r_re, hr_re, hrre_sub⟩ := Metric.mem_nhds_iff.mp <|
    (Complex.continuous_re.continuousAt.comp
      (hsqrtT_diff_init.continuousOn.continuousAt
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          ⟨Metric.mem_ball_self hr_init, Metric.mem_ball_self hr_init⟩))).eventually
      (isOpen_Ioi.mem_nhds hsqrtT_re_t.1)
  let r₀ : ℝ := min r_init r_re
  have hr₀ : 0 < r₀ := lt_min hr_init hr_re
  have hr₀_init : Metric.ball (t : ℂ) r₀ ⊆ Metric.ball (t : ℂ) r_init :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hr₀_1 : Metric.ball (t : ℂ) r₀ ⊆ Metric.ball (t : ℂ) r₁ := hr₀_init.trans hrinit_1
  have hr₀_prod_init : Metric.ball (t : ℂ) r₀ ×ˢ Metric.ball (t : ℂ) r₀ ⊆
      Metric.ball (t : ℂ) r_init ×ˢ Metric.ball (t : ℂ) r_init :=
    Set.prod_mono hr₀_init hr₀_init
  have hsqrtT_pos_ne : ∀ p ∈ Metric.ball (t : ℂ) r₀ ×ˢ Metric.ball (t : ℂ) r₀,
      0 < (sqrtDetTensor p).re ∧ sqrtDetTensor p ≠ 0 := by
    intro p hp
    have hre_p : 0 < (sqrtDetTensor p).re := hrre_sub (Metric.mem_ball.mpr <| by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hp.1).trans_le (min_le_right _ _))
        ((Metric.mem_ball.mp hp.2).trans_le (min_le_right _ _)))
    exact ⟨hre_p, fun h0 ↦ hre_p.ne' (by simp [h0])⟩
  have hsqrtT_sq : ∀ p ∈ Metric.ball (t : ℂ) r₀ ×ˢ Metric.ball (t : ℂ) r₀,
      sqrtDetTensor p ^ 2 = (1 - ((d : ℂ) - 1) • tensorCenteredKernel bk p.1 p.2).det := by
    intro ⟨z, w⟩ ⟨hz, hw⟩
    have hsq2 : sqrtDetR₂ (z, w) ^ 2 =
        (1 - ((d : ℂ) - 1) • centeredKernel (vertexMarginal (P₂ (toP2 (z, w))))
          (P₂ (toP2 (z, w)))).det :=
      hsqrtR₂_sq_p (toP2 (z, w)) (hrinit_2 ⟨hr₀_init hz, hr₀_init hw⟩)
    have hfac := det_paired_centeredKernel_eq bk e₂
      (hπ_ne_r₁ z (hr₀_1 hz)) (hπ_ne_r₁ w (hr₀_1 hw))
      (hP_sum z (hr₁_U₀ (hr₀_1 hz))) (hP_sum w (hr₁_U₀ (hr₀_1 hw))) ((d : ℂ) - 1)
    have hP₂_eq : P₂ (toP2 (z, w)) =
        (pairedEdgeMatrix (Matrix.of (bk.P z)) (Matrix.of (bk.P w))).submatrix e₂ e₂ := rfl
    rw [hP₂_eq, hfac] at hsq2
    have h1z := hsqrtR₁_sq z (hr₀_1 hz)
    have h1w := hsqrtR₁_sq w (hr₀_1 hw)
    have hnz : sqrtDetR₁ z ≠ 0 := (hsqrtR₁_pos z (hr₀_1 hz)).2
    have hnw : sqrtDetR₁ w ≠ 0 := (hsqrtR₁_pos w (hr₀_1 hw)).2
    simp only [sqrtDetTensor, div_pow, mul_pow, hsq2, ← h1z, ← h1w]
    field_simp [hnz, hnw]
  have hsqrtT_base : sqrtDetTensor ((t : ℂ), (t : ℂ)) =
      (Real.sqrt ((1 - ((d : ℂ) - 1) •
        tensorCenteredKernel bk (t : ℂ) (t : ℂ)).det).re : ℂ) := by
    have hdet_im : ((1 - ((d : ℂ) - 1) •
        tensorCenteredKernel bk (t : ℂ) (t : ℂ)).det).im = 0 := by
      rw [← hsqrtT_sq ((t : ℂ), (t : ℂ)) ⟨Metric.mem_ball_self hr₀, Metric.mem_ball_self hr₀⟩]
      simp [sq, Complex.mul_im, hsqrtT_re_t.2]
    exact (eq_ofReal_sqrt_of_sq_eq_of_re_pos hsqrtT_re_t.1
      ((hsqrtT_sq _ ⟨Metric.mem_ball_self hr₀, Metric.mem_ball_self hr₀⟩).trans
        (Complex.ext rfl hdet_im))).2
  -- Step 4: Locally uniform convergence of paired local second moment and its ratio.
  have hpaired_lim : TendstoLocallyUniformlyOn
      (fun n (p : ℂ × ℂ) ↦ cmLocalSecondMoment d n bk B p.1 p.2)
      (fun p ↦ (sqrtDetR₂ p)⁻¹) (atTop ⊓ Filter.principal {n | Even (d * n)})
      (Metric.ball (t : ℂ) r₀ ×ˢ Metric.ball (t : ℂ) r₀) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (Metric.isOpen_ball.prod Metric.isOpen_ball)]
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUB_open] at hbox₂_lim
    intro K hK_sub hK_cpt
    have hK_img : toP2 '' K ⊆ U_B := by
      rintro _ ⟨p, hp, rfl⟩; exact hrinit_2 (hr₀_prod_init (hK_sub hp))
    have hlimK := hbox₂_lim (toP2 '' K) hK_img (hK_cpt.image htoP2_cont)
    rw [Metric.tendstoUniformlyOn_iff] at hlimK ⊢
    intro ε hε
    filter_upwards [hlimK ε hε] with n hn p hp
    rw [cmLocalSecondMoment_eq_sum_fixedDensityWeight d n bk e₂ a b p.1 p.2]
    exact hn (toP2 p) ⟨p, hp, rfl⟩
  have hratio_lim : TendstoLocallyUniformlyOn
      (fun n (p : ℂ × ℂ) ↦ cmLocalSecondMoment d n bk B p.1 p.2 /
        (cmFirstMoment d n bk p.1 * cmFirstMoment d n bk p.2))
      (fun p ↦ (sqrtDetTensor p)⁻¹) (atTop ⊓ Filter.principal {n | Even (d * n)})
      (Metric.ball (t : ℂ) r₀ ×ˢ Metric.ball (t : ℂ) r₀) := by
    have hdiv := tendstoLocallyUniformlyOn_div_prod Metric.isOpen_ball hpaired_lim
      ((hsqrtR₂_diff_init.mono hr₀_prod_init).continuousOn.inv₀ fun p hp ↦
        hsqrtR₂_ne_p (toP2 p) (hrinit_2 (hr₀_prod_init hp)))
      (hfirst_lim.mono hr₀_1)
      ((hsqrtR₁_diff.mono hr₀_1).continuousOn.inv₀ fun z hz ↦ (hsqrtR₁_pos z (hr₀_1 hz)).2)
      (fun z hz ↦ inv_ne_zero (hsqrtR₁_pos z (hr₀_1 hz)).2)
    refine hdiv.congr_right fun p _ ↦ ?_
    simp only [sqrtDetTensor, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
  refine ⟨r₀, sqrtDetR₁, sqrtDetTensor, hr₀, hr₀_1.trans hr₁_U₀,
    hsqrtR₁_diff.mono hr₀_1, hsqrtT_diff_init.mono hr₀_prod_init,
    fun z hz ↦ hπ_ne_r₁ z (hr₀_1 hz), fun z hz ↦ hsqrtR₁_pos z (hr₀_1 hz), hsqrtT_pos_ne,
    fun z hz ↦ hsqrtR₁_sq z (hr₀_1 hz), hsqrtT_sq, hsqrtR₁_base, hsqrtT_base,
    hfirst_lim.mono hr₀_1, fun K hK ↦ hfirst_ne K (hK.trans hr₀_1), hratio_lim, ?_⟩
  -- Step 5: Paired local quadratic rate gap on `B` (Lemma 5.5(2)).
  intro s u hs hu hPs_im hPu_im hPs_nn hPu_nn ρ Q hmarg hρB
  have hsu_UR : toP2R (s, u) ∈ U_R := hrgap_sub (Metric.mem_ball.mpr <| by
    have hle : r₀ ≤ r_gap := (min_le_left _ _).trans (min_le_right _ _)
    have hs' : dist s t < r_gap := by
      have h1 := (Metric.mem_ball.mp hs).trans_le hle
      simpa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using h1
    have hu' : dist u t < r_gap := by
      have h1 := (Metric.mem_ball.mp hu).trans_le hle
      simpa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using h1
    rw [Prod.dist_eq]; exact max_lt hs' hu')
  let ρ' : Fin (k₂ + 1) → ℝ := ρ ∘ e₂
  let Q' : Fin (k₂ + 1) → Fin (k₂ + 1) → ℝ := fun i j ↦ Q (e₂ i) (e₂ j)
  have hmarg' : IsEdgeMarginal ρ' Q' :=
    ⟨fun i ↦ hmarg.1 (e₂ i), (e₂.sum_comp ρ).trans hmarg.2.1,
      fun i j ↦ hmarg.2.2.1 (e₂ i) (e₂ j), fun i j ↦ hmarg.2.2.2.1 (e₂ i) (e₂ j),
      fun i ↦ (e₂.sum_comp (Q (e₂ i))).trans (hmarg.2.2.2.2 (e₂ i))⟩
  have hρ'_B₀ : ρ' ∈ B₀ := by
    have hhead : headCoords ρ' ∈ openBox a b := hρB
    have hmem : headCoords ρ' ∈ Metric.ball x₂₀ δ_gap :=
      (hbox_sub.trans (Metric.ball_subset_ball (min_le_right _ _))) hhead
    have hlift : simplexLift (headCoords ρ') = ρ' := simplexLift_headCoords hmarg'.2.1
    simpa [hlift] using hball_gap hmem
  have hofR_eq : ofRealVec (toP2R (s, u)) = toP2 ((s : ℂ), (u : ℂ)) :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hP₂_su_im : ∀ i j, (P₂ (ofRealVec (toP2R (s, u))) i j).im = 0 := fun i j ↦ by
    rw [hofR_eq]; simp [P₂, pairedEdgeMatrix, toP2, hPs_im, hPu_im]
  have hPm_pt : ∀ i j, (P₂ (ofRealVec (toP2R (s, u))) i j).re =
      (bk.P (s : ℂ) (e₂ i).1 (e₂ j).1).re * (bk.P (u : ℂ) (e₂ i).2 (e₂ j).2).re := fun i j ↦ by
    rw [hofR_eq]; simp [P₂, pairedEdgeMatrix, toP2, Complex.mul_re, hPs_im, hPu_im]
  have hP₂_su_nn : ∀ i j, 0 ≤ (P₂ (ofRealVec (toP2R (s, u))) i j).re := fun i j ↦ by
    rw [hPm_pt]; exact mul_nonneg (hPs_nn _ _) (hPu_nn _ _)
  have hgap_app := (hgap₂ (toP2R (s, u)) hsu_UR).2 hP₂_su_im hP₂_su_nn ρ' hρ'_B₀ Q' hmarg'
  have hπs_im : ∀ x : Ω, (bk.π (s : ℂ) x).im = 0 := fun x ↦ by simp [BetheKernel.π, hPs_im]
  have hπu_im : ∀ x : Ω, (bk.π (u : ℂ) x).im = 0 := fun x ↦ by simp [BetheKernel.π, hPu_im]
  have hvm_pt : ∀ i, (vertexMarginal (P₂ (ofRealVec (toP2R (s, u)))) i).re =
      (bk.π (s : ℂ) (e₂ i).1).re * (bk.π (u : ℂ) (e₂ i).2).re := fun i ↦ by
    rw [hofR_eq, hP₂_vm]; simp [toP2, Complex.mul_re, hπs_im, hπu_im]
  simp_rw [hvm_pt, hPm_pt] at hgap_app
  have hrate_eq : profileBetheRateEReal d
        (fun i ↦ (bk.π (s : ℂ) (e₂ i).1).re * (bk.π (u : ℂ) (e₂ i).2).re)
        (fun i j ↦ (bk.P (s : ℂ) (e₂ i).1 (e₂ j).1).re * (bk.P (u : ℂ) (e₂ i).2 (e₂ j).2).re)
        ρ' Q' =
      pairedBetheRateEReal d
        (fun x ↦ (bk.π (s : ℂ) x).re) (fun x ↦ (bk.π (u : ℂ) x).re)
        (fun x y ↦ (bk.P (s : ℂ) x y).re) (fun x y ↦ (bk.P (u : ℂ) x y).re) ρ Q :=
    profileBetheRateEReal_reindex e₂ d
      (fun p : Ω × Ω ↦ (bk.π (s : ℂ) p.1).re * (bk.π (u : ℂ) p.2).re) ρ
      (fun p q : Ω × Ω ↦ (bk.P (s : ℂ) p.1 q.1).re * (bk.P (u : ℂ) p.2 q.2).re) Q
  have hsum1 : ∑ i : Fin (k₂ + 1),
        (ρ' i - (bk.π (s : ℂ) (e₂ i).1).re * (bk.π (u : ℂ) (e₂ i).2).re) ^ 2 =
      ∑ p : Ω × Ω, (ρ p - (bk.π (s : ℂ) p.1).re * (bk.π (u : ℂ) p.2).re) ^ 2 :=
    e₂.sum_comp fun p : Ω × Ω ↦ (ρ p - (bk.π (s : ℂ) p.1).re * (bk.π (u : ℂ) p.2).re) ^ 2
  have hsum2 : ∑ i : Fin (k₂ + 1), ∑ j : Fin (k₂ + 1),
        (Q' i j - (bk.P (s : ℂ) (e₂ i).1 (e₂ j).1).re * (bk.P (u : ℂ) (e₂ i).2 (e₂ j).2).re) ^ 2 =
      ∑ p : Ω × Ω, ∑ q : Ω × Ω,
        (Q p q - (bk.P (s : ℂ) p.1 q.1).re * (bk.P (u : ℂ) p.2 q.2).re) ^ 2 := by
    rw [← e₂.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦
      e₂.sum_comp fun q : Ω × Ω ↦
        (Q (e₂ i) q - (bk.P (s : ℂ) (e₂ i).1 q.1).re * (bk.P (u : ℂ) (e₂ i).2 q.2).re) ^ 2
  rw [hrate_eq, hsum1, hsum2] at hgap_app
  exact hgap_app

/-- Convenience wrapper for **Lemma 5.5(1)–(2)** under nonpositive real nonconstant eigenvalues
`κ ≤ 0` (matching the exact hypothesis of Lemma 5.5 in arXiv:2610.40510v2). -/
theorem lem_local_profile_moments_of_nonpos {k₂ : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {d : ℕ} (hd : 3 ≤ d) {bk : BetheKernel Ω} (e₂ : Fin (k₂ + 1) ≃ Ω × Ω)
    {U₀ : Set ℂ} (hU₀ : IsOpen U₀) {t : ℝ} (ht : (t : ℂ) ∈ U₀)
    (hP_an : ∀ a b : Ω, AnalyticOnNhd ℂ (fun z ↦ bk.P z a b) U₀)
    (hP_sum : ∀ z ∈ U₀, ∑ a : Ω, ∑ b : Ω, bk.P z a b = 1)
    (hP_real : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hP_nn : ∀ a b : Ω, 0 ≤ (bk.P (t : ℂ) a b).re)
    (hπ_pos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hKS : StrictKS bk d t)
    (hnonpos : ∀ κ : ℝ, IsNonconstantEigenvalue bk (t : ℂ) (κ : ℂ) → κ ≤ 0) :
    LocalProfileMomentsProp d bk e₂ U₀ t :=
  lem_local_profile_moments_part1_part2 hd e₂ hU₀ ht hP_an hP_sum hP_real hP_nn hπ_pos hKS
    (nonconstant_eigenvalue_upper_of_nonpos (by omega) hP_real hπ_pos hnonpos)
    (fun _ _ hρ1 ↦ quadForm_M_le_one_of_nonpos_eigenvalues
      (P₀ := Matrix.of fun a b ↦ (bk.P (t : ℂ) a b).re)
      (fun a b ↦ Complex.ext rfl (hP_real a b)) hπ_pos
      (by simpa [BetheKernel.π, Complex.re_sum] using congrArg Complex.re (hP_sum (t : ℂ) ht))
      (by ext a b; exact congrArg Complex.re (bk.P_symm (t : ℂ) b a))
      (fun a ↦ by simp [BetheKernel.π, Complex.re_sum]) hnonpos hρ1)

end LocalProfileMoments

/-! ### 5. Explicit Model Specializations: Hardcore and Antiferromagnetic Potts -/

section ModelSpecializations

/-- Explicit **Lemma 5.5(1)–(2)** instantiation for the hardcore model on `Bool`
(`d ≥ 3`, `α ∈ (0, 1/2)`, `StrictKS (hardcoreKernel d) d α`). -/
theorem lem_local_profile_moments_hardcore {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα : 0 < α) (hα2 : α < 1 / 2) (hKS : StrictKS (hardcoreKernel d) d α)
    (e₂ : Fin 4 ≃ Bool × Bool) :
    LocalProfileMomentsProp d (hardcoreKernel d) e₂ Set.univ α :=
  lem_local_profile_moments_of_nonpos (k₂ := 3) (bk := hardcoreKernel d) hd e₂ isOpen_univ
    (Set.mem_univ (α : ℂ))
    (fun a b z _ ↦ by
      cases a <;> cases b
      · change AnalyticAt ℂ (fun w : ℂ ↦ 1 - 2 * w) z
        exact analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
      · exact analyticAt_id
      · exact analyticAt_id
      · exact analyticAt_const)
    (fun z _ ↦ by simp [hardcoreKernel]; ring)
    (fun a b ↦ by cases a <;> cases b <;> simp [hardcoreKernel])
    (fun a b ↦ by cases a <;> cases b <;> simp [hardcoreKernel] <;> linarith)
    (fun a ↦ by cases a <;> simp [hardcoreKernel_π_false, hardcoreKernel_π_true] <;> linarith)
    hKS (fun _ hκ ↦ hardcore_nonconstant_eigenvalue_nonpos d hα hα2 hκ)

/-- Explicit **Lemma 5.5(1)–(2)** instantiation for the antiferromagnetic `q`-state Potts model on
`Fin q` (`d ≥ 3`, `q ≥ 2`, `β ∈ [0, 1]`, `StrictKS (pottsKernel d q) d β`). -/
theorem lem_local_profile_moments_potts {d q k₂ : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hKS : StrictKS (pottsKernel d q) d β)
    (e₂ : Fin (k₂ + 1) ≃ Fin q × Fin q) :
    LocalProfileMomentsProp d (pottsKernel d q) e₂ {z : ℂ | (q : ℂ) - 1 + z ≠ 0} β := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let U₀ : Set ℂ := {z : ℂ | (q : ℂ) - 1 + z ≠ 0}
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdenR : 0 < (q : ℝ) - 1 + β := by linarith
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  have hU₀_open : IsOpen U₀ := isOpen_ne.preimage (continuous_const.add continuous_id)
  have hP_an : ∀ a b : Fin q, AnalyticOnNhd ℂ (fun z ↦ (pottsKernel d q).P z a b) U₀ := by
    intro a b z hz
    have hden_an : AnalyticAt ℂ (fun w : ℂ ↦ (q : ℂ) * ((q : ℂ) - 1 + w)) z :=
      analyticAt_const.mul (analyticAt_const.add analyticAt_id)
    have hden_ne : (q : ℂ) * ((q : ℂ) - 1 + z) ≠ 0 := mul_ne_zero hqC hz
    by_cases hab : a = b
    · have h : AnalyticAt ℂ (fun w : ℂ ↦ w / ((q : ℂ) * ((q : ℂ) - 1 + w))) z :=
        (analyticAt_id (𝕜 := ℂ)).div hden_an hden_ne
      simpa only [pottsKernel, hab, ↓reduceIte] using h
    · have h : AnalyticAt ℂ (fun w : ℂ ↦ (1 : ℂ) / ((q : ℂ) * ((q : ℂ) - 1 + w))) z :=
        analyticAt_const.div hden_an hden_ne
      simpa only [pottsKernel, hab, ↓reduceIte] using h
  have hP_sum : ∀ z ∈ U₀, ∑ a : Fin q, ∑ b : Fin q, (pottsKernel d q).P z a b = 1 := by
    intro z hz
    have hrow : ∀ a : Fin q, ∑ b : Fin q, (pottsKernel d q).P z a b = 1 / (q : ℂ) :=
      fun a ↦ pottsKernel_π d (by omega) hz a
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hqC]
  have hden_eq : (q : ℂ) * ((q : ℂ) - 1 + (β : ℂ)) =
      (((q : ℝ) * ((q : ℝ) - 1 + β) : ℝ) : ℂ) := by push_cast; rfl
  have hP_real : ∀ a b : Fin q, ((pottsKernel d q).P (β : ℂ) a b).im = 0 := fun a b ↦ by
    by_cases hab : a = b
    · simp only [pottsKernel, hab, ↓reduceIte, hden_eq, ← Complex.ofReal_div, Complex.ofReal_im]
    · simp only [pottsKernel, hab, ↓reduceIte]
      rw [hden_eq, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_im]
  have hP_nn : ∀ a b : Fin q, 0 ≤ ((pottsKernel d q).P (β : ℂ) a b).re := fun a b ↦ by
    by_cases hab : a = b
    · simp only [pottsKernel, hab, ↓reduceIte, hden_eq, ← Complex.ofReal_div, Complex.ofReal_re]
      positivity
    · simp only [pottsKernel, hab, ↓reduceIte]
      rw [hden_eq, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      positivity
  have hπ_pos : ∀ a : Fin q, 0 < ((pottsKernel d q).π (β : ℂ) a).re := fun a ↦ by
    rw [pottsKernel_π d (by omega) hdenC a]
    simp only [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re]
    positivity
  exact lem_local_profile_moments_of_nonpos (bk := pottsKernel d q) hd e₂ hU₀_open hdenC
    hP_an hP_sum hP_real hP_nn hπ_pos hKS
    (fun _ hκ ↦ potts_nonconstant_eigenvalue_nonpos d hq hβ0 hβ1 hκ)

end ModelSpecializations

end Papers.arxiv_2610_40510
