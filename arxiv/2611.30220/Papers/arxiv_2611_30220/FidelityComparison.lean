/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.FidelityExamplesBinary

/-! The trace overlap, squared fidelity, and pairwise lower bounds in Section 6.1. -/

public section
noncomputable section

namespace Papers.arxiv_2611_30220.Fidelity
open Matrix Set Measurement Quadratic Pinching Helstrom
open scoped ComplexOrder MatrixOrder
variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem fidelity_ge_trace_overlap (ρ σ : Matrix D D ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (ρ * σ).trace.re ≤ squaredFidelity ρ σ := by
  classical
  let A := CFC.sqrt (ρ)
  let B := CFC.sqrt (σ)
  let T := CFC.abs (A*B)
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)
  have ha : star A = A := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hb : star B = B := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have haa : A*A = ρ := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hbb : B*B = σ := CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  have h2 : (T*T).trace = (ρ * σ).trace := by
    change (CFC.abs (A*B)*CFC.abs (A*B)).trace = _
    rw [CFC.abs_mul_abs, star_mul, ha,hb]
    calc
      ((B*A)*(A*B)).trace = (B*((A*A)*B)).trace := by simp only [Matrix.mul_assoc]
      _ = (((A*A)*B)*B).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [haa,Matrix.mul_assoc,hbb]
  have htr : (∑ i, hT.isHermitian.eigenvalues i) = T.trace.re := by
    simpa using (congrArg Complex.re hT.isHermitian.trace_eq_sum_eigenvalues).symm
  have hab : (∑ i, |hT.isHermitian.eigenvalues i|) = T.trace.re := by
    simpa only [abs_of_nonneg (hT.eigenvalues_nonneg _)] using htr
  have h := spectral_second_moment hT.isHermitian
  rw [hab,h2] at h
  change _ ≤ T.trace.re^2
  linarith

omit [DecidableEq D] in
private theorem projector_sq (v : D → ℂ) (hv : amplitude v v = 1) :
    projector v * projector v = projector v := by
  simp only [projector, vecMulVec_mul_vecMulVec, show star v ⬝ᵥ v = 1 from hv, one_smul]

omit [DecidableEq D] in
private theorem sandwich (v w : D → ℂ) :
    (projector w * projector v) * projector w = ‖amplitude v w‖^2 • projector w := by
  have hc : amplitude w v = star (amplitude v w) := by
    simp [amplitude,dotProduct,star_sum,mul_comm]
  have hcoef : amplitude w v * amplitude v w = ((‖amplitude v w‖^2 : ℝ):ℂ) := by
    rw [hc,mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  unfold projector
  rw [vecMulVec_mul_vecMulVec,vecMulVec_smul,Matrix.smul_mul,
    vecMulVec_mul_vecMulVec,vecMulVec_smul,smul_smul]
  change (amplitude w v * amplitude v w) • _ = _
  rw [hcoef]
  ext i j
  exact Complex.real_smul.symm

omit [DecidableEq D] in
/-- The squared fidelity of pure signals is their squared overlap. -/
theorem fidelity_pure (v w : D → ℂ) (hv : amplitude v v = 1) (hw : amplitude w w = 1) :
    squaredFidelity (projector v) (projector w) = ‖amplitude v w‖^2 := by
  classical
  have ps (u : D → ℂ) : (projector u).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have root (u : D → ℂ) (hu : amplitude u u = 1) : CFC.sqrt (projector u) = projector u :=
    CFC.sqrt_unique (projector_sq u hu) (ps u).nonneg
  have hab : CFC.abs (projector v*projector w) = ‖amplitude v w‖ • projector w := by
    apply CFC.sqrt_unique _ ((ps w).smul (norm_nonneg _)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul,smul_smul,projector_sq w hw, ← sq,
      star_mul,(ps v).nonneg.isSelfAdjoint.star_eq,(ps w).nonneg.isSelfAdjoint.star_eq]
    calc
      _ = (projector w*projector v)*projector w := (sandwich v w).symm
      _ = (projector w*projector v)*(projector v*projector w) := by
        let W := projector w
        let V := projector v
        change W*V*W = (W*V)*(V*W)
        calc
          _ = W*(V*V)*W := by rw [show V*V=V from projector_sq v hv]
          _ = _ := by simp only [Matrix.mul_assoc]
  change (CFC.abs (CFC.sqrt (projector v)*CFC.sqrt (projector w))).trace.re^2 = _
  rw [root v hv,root w hw,hab,Matrix.trace_smul,
    show (projector w).trace = 1 from by
      simpa only [projector, Matrix.trace_vecMulVec, dotProduct_comm w, amplitude] using hw]
  simp

/-- Sum of the squared fidelities of the unordered pairs, weighted by their priors. -/
@[expose] def montanaro {X : Type*} [Fintype X] [LinearOrder X]
    (p : X → ℝ) (ρ : X → Matrix D D ℂ) :=
  ∑ i, ∑ j, if i < j then p i * p j * squaredFidelity (ρ i) (ρ j) else 0

omit [DecidableEq D] in
theorem statistic_le_montanaro {X : Type*} [Fintype X] [LinearOrder X] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ρ : X → Matrix D D ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef) :
    statistic (signalBlocks p ρ) ≤ montanaro p ρ := by
  classical
  rw [statistic_eq_unordered, montanaro]
  refine Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ ?_))
  split_ifs <;> try rfl
  change (((p i • ρ i)*(p j • ρ j)).trace).re ≤ _
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul]
  simp only [Complex.smul_re, smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (fidelity_ge_trace_overlap _ _ (hρ i) (hρ j))
    (mul_nonneg (hp i) (hp j))

omit [DecidableEq D] in
/-- For a binary ensemble the unordered-pair sum is its single pairwise term. -/
theorem binary_montanaro_eq (ρ σ : Matrix D D ℂ) (p : ℝ) :
    montanaro (binaryPrior p) ![ρ, σ] = binaryMontanaro p ρ σ := by
  simp [montanaro, binaryPrior, binaryMontanaro, Fin.sum_univ_two]

end Papers.arxiv_2611_30220.Fidelity
