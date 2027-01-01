/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.VectorHistory
public import Papers.quantum_learning_and_measurement.VectorStep

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Complex implementations of the real matrix construction

Transpose identities suffice to build a complex isometry and a complete
Kraus instrument, with completeness proved on the entire complex space.
The formulas below compute their action on embedded real vectors.
-/

noncomputable section
namespace Phase.VectorMemory
open Matrix
open scoped InnerProductSpace ComplexConjugate

variable {α β B : Type} {p : ℕ}

/-- `liftKet` is given by `WithLp.toLp 2 fun i => (v i : ℂ)`. -/
def liftKet (v : α → ℝ) : EuclideanSpace ℂ α := WithLp.toLp 2 fun i => (v i : ℂ)

@[simp] lemma liftKet_apply (v : α → ℝ) (i : α) : liftKet v i = (v i : ℂ) := rfl

@[simp] lemma liftKet_zero : liftKet (0 : α → ℝ) = 0 := by ext; simp

lemma liftKet_add (v w : α → ℝ) : liftKet (v + w) = liftKet v + liftKet w := by
  ext; simp

lemma liftKet_smul (r : ℝ) (v : α → ℝ) : liftKet (r • v) = (r : ℂ) • liftKet v := by
  ext; simp

lemma norm_liftKet_sq [Fintype α] (v : α → ℝ) : ‖liftKet v‖ ^ 2 = ∑ i, v i ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Complex.norm_real, Real.norm_eq_abs]

@[simp] theorem norm_liftKet_basis [Fintype α] [DecidableEq α] (i : α) :
    ‖liftKet (basis i)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), norm_liftKet_sq]
  simp [basis, ite_pow]

lemma inner_liftKet [Fintype α] (v w : α → ℝ) :
    ⟪liftKet v, liftKet w⟫_ℂ = ((∑ i, v i * w i : ℝ) : ℂ) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma slope_liftKet [Fintype α] (v w : α → ℝ) :
    slope (liftKet v) (liftKet w) = 2 * ∑ i, v i * w i := by
  rw [slope, inner_liftKet, Complex.ofReal_re]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype B]

/-- `liftOp` is given by `LinearMap.toContinuousLinearMap (toEuclideanLin (A.map
Complex.ofRealHom))`. -/
def liftOp (A : Matrix β α ℝ) : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β :=
  LinearMap.toContinuousLinearMap (toEuclideanLin (A.map Complex.ofRealHom))

omit [DecidableEq β] in
lemma liftOp_apply (A : Matrix β α ℝ) (v : α → ℝ) : liftOp A (liftKet v) = liftKet (A *ᵥ v) := by
  ext i
  change ((A.map Complex.ofReal) *ᵥ (fun j => (v j : ℂ))) i = ((A *ᵥ v) i : ℂ)
  simp [mulVec, dotProduct]

omit [DecidableEq β] in
lemma liftOp_gram (A : Matrix β α ℝ) (v : EuclideanSpace ℂ α) :
    liftOp (Aᵀ * A) v = (ContinuousLinearMap.adjoint (liftOp A)) (liftOp A v) := by
  classical
  have he : Aᵀ.map Complex.ofRealHom = (A.map Complex.ofRealHom)ᴴ := by
    ext i j
    change (A j i : ℂ) = star (A j i : ℂ)
    simp
  rw [liftOp, Matrix.map_mul, he, liftOp, ← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  ext i
  exact congrFun (Matrix.mulVec_mulVec v.ofLp (A.map Complex.ofRealHom)ᴴ
    (A.map Complex.ofRealHom)).symm i

omit [DecidableEq β] in
/-- Lifting a real Gram identity yields Kraus completeness over all complex inputs. -/
theorem liftOp_complete (A : B → Matrix β α ℝ) (h : ∑ b, (A b)ᵀ * A b = 1)
    (v : EuclideanSpace ℂ α) :
    ∑ b, ‖liftOp (A b) v‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  have he : ∑ b, liftOp ((A b)ᵀ * A b) v = v := by
    have hm := congrArg (Complex.ofRealHom.mapMatrix (m := α)) h
    rw [map_sum, map_one] at hm
    have hh := congrArg (fun M : Matrix α α ℂ => toEuclideanLin M v) hm
    simp only [map_sum, LinearMap.sum_apply] at hh
    refine hh.trans ?_
    ext i
    exact congrFun (Matrix.one_mulVec v.ofLp) i
  have hi := congrArg (inner ℂ v) he
  simp only [inner_sum, liftOp_gram, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  exact hi

/-- `liftIso` in complex implementations of the real matrix construction. -/
def liftIso (A : Matrix β α ℝ) (h : Aᵀ * A = 1) :
    EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toLinearMap := (liftOp A).toLinearMap
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa using liftOp_complete (fun _ : Unit => A) (by simpa using h) v

omit [DecidableEq β] in
theorem liftIso_apply (A : Matrix β α ℝ) (h : Aᵀ * A = 1) (v : α → ℝ) :
    liftIso A h (liftKet v) = liftKet (A *ᵥ v) := by
  classical
  exact liftOp_apply A v

/-- `liftInstrument` is given by `⟨fun b => liftOp (A b), liftOp_complete A h⟩`. -/
def liftInstrument (A : B → Matrix β α ℝ) (h : ∑ b, (A b)ᵀ * A b = 1) :
    Instrument (EuclideanSpace ℂ α) (EuclideanSpace ℂ β) B :=
  ⟨fun b => liftOp (A b), liftOp_complete A h⟩

omit [DecidableEq β] in
theorem liftInstrument_apply (A : B → Matrix β α ℝ) (h : ∑ b, (A b)ᵀ * A b = 1)
    (b : B) (v : α → ℝ) : (liftInstrument A h).op b (liftKet v) = liftKet (A b *ᵥ v) := by
  classical
  exact liftOp_apply _ _

theorem kick_liftKet (i : Fin p) (v : Option (Fin p) → ℝ) :
    kick i (liftKet v) = liftKet (generator i *ᵥ v) := by
  ext a
  cases a with
  | none => simp [kick, mulVec, dotProduct, generator, basis]
  | some j =>
    by_cases hj : j = i <;> simp [kick, mulVec, dotProduct, generator, basis, hj]

theorem kick_vacuum (i : Fin p) : kick i (liftKet (basis none)) = liftKet (basis (some i)) := by
  rw [kick_liftKet, generator_vacuum]

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
