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

public import Papers.quantum_learning_and_measurement.UnitaryPureSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realizing the feasible block on a single purified input

The private register has a purification sector and an unused sector.
An equal-Gram isometry identifies the sensor columns of a factor of the
full positive block with the actual sensor outputs. The remaining columns
provide all estimator vectors at once, including singular covariance.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

/-- Abbreviation for `n ⊕ (Fin r ⊕ Option (Fin p))`. -/
abbrev PureAux (n : Type) (r p : ℕ) := n ⊕ (Fin r ⊕ Option (Fin p))

variable {n : Type} [Fintype n] [DecidableEq n] {m p r : ℕ}
  {A : Option (Fin p) → Mat n} {ρ : Mat n}
  {G : Matrix (Fin r) (Fin p) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
  {L : Matrix (Fin r) (Option (Fin p)) ℂ}

omit [DecidableEq n] in
/-- Factor the density with zero input in the additional private sector. -/
theorem pure_purification (hρ : ρ.PosSemidef) (r p : ℕ) :
    ∃ B : Matrix n (PureAux n r p) ℂ, B * Bᴴ = ρ ∧
      ∀ i j, B i (Sum.inr j) = 0 := by
  classical
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hρ.nonneg
  rw [star_eq_conjTranspose] at hc
  refine ⟨fromCols C 0,?_,fun _ _ => rfl⟩
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
    Matrix.zero_mul, add_zero, ← hc]

omit [DecidableEq n] in
/-- All estimator vectors have the prescribed complex products with the
physical output and every physical first derivative. -/
theorem Feasible.pure_vectors (hf : Feasible m A G V ρ L) :
    ∃ (B : Matrix n (PureAux n r p) ℂ) (z : Fin r → Ket (n × PureAux n r p)),
      B * Bᴴ = ρ ∧ (∀ a b, ⟪z a,z b⟫_ℂ = (V a b : ℂ)) ∧
      (∀ a i, ⟪z a,pureKet B (A i)⟫_ℂ = L a i) := by
  classical
  have hn : Nonempty n := by
    by_contra h
    have : IsEmpty n := not_nonempty_iff.mp h
    have ht := hf.rho_trace
    simp [trace] at ht
  obtain ⟨B,hB,_⟩ := pure_purification hf.rho_psd r p
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf.gram.nonneg
  rw [star_eq_conjTranspose] at hC
  let v : Fin r ⊕ Option (Fin p) → Ket (Fin r ⊕ Option (Fin p)) :=
    fun i => WithLp.toLp 2 (C.col i)
  have hv (i j : Fin r ⊕ Option (Fin p)) : ⟪v i,v j⟫_ℂ =
      fromBlocks (V.map Complex.ofReal) L Lᴴ (Q A ρ) i j := by
    rw [hC]
    exact pureColumn_inner C i j
  let e : (Fin r ⊕ Option (Fin p)) ↪ n × PureAux n r p :=
    ⟨fun j => (Classical.choice hn,Sum.inr j), fun _ _ h => Sum.inr.inj (congrArg Prod.snd h)⟩
  have he (i j : Option (Fin p)) :
      ⟪v (Sum.inr i),v (Sum.inr j)⟫_ℂ = ⟪pureKet B (A i),pureKet B (A j)⟫_ℂ := by
    rw [hv, pureKet_inner, hB]
    rfl
  obtain ⟨R,hR,hr⟩ := pure_align (fun i => v (Sum.inr i)) (fun i => pureKet B (A i)) e he
  refine ⟨B,fun a => act R (v (Sum.inl a)),hB,?_,?_⟩
  · intro a b
    rw [act_isometric hR, hv]
    rfl
  · intro a i
    rw [← hr i, act_isometric hR, hv]
    rfl

/-- At identity covariance the nominal output and the estimator vectors
are already isometric coordinates on the physical sensor and ancilla. -/
theorem Feasible.pure_coords (hf : Feasible m A G 1 ρ L) (hu : (A none)ᴴ * A none = 1) :
    ∃ (B : Matrix n (PureAux n r p) ℂ)
      (W : Matrix (n × PureAux n r p) (Option (Fin r)) ℂ),
      B * Bᴴ = ρ ∧ Wᴴ * W = 1 ∧ W.col none = (pureKet B (A none)).ofLp ∧
      ∀ a i, (Wᴴ *ᵥ (pureKet B (A i)).ofLp) (some a) = L a i := by
  obtain ⟨B,z,hB,hz,hl⟩ := hf.pure_vectors
  let v : Option (Fin r) → Ket (n × PureAux n r p) :=
    fun i => i.elim (pureKet B (A none)) z
  refine ⟨B,pureColumns v,hB,?_,rfl,?_⟩
  · ext i j
    rw [pureColumns_gram, Matrix.one_apply]
    cases i <;> cases j
    · change ⟪pureKet B (A none),pureKet B (A none)⟫_ℂ = 1
      rw [pureKet_inner, hB, Matrix.mul_assoc, hu, mul_one, hf.rho_trace]
    · rename_i b
      change ⟪pureKet B (A none),z b⟫_ℂ = 0
      rw [← inner_conj_symm, hl, hf.zero, map_zero]
    · rename_i a
      exact (hl a none).trans (hf.zero a)
    · rename_i a b
      by_cases h : a = b <;> simpa [v,Matrix.one_apply,h] using hz a b
  · intro a i
    rw [pureColumns_eval]
    exact hl a i


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
