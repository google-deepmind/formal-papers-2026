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

public import Papers.quantum_learning_and_measurement.GatePairTransfer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Composition of the physical stage operators

An implementation remembers both the accumulated effect and an
operator-sum representation preparing the specified pair of qubit
states. The coefficients describe the environment and may depend on
the hypothesis. Their squared moduli sum to one on each assignment.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {n q r t k : Type} [Fintype n] [DecidableEq n] [Fintype r] [Fintype t] [Fintype k]

/-- `Implements` in composition of the physical stage operators. -/
def Implements (x : Bool → Ket r) (G : Gram) (T : Mat r) : Prop :=
  ∃ (d : Type) (f : Fintype d), letI := f
    ∃ W : d → Matrix Bool r ℂ, (∑ i, (W i)ᴴ * W i) = T ∧
      ∀ s, ∃ c : d → ℂ, (∑ i, ‖c i‖^2) = 1 ∧
        ∀ i, act (W i) (x s) = c i • G.state s

theorem Implements.positive {x : Bool → Ket r} {G : Gram} {T : Mat r}
    (h : Implements x G T) : T.PosSemidef := by
  obtain ⟨d,f,W,rfl,_⟩ := h
  exact posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self _

theorem coeff_norm [Fintype q] {c : k → ℂ} {v : Ket q}
    (hc : (∑ i, ‖c i‖ ^ 2) = 1) (hv : ‖v‖ = 1) :
    (∑ i : k × q, ‖c i.1 * v i.2‖^2) = 1 := by
  simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.sum_mul_sum, hc,
    ← EuclideanSpace.norm_sq_eq, hv, one_pow, one_mul]

namespace Stage

/-- `branch` is given by `slice (M.transfer e (W i.1)) b i.2`. -/
def branch (M : Stage n) (e : t ≃ (n × n) × r) (W : k → Matrix Bool r ℂ)
    (b : Bool) (i : k × Waste n) :=
  slice (M.transfer e (W i.1)) b i.2

/-- `effect` is given by `∑ i, (M.branch e W b i)ᴴ * M.branch e W b i`. -/
def effect (M : Stage n) (e : t ≃ (n × n) × r) (W : k → Matrix Bool r ℂ) (b : Bool) :=
  ∑ i, (M.branch e W b i)ᴴ * M.branch e W b i

omit [Fintype r] [Fintype t] in
theorem effect_zero (M : Stage n) (e : t ≃ (n × n) × r) (W : k → Matrix Bool r ℂ)
    (b : Bool) (hb : M.split = if b then endNow else goOn) : M.effect e W b = 0 := by
  simp only [effect,branch,M.transfer_zero e _ b hb,Matrix.mul_zero,Finset.sum_const_zero]

theorem effect_mass {e : t ≃ (n × n) × r} {Y : Mat t} {C : Mat (n × n)} {X : Mat r}
    (M : Stage n) (W : k → Matrix Bool r ℂ) (he : ProductAt e C X Y) (hc : Channel C) :
    (M.effect e W false * Y).trace + (M.effect e W true * Y).trace =
      ((∑ i, (W i)ᴴ * W i) * X).trace := by
  rw [← Matrix.trace_add,← Matrix.add_mul]
  simp only [effect,branch,Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  simp only [partition,Matrix.sum_mul,trace_sum,M.transfer_mass _ he hc]

theorem effect_implements {M : Stage n} {U : Gate n} {G P Q : Gram}
    (hM : M.Realizes U G P Q) {e : t ≃ (n × n) × r}
    {W : k → Matrix Bool r ℂ} {x : Bool → Ket r} {y : Bool → Ket t}
    (hy : ∀ s a i, y s (e.symm (a, i)) = U.select s a.1 a.2 * x s i)
    (hw : ∀ s, ∃ c : k → ℂ, (∑ i, ‖c i‖ ^ 2) = 1 ∧ ∀ i, act (W i) (x s) = c i • G.state s)
    (b : Bool) : Implements y (if b then Q else P) (M.effect e W b) := by
  refine ⟨k × Waste n,inferInstance,M.branch e W b,rfl,fun s => ?_⟩
  obtain ⟨z,v,hv,hr,hs⟩ := hM s
  obtain ⟨c,hc,hw'⟩ := hw s
  refine ⟨fun i => c i.1 * v i.2,coeff_norm hc hv,?_⟩
  rintro ⟨i,η⟩
  have ha := M.transfer_act (hy s) (hw' i) hr
  rw [hs] at ha
  cases b <;> exact slice_act ha _ _

end Stage

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
