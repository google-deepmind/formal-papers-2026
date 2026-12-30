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

public import Papers.quantum_learning_and_measurement.GatePairConverse
public import Papers.quantum_learning_and_measurement.GatePairReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Actual quantum outputs of a planned test

The unnormalized state at each ending is an operator-sum output
with exactly the prescribed rank-one density matrix. In particular
its trace is the planned probability, also at probability zero.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

/-- `projector` is given by `vecMulVec v.ofLp (star v.ofLp)`. -/
def projector {q : Type} (v : Ket q) : Mat q := vecMulVec v.ofLp (star v.ofLp)

theorem projector_scale {q : Type} (v : Ket q) (c : ℂ) :
    projector (c • v) = (↑(‖c‖^2) : ℂ) • projector v := by
  rw [projector,WithLp.ofLp_smul,star_smul,smul_vecMulVec,vecMulVec_smul,smul_smul,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem projector_act {q r : Type} [Fintype r] (A : Matrix q r ℂ) (v : Ket r) :
    A * projector v * Aᴴ = projector (act A v) := by
  rw [projector,mul_vecMulVec,vecMulVec_mul,vecMul_conjTranspose,star_star]
  rfl

theorem projector_trace {q : Type} [Fintype q] (v : Ket q) :
    (projector v).trace = ⟪v,v⟫_ℂ := by
  rw [projector,trace_vecMulVec,EuclideanSpace.inner_eq_star_dotProduct]

theorem projector_read {q : Type} [Fintype q] (v : Ket q) (F : Mat q) :
    (F * projector v).trace = ⟪v,act F v⟫_ℂ := by
  rw [projector,trace_outer,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

theorem Implements.prepares {r : Type} [Fintype r] {x : Bool → Ket r} {G : Gram} {T : Mat r}
    (h : Implements x G T) :
    ∃ (d : Type) (f : Fintype d), letI := f
      ∃ A : d → Matrix Bool r ℂ, (∑ i, (A i)ᴴ * A i) = T ∧
        ∀ s, (∑ i, A i * projector (x s) * (A i)ᴴ) = projector (G.state s) := by
  obtain ⟨d,f,A,ha,hw⟩ := h
  refine ⟨d,f,A,ha,fun s => ?_⟩
  obtain ⟨c,hc,h⟩ := hw s
  simp only [projector_act,h,projector_scale,← Finset.sum_smul,← Complex.ofReal_sum,hc,
    Complex.ofReal_one,one_smul]

variable {L : ℕ} {n : Fin L → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {U : ∀ i, Gate (n i)} {I : Finset (Fin L)} {j : Fin L} {allowed : Fin L → Prop}
variable [∀ i, Nonempty (n i)]

omit [∀ i, Nonempty (n i)] in
theorem signal_projector (U : ∀ i, Gate (n i)) (t : Fin L) (s : Bool) :
    projector (signal U (Finset.Iic t) s) = product (inputs U s) t :=
  (seed_outer (fun i => (U i).select s) (fun i => (U i).select s) t).symm

theorem Plan.kraus (p : Plan (angles U) allowed) :
    ∃ T : ∀ t, Mat (Prefix n t), Test allowed T ∧
      ∀ t, ∃ (d : Type) (f : Fintype d), letI := f
        ∃ A : d → Matrix Bool (Prefix n t) ℂ, (∑ i, (A i)ᴴ * A i) = T t ∧
          ∀ s, (∑ i, A i * product (inputs U s) t * (A i)ᴴ) =
            projector ((p.stop t).state s) := by
  obtain ⟨T,hT,ht⟩ := p.tester
  refine ⟨T,hT,fun t => ?_⟩
  obtain ⟨d,f,A,ha,h⟩ := (ht t).prepares
  exact ⟨d,f,A,ha,fun s => by simpa only [signal_projector] using h s⟩

theorem Plan.law (p : Plan (angles U) allowed) :
    ∃ T : ∀ t, Mat (Prefix n t), Test allowed T ∧
      ∀ t s, (T t * product (inputs U s) t).trace = (p.stop t).entry s s := by
  obtain ⟨T,hT,ht⟩ := p.kraus
  refine ⟨T,hT,fun t s => ?_⟩
  obtain ⟨d,f,A,ha,h⟩ := ht t
  rw [← (p.stop t).code s s,← projector_trace,← h s,← ha,Matrix.sum_mul,trace_sum,trace_sum]
  exact Finset.sum_congr rfl fun i _ => (Matrix.trace_mul_cycle _ _ _).symm

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
