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

public import Papers.quantum_learning_and_measurement.GatePairParts
public import Papers.quantum_learning_and_measurement.GatePairStack

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite archive instruments

The upper direction permits arbitrary finite input and output
registers. A Kraus label private to the instrument can be retained in
the output. The reverse direction uses the two-dimensional realization
throughout and separates only the intended classical instruction.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {r d n : Type} [Fintype r] [Fintype d] [Fintype n]

/-- `bundle` is given by `WithLp.toLp 2 (fun i => v i.1 i.2)`. -/
def bundle (v : r → Ket d) : Ket (r × d) := WithLp.toLp 2 (fun i => v i.1 i.2)

theorem bundle_inner (v w : r → Ket d) :
    ⟪bundle v,bundle w⟫_ℂ = ∑ i, ⟪v i,w i⟫_ℂ := by
  simp [bundle,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type]

omit [Fintype r] [Fintype d] in
theorem stack_act (A : r → Matrix d n ℂ) (x : Ket n) :
    act (stack A) x = bundle (fun i => act (A i) x) := by
  ext ⟨i,j⟩
  rfl

theorem record_tensor (v : Bool → Ket d) (w : Bool → Ket n) :
    record (fun s => tensorKet (v s) (w s)) = (record v).schur (record w) := by
  have he (s) : ‖tensorKet (v s) (w s)‖^2 = ‖v s‖^2 * ‖w s‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,← self,← self,← self,tensor_inner]
  exact Gram.ext (he false) (he true)
    ((congrArg norm (tensor_inner _ _ _ _)).trans (norm_mul ..))

theorem compress [DecidableEq d] (x : Bool → Ket d) :
    Simulates x (record x).state := by
  apply simulate
  rw [show record (record x).state = record x from (record x).code.pair_eq]
  exact .refl _

namespace Gram

variable {G : Gram} {P : r → Gram}

/-- `Operation` in finite archive instruments. -/
def Operation (G : Gram) (P : r → Gram) : Prop :=
  ∃ (m q : Type) (f : Fintype m) (g : Fintype q) (e : DecidableEq m),
    letI := f
    letI := g
    letI := e
    ∃ (x : Bool → Ket m) (A : r → Matrix q m ℂ), record x = G ∧
      (∑ i, (A i)ᴴ * A i) = 1 ∧ ∀ i, record (fun s => act (A i) (x s)) = P i

theorem Operation.relaxed (h : G.Operation P) : G.Relaxed P := by
  obtain ⟨m,q,f,g,e,x,A,rfl,ha,hp⟩ := h
  have hs : (stack A)ᴴ * stack A = 1 := (stack_gram _).trans ha
  have he (i j) : ⟪x i,x j⟫_ℂ = ∑ k, ⟪act (A k) (x i),act (A k) (x j)⟫_ℂ := by
    rw [← act_isometric hs,stack_act,stack_act,bundle_inner]
  have hd (i) : ‖x i‖^2 = ∑ k, ‖act (A k) (x i)‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,← self,he]
  constructor
  · simp only [← hp]; exact hd false
  · simp only [← hp]; exact hd true
  · simp only [← hp,record,pair,he]
    exact norm_sum_le _ _

theorem Parts.instrument [Nonempty r] (h : G.Parts P) :
    ∃ A : r → Mat Bool, (∑ i, (A i)ᴴ * A i) = 1 ∧
      ∀ i s, act (A i) (G.state s) = (P i).state s := by
  classical
  let v := fun s => bundle (fun i => (P i).state s)
  have hv : G.Realizes v := by
    intro i j
    simp only [v,bundle_inner,code _ i j]
    cases i <;> cases j <;> simp [entry,h.left,h.right,h.cross]
  let emb : Bool ↪ r × Bool :=
    ⟨fun i => (Classical.arbitrary r,i),fun _ _ e => congrArg Prod.snd e⟩
  obtain ⟨R,hR,hr⟩ := G.code.encode hv emb
  let A : r → Mat Bool := fun k => R.submatrix (fun i => (k,i)) id
  refine ⟨A,by rw [← stack_gram]; exact hR,fun k s => ?_⟩
  ext i
  exact congrArg (fun z : Ket (r × Bool) => z (k,i)) (hr s)

theorem Parts.operation [Nonempty r] (h : G.Parts P) : G.Operation P := by
  obtain ⟨A,ha,he⟩ := h.instrument
  refine ⟨Bool,Bool,inferInstance,inferInstance,inferInstance,G.state,A,G.code.pair_eq,ha,?_⟩
  intro i
  simp only [he]
  exact (P i).code.pair_eq

end Gram

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
