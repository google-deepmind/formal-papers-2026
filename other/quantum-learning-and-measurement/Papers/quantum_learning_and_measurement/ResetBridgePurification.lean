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

public import Papers.quantum_learning_and_measurement.ResetBridgePerfect
public import Papers.quantum_learning_and_measurement.GatePairOutputs

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two-state reduction of an output map on a stopping branch

The Gram matrix of a purified output depends only on the total effect.
Another purification with a private label gives the original operator
sum on tracing that label out. The two-state comparison can use the
canonical square root throughout.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


variable {n m r : Type} [Fintype n] [Fintype m] [Fintype r]

theorem record_eq_of_effect (x : Bool → Ket n) {A : Matrix m n ℂ} {B : Matrix r n ℂ}
    (h : Aᴴ * A = Bᴴ * B) :
    record (fun s => act A (x s)) = record (fun s => act B (x s)) := by
  have hi (s t) : ⟪act A (x s),act A (x t)⟫_ℂ = ⟪act B (x s),act B (x t)⟫_ℂ := by
    rw [act_inner,act_inner,h]
  have hd (s) : ‖act A (x s)‖^2 = ‖act B (x s)‖^2 := by
    apply Complex.ofReal_injective
    rw [← self,← self,hi]
  exact Gram.ext (hd false) (hd true) (congrArg norm (hi false true))

theorem Implements.covers {x : Bool → Ket n} {G : Gram} {T : Mat n}
    (h : Implements x G T) {A : Matrix r n ℂ} (he : Aᴴ * A = T) :
    (record (fun s => act A (x s))).Covers G := by
  obtain ⟨d,f,W,hW,h⟩ := h
  choose c hc hw using h
  let y : Bool → Ket d := fun s => WithLp.toLp 2 (c s)
  have hy (s) : ‖y s‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq];exact hc s
  have ht (s) : act (stack W) (x s) = tensorKet (y s) (G.state s) := by
    rw [stack_act]
    ext ⟨i,j⟩
    change act (W i) (x s) j = c s i * G.state s j
    rw [hw]
    rfl
  have he' : Aᴴ * A = (stack W)ᴴ * stack W := he.trans ((stack_gram _).trans hW).symm
  rw [record_eq_of_effect x he']
  simp only [ht,record_tensor]
  rw [show record G.state = G from G.code.pair_eq]
  have h1 : (record y).c ≤ 1 := by
    have hb := (record y).bound
    change (record y).c^2 ≤ ‖y false‖^2 * ‖y true‖^2 at hb
    rw [hy,hy] at hb
    nlinarith
  exact ⟨(congrArg (· * G.a) (hy false)).trans (one_mul _),
    (congrArg (· * G.b) (hy true)).trans (one_mul _),mul_le_of_le_one_left G.hc h1⟩

variable [DecidableEq n]

omit [DecidableEq n] in
theorem sqrt_effect {T : Mat n} (ht : T.PosSemidef) :
    let _ : DecidableEq n := Classical.decEq n
    (CFC.sqrt T)ᴴ * CFC.sqrt T = T := by
  classical
  dsimp only
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self T ht.nonneg

theorem Implements.trace_out {x : Bool → Ket n} {G : Gram} {T : Mat n}
    (h : Implements x G T) :
    Simulates (fun s => act (CFC.sqrt T) (x s)) G.state := by
  apply simulate
  rw [show record G.state = G from G.code.pair_eq]
  exact h.covers (sqrt_effect h.positive)

theorem Simulates.implements {x : Bool → Ket n} {G : Gram} {T : Mat n}
    (ht : T.PosSemidef) (h : Simulates (fun s => act (CFC.sqrt T) (x s)) G.state) :
    Implements x G T := by
  obtain ⟨R,e,hr,he,h⟩ := h
  let A := R * CFC.sqrt T
  let W := fun k : n ⊕ Bool => A.submatrix (fun i => (i,k)) id
  refine ⟨n ⊕ Bool,inferInstance,W,?_,fun s => ⟨(e s).ofLp,?_,?_⟩⟩
  · have ha : Aᴴ*A = T := (iso_pre hr _).trans (sqrt_effect ht)
    refine Eq.trans ?_ ha
    ext i j
    simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type_right]
    rfl
  · rw [← EuclideanSpace.norm_sq_eq,he,one_pow]
  · intro i
    ext j
    change act (R * CFC.sqrt T) (x s) (j,i) = _
    rw [act_mul,h]
    simp [tensorKet,mul_comm]

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
