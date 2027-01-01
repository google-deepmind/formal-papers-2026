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

public import Papers.quantum_learning_and_measurement.GatePairProducts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact processing order on two pure states

A single isometry maps both input states to the requested states with
unit private environments. The overlap ratio fixes their inner product.
Discarding this environment preserves all subsequent effect pairings.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {n q : Type} [Fintype n] [Fintype q] {v : Bool → Ket n} {w : Bool → Ket q}

/-- `record` is given by `Gram.pair (v false) (v true)`. -/
def record (v : Bool → Ket n) := Gram.pair (v false) (v true)

theorem environments (n : Type) [Fintype n] {c : ℂ} (h : ‖c‖ ≤ 1) :
    ∃ e : Bool → Ket (n ⊕ Bool), (∀ i, ‖e i‖ = 1) ∧ ⟪e false,e true⟫_ℂ = c := by
  let d := Real.sqrt (1-‖c‖^2)
  have hd : d^2 = 1-‖c‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg c])
  let x : Ket (n ⊕ Bool) := join 0 (qubit 1 0)
  let y : Ket (n ⊕ Bool) := join 0 (qubit c d)
  have hx : ⟪x,x⟫_ℂ = 1 := by
    unfold x
    rw [join_inner,qubit_inner]
    simp
  have hy : ⟪y,y⟫_ℂ = 1 := by
    rw [show y = join 0 (qubit c d) from rfl,join_inner,inner_zero_left,zero_add,qubit_inner,
      mul_comm (conj c),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.conj_ofReal,
      ← sq, ← Complex.ofReal_pow,hd, ← Complex.ofReal_add,add_sub_cancel,Complex.ofReal_one]
  refine ⟨labels x y,?_,?_⟩
  · have hn (z : Ket (n ⊕ Bool)) (hz : ⟪z,z⟫_ℂ = 1) : ‖z‖ = 1 := by
      rw [self, ← Complex.ofReal_one, Complex.ofReal_inj] at hz
      nlinarith [norm_nonneg z]
    rintro (_|_)
    · exact hn _ hx
    · exact hn _ hy
  · change ⟪x,y⟫_ℂ = _
    simp [x,y,join_inner,qubit_inner]

theorem ratio {x y : ℂ} (h : ‖x‖ ≤ ‖y‖) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ y*c = x := by
  by_cases hy : y = 0
  · rw [hy,norm_zero] at h
    exact ⟨0,by simp,by rw [mul_zero, norm_le_zero_iff.mp h]⟩
  · refine ⟨x / y,?_,mul_div_cancel₀ _ hy⟩
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hy)).mpr h

variable [DecidableEq n]

/-- The discarded register has enough spare dimensions to extend
the isometry from the two-state span to the whole input space. -/
def Simulates (v : Bool → Ket n) (w : Bool → Ket q) : Prop :=
  ∃ (R : Matrix (q × (n ⊕ Bool)) n ℂ) (e : Bool → Ket (n ⊕ Bool)),
    Rᴴ * R = 1 ∧ (∀ i, ‖e i‖ = 1) ∧ ∀ i, act R (v i) = tensorKet (w i) (e i)

theorem Simulates.covers (h : Simulates v w) : (record v).Covers (record w) := by
  obtain ⟨R,e,hR,he,h⟩ := h
  have hi (i j) : ⟪v i,v j⟫_ℂ = ⟪w i,w j⟫_ℂ * ⟪e i,e j⟫_ℂ := by
    rw [← act_isometric hR,h,h,tensor_inner]
  have hd (i) : ‖v i‖^2 = ‖w i‖^2 := by
    have hh := hi i i
    rwa [self,self,self,he,one_pow,Complex.ofReal_one,mul_one,Complex.ofReal_inj] at hh
  refine ⟨hd false,hd true,?_⟩
  change ‖⟪v false,v true⟫_ℂ‖ ≤ ‖⟪w false,w true⟫_ℂ‖
  rw [hi,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans_eq (by rw [he,he,one_mul])

theorem simulate [Nonempty q] (h : (record v).Covers (record w)) :
    Simulates v w := by
  classical
  obtain ⟨c,hc,he⟩ := ratio (x := ⟪v false,v true⟫_ℂ) (y := ⟪w false,w true⟫_ℂ) h.cross
  obtain ⟨e,hen,hc'⟩ := environments n hc
  let u := fun i => tensorKet (w i) (e i)
  have hd (i : Bool) : ⟪v i,v i⟫_ℂ = ⟪u i,u i⟫_ℂ := by
    have hi : ‖v i‖ ^ 2 = ‖w i‖ ^ 2 := by
      cases i
      · exact h.left
      · exact h.right
    unfold u
    rw [tensor_inner,self,self,self,hi,hen,one_pow,Complex.ofReal_one,mul_one]
  have hx : ⟪v false,v true⟫_ℂ = ⟪u false,u true⟫_ℂ := by
    unfold u
    rw [tensor_inner,hc',he]
  have hg (i j : Bool) : ⟪v i,v j⟫_ℂ = ⟪u i,u j⟫_ℂ := by
    cases i <;> cases j
    · exact hd _
    · exact hx
    · rw [← inner_conj_symm, ← inner_conj_symm (u true), hx]
    · exact hd _
  let emb : n ↪ q × (n ⊕ Bool) :=
    ⟨fun i => (Classical.arbitrary q,Sum.inl i),fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)⟩
  obtain ⟨R,hR,hr⟩ := pure_align v u emb hg
  exact ⟨R,e,hR,hen,hr⟩

theorem Simulates.readout (h : Simulates v w) :
    ∃ R : Matrix (q × (n ⊕ Bool)) n ℂ, Rᴴ * R = 1 ∧
      ∀ (F : Mat q) (i : Bool),
        ⟪act R (v i),act (F ⊗ₖ (1 : Mat (n ⊕ Bool))) (act R (v i))⟫_ℂ =
          ⟪w i,act F (w i)⟫_ℂ := by
  obtain ⟨R,e,hR,he,hr⟩ := h
  exact ⟨R,hR,fun F i => by rw [hr,read_tensor F _ (he i)]⟩

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
