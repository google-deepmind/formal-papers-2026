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

public import Papers.quantum_learning_and_measurement.StopBridgeCircuit
public import Papers.quantum_learning_and_measurement.StopBridgeQubit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Appending a heterogeneous site to the live prefix

Representation by an actual operation is preserved by all fixed
operations and by attaching one more product slot. The underlying
coordinate equivalence keeps the old entries in their original order.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

open WordFamily

variable {n : ℕ → Type} [∀ j, Fintype (n j)]
  {I : Finset ℕ} {j : ℕ}

/-- Abbreviation for `∀ i, Mat (n i)`. -/
abbrev Data (n : ℕ → Type) := ∀ i, Mat (n i)

/-- `tensorAt` is given by `Stream.tensor (onWord I X)`. -/
def tensorAt (X : Data n) (I : Finset ℕ) := Stream.tensor (onWord I X)

/-- `firstSite` is given by `⟨j,mem_insert_self ..⟩`. -/
def firstSite (j : ℕ) (I : Finset ℕ) : (insert j I : Finset ℕ) :=
  ⟨j,mem_insert_self ..⟩

/-- `priorSite` is given by `⟨i,mem_insert_of_mem i.property⟩`. -/
def priorSite (j : ℕ) (i : I) : (insert j I : Finset ℕ) :=
  ⟨i,mem_insert_of_mem i.property⟩

/-- `unbundle` has type `Row n (insert j I) ≃ Row n I × n j` in appending a heterogeneous site to
the live prefix. -/
def unbundle (n : ℕ → Type) [∀ j, Fintype (n j)] (h : j ∉ I) :
    Row n (insert j I) ≃ Row n I × n j :=
  Equiv.ofBijective (fun a => (fun i : I => a (priorSite j i),a (firstSite j I))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro a b he
      funext i
      rcases i with ⟨k,hk⟩
      rcases mem_insert.mp hk with rfl | hm
      · exact congrArg Prod.snd he
      exact congrFun (congrArg Prod.fst he) ⟨k,hm⟩
    · unfold Row
      rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_pi,
        prod_coe_sort _ (fun i => Fintype.card (n i)),prod_coe_sort _ (fun i =>
          Fintype.card (n i)),prod_insert h,mul_comm])

theorem split_sites (h : j ∉ I) (f : ↥(insert j I : Finset ℕ) → ℂ) :
    ∏ i, f i = (∏ i : I, f (priorSite j i)) * f (firstSite j I) := by
  rw [← Finset.prod_erase_mul _ _ (mem_univ (firstSite j I))]
  congr 1
  symm
  refine prod_bij (fun i : I => fun _ => priorSite j i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    refine mem_erase.mpr ⟨fun he => h ?_,mem_univ _⟩
    have e : i.val = j := congrArg Subtype.val he
    exact e ▸ i.property
  · intro x _ y _ he
    have hh := congrArg Subtype.val he
    exact Subtype.ext hh
  · rintro ⟨k,hk⟩ hm
    rcases mem_insert.mp hk with rfl | hk'
    · exact False.elim ((mem_erase.mp hm).1 rfl)
    exact ⟨⟨k,hk'⟩,mem_univ _,rfl⟩

theorem unbundle_tensor (h : j ∉ I) (X : Data n) :
    (tensorAt X (insert j I)).submatrix (unbundle n h).symm (unbundle n h).symm =
      tensorAt X I ⊗ₖ X j := by
  let e := unbundle n h
  have hold (a : Row n I) (z : n j) (i : I) : e.symm (a,z) (priorSite j i) = a i :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply (a,z))) i
  have hnew (a : Row n I) (z : n j) : e.symm (a,z) (firstSite j I) = z :=
    congrArg Prod.snd (e.apply_symm_apply (a,z))
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [tensorAt,submatrix_apply,kronecker_apply,Stream.tensor_apply]
  rw [split_sites h]
  simp only [show unbundle n h = e from rfl,hold,hnew]
  rfl

/-- A qubit operation on an actual prefix, with its output specified
for every (possibly unnormalized) assignment. -/
def Realizes (k : ℕ) (F : Data n → Mat Bool) : Prop :=
  ∃ P : Operation (Row n (range k)) Bool, ∀ X, P.push (tensorAt X (range k)) = F X

namespace Realizes

variable {k : ℕ} {F : Data n → Mat Bool}

theorem initial (n : ℕ → Type) [∀ j, Fintype (n j)] :
    Realizes (n := n) 0 (fun _ => Qubit.start) := by
  rw [Realizes,range_zero]
  let B : Matrix Bool (Row n ∅) ℂ := Matrix.of fun _ _ => (√2 : ℝ)⁻¹
  refine ⟨Operation.single B, fun X => ?_⟩
  rw [Operation.single_action]
  ext i j
  have he : (((√2 : ℝ) : ℂ)⁻¹)^2 = 2⁻¹ := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  simpa [B,tensorAt,Stream.tensor_apply,Matrix.mul_apply,Qubit.start,pow_two] using he

theorem fixed (h : Realizes k F) (K : Mat Bool) :
    Realizes k (fun X => Qubit.filter K (F X)) := by
  obtain ⟨P,hp⟩ := h
  refine ⟨(Operation.single K).after P,fun X => ?_⟩
  rw [Operation.after_action,hp,Operation.single_action]
  rfl

theorem append (h : Realizes k F) (R : Operation (Bool × n k) Bool) :
    Realizes (k+1) (fun X => R.push (F X ⊗ₖ X k)) := by
  classical
  obtain ⟨P,hp⟩ := h
  rw [Realizes,range_add_one]
  let e := unbundle n (notMem_range_self (n := k))
  refine ⟨(R.after (P.beside (n k))).reindex e,fun X => ?_⟩
  rw [Operation.reindex_action,unbundle_tensor,Operation.after_action,
    Operation.beside_action,hp]

theorem idle (n : ℕ → Type) [∀ j, Fintype (n j)] (k : ℕ) :
    Realizes (n := n) k (fun _ => 0) :=
  ⟨Operation.zero _ _,fun _ => Operation.zero_action _⟩

end Realizes


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
