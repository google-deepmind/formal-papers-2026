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

public import Papers.quantum_learning_and_measurement.GatePairWire

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adjoining one heterogeneous Choi factor

The formulas here use exactly the prefix bases of the positive tests
when the finite set of coordinates is an initial segment.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {n : Fin L → Type} {I : Finset (Fin L)} {j : Fin L}

/-- Abbreviation for `∀ i : I, Site n i`. -/
abbrev Basis (n : Fin L → Type) (I : Finset (Fin L)) := ∀ i : I, Site n i

/-- `data` is given by `Stream.tensor (fun i : I => X i)`. -/
def data (X : ∀ i, Mat (Site n i)) (I : Finset (Fin L)) : Mat (Basis n I) :=
  Stream.tensor (fun i : I => X i)

/-- `vector` is given by `WithLp.toLp 2 (fun a => ∏ i : I, choiKet (X i) (a i))`. -/
def vector (X : ∀ i, Mat (n i)) (I : Finset (Fin L)) : Ket (Basis n I) :=
  WithLp.toLp 2 (fun a => ∏ i : I, choiKet (X i) (a i))

/-- `newSite` is given by `⟨j,Finset.mem_insert_self ..⟩`. -/
def newSite (j : Fin L) (I : Finset (Fin L)) : (insert j I : Finset (Fin L)) :=
  ⟨j,Finset.mem_insert_self ..⟩

/-- `oldSite` is given by `⟨i,Finset.mem_insert_of_mem i.property⟩`. -/
def oldSite (j : Fin L) {I : Finset (Fin L)} (i : I) : (insert j I : Finset (Fin L)) :=
  ⟨i,Finset.mem_insert_of_mem i.property⟩

theorem prod_split (h : j ∉ I) (f : ↥(insert j I : Finset (Fin L)) → ℂ) :
    ∏ i, f i = f (newSite j I) * ∏ i : I, f (oldSite j i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (newSite j I))]
  congr 1
  symm
  refine Finset.prod_bij (fun i : I => fun _ => oldSite j i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    refine Finset.mem_erase.mpr ⟨fun he => h ?_,Finset.mem_univ _⟩
    have e : i.val = j := congrArg Subtype.val he
    exact e ▸ i.property
  · intro x _ y _ he
    have eq := congrArg Subtype.val he
    exact Subtype.ext eq
  · rintro ⟨k,hk⟩ hm
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact False.elim ((Finset.mem_erase.mp hm).1 rfl)
    · exact ⟨⟨k,hk'⟩,Finset.mem_univ _,rfl⟩

variable [∀ i, Fintype (n i)]

/-- `unpack` has type `Basis n (insert j I) ≃ Site n j × Basis n I` in adjoining one heterogeneous
Choi factor. -/
def unpack (n : Fin L → Type) [∀ i, Fintype (n i)] (h : j ∉ I) :
    Basis n (insert j I) ≃ Site n j × Basis n I :=
  Equiv.ofBijective (fun a => (a (newSite j I),fun i : I => a (oldSite j i))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro a b he
      funext i
      rcases i with ⟨k,hk⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact congrArg Prod.fst he
      · exact congrFun (congrArg Prod.snd he) ⟨k,hk'⟩
    · unfold Basis
      rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_pi,
        Finset.prod_coe_sort _ (fun i => Fintype.card (Site n i)),
        Finset.prod_coe_sort _ (fun i => Fintype.card (Site n i)),Finset.prod_insert h])

theorem unpack_new (h : j ∉ I) (a : Site n j) (x : Basis n I) :
    (unpack n h).symm (a,x) (newSite j I) = a :=
  congrArg Prod.fst ((unpack n h).apply_symm_apply (a,x))

theorem unpack_old (h : j ∉ I) (a : Site n j) (x : Basis n I) (i : I) :
    (unpack n h).symm (a,x) (oldSite j i) = x i :=
  congrFun (congrArg Prod.snd ((unpack n h).apply_symm_apply (a,x))) i

theorem unpack_data (h : j ∉ I) (X : ∀ i, Mat (Site n i)) :
    ProductAt (unpack n h) (X j) (data X I) (data X (insert j I)) := by
  intro a b x y
  simp only [data,Stream.tensor_apply]
  rw [prod_split h]
  simp only [unpack_new,unpack_old]
  rfl

theorem unpack_vector (h : j ∉ I) (X : ∀ i, Mat (n i)) (a : Site n j) (x : Basis n I) :
    vector X (insert j I) ((unpack n h).symm (a,x)) = X j a.1 a.2 * vector X I x := by
  simp only [vector,WithLp.ofLp_toLp]
  rw [prod_split h]
  simp only [unpack_new,unpack_old]
  rfl

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
