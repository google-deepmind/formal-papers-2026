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

public import Papers.quantum_learning_and_measurement.StopBridgeCapLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}


/-- `wire` in the companion construction. -/
def wire (n : ℕ) : Fin n ≃ ↥(range n) where
  toFun i := ⟨i,mem_range.mpr i.isLt⟩
  invFun i := ⟨i,mem_range.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `align` is given by `(wire n).arrowCongr (Equiv.refl A)`. -/
def align (A : Type) (n : ℕ) : (Fin n → A) ≃ Row (fun _ => A) (range n) :=
  (wire n).arrowCongr (Equiv.refl A)

lemma trace_pair (e : B ≃ A) (H X : Mat A) :
    ((H.submatrix e e) * (X.submatrix e e)).trace = (H*X).trace := by
  rw [submatrix_mul_equiv]
  exact e.sum_comp (fun i => (H*X) i i)

omit [Fintype A] in
lemma align_tensor (n : ℕ) (X : ℕ → Mat A) :
    (Stream.tensor (onWord (range n) X)).submatrix (align A n) (align A n) =
      Phase.tensor (fun i : Fin n => X i) := by
  ext x y
  symm
  exact (wire n).prod_comp (fun i : ↥(range n) =>
    X i ((align A n x) i) ((align A n y) i))

lemma align_effect {n : ℕ} (H : Mat (Row (fun _ => A) (range n))) (X : ℕ → Mat A) :
    ((H.submatrix (align A n) (align A n)) * Phase.tensor (fun i : Fin n => X i)).trace =
      (H * Stream.tensor (onWord (range n) X)).trace := by
  rw [← align_tensor,trace_pair]

/-- `split` is given by `Fin.appendEquiv (α:=A) n m`. -/
def split (A : Type) (n m : ℕ) := Fin.appendEquiv (α:=A) n m

omit [Fintype A] in
lemma split_tensor (Y : Fin (n + m) → Mat A) :
    (Phase.tensor Y).submatrix (split A n m) (split A n m) =
      Phase.tensor (fun i => Y (Fin.castAdd m i)) ⊗ₖ Phase.tensor (fun i => Y (Fin.natAdd n i)) :=
          by
  ext x y
  change (∏ i, Y i (Fin.append x.1 x.2 i) (Fin.append y.1 y.2 i)) =
    (∏ i : Fin n, Y (Fin.castAdd m i) (x.1 i) (y.1 i)) *
    ∏ i : Fin m, Y (Fin.natAdd n i) (x.2 i) (y.2 i)
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

/-- `join` is given by `(H ⊗ₖ K).submatrix (split A n m).symm (split A n m).symm`. -/
def join (H : Mat (Fin n → A)) (K : Mat (Fin m → A)) : Mat (Fin (n+m) → A) :=
  (H ⊗ₖ K).submatrix (split A n m).symm (split A n m).symm

omit [Fintype A] in
lemma join_psd {H : Mat (Fin n → A)} {K : Mat (Fin m → A)}
    (hh : H.PosSemidef) (hk : K.PosSemidef) : (join H K).PosSemidef :=
  (hh.kronecker hk).submatrix _

lemma join_pair (H : Mat (Fin n → A)) (K : Mat (Fin m → A)) (Y : Fin (n + m) → Mat A) :
    (join H K * Phase.tensor Y).trace =
      (H * Phase.tensor (fun i => Y (Fin.castAdd m i))).trace *
      (K * Phase.tensor (fun i => Y (Fin.natAdd n i))).trace := by
  rw [← trace_pair (split A n m),split_tensor,join,submatrix_submatrix]
  simp only [Equiv.symm_comp_self,submatrix_id_id,← mul_kronecker_mul,trace_kronecker]

lemma join_copies (H : Mat (Fin n → A)) (K : Mat (Fin m → A)) (X : Mat A) :
    (join H K * copies (n+m) X).trace = (H * copies n X).trace * (K * copies m X).trace :=
  join_pair _ _ (fun _ => X)

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
