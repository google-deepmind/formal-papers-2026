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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadPartial

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}


/-- `tape` is given by `Phase.tensor (fun i : Fin n => Y i)`. -/
def tape (n : ℕ) (Y : ℕ → Mat A) := Phase.tensor (fun i : Fin n => Y i)

/-- `feed` in the companion construction. -/
def feed (X : Mat A) (n : ℕ) (Y : Fin m → Mat A) (i : ℕ) :=
  if h : n ≤ i ∧ i < n+m then Y ⟨i-n,by omega⟩ else X

omit [Fintype A] in
lemma feed_before (X : Mat A) (n : ℕ) (Y : Fin m → Mat A) (hi : i < n) :
    feed X n Y i = X := dite_eq_right (fun h => hi.not_ge h.1)

omit [Fintype A] in
lemma feed_after (X : Mat A) (n : ℕ) (Y : Fin m → Mat A) (hi : n + m ≤ i) :
    feed X n Y i = X := dite_eq_right (fun h => hi.not_gt h.2)

omit [Fintype A] in
lemma feed_inside (X : Mat A) (n : ℕ) (Y : Fin m → Mat A) (i : Fin m) :
    feed X n Y (n+i) = Y i := by
  rw [feed,dite_eq_left (by omega : n ≤ n+i ∧ n+i < n+m)]
  exact congrArg Y (Fin.ext (Nat.add_sub_cancel_left n i))

variable [DecidableEq A] {V : Submodule ℝ (Mat A)}
  {X : Mat A} {H : Mat (Fin l → A)}

omit [Fintype A] in
lemma feed_valid (hx : proc V X) (n : ℕ) {Y : Fin m → Mat A} (hy : ∀ i, proc V (Y i)) :
    ∀ i, proc V (feed X n Y i) := by
  intro i
  unfold feed
  split
  · exact hy _
  exact hx

lemma cutoff [Nonempty A] (hv : traceless V) (hx : proc V X) (hh : H.PosSemidef) (k : ℕ) :
    ∃ G : Mat (Fin k → A), G.PosSemidef ∧
      ∀ Y : ℕ → Mat A, (∀ i, proc V (Y i)) → (∀ i, k ≤ i → Y i = X) →
        (G * tape k Y).trace = (H * tape l Y).trace := by
  rcases le_total k l with h|h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨_,removeRight_psd (hh.submatrix (split A k m)) (copies_psd m hx.1),?_⟩
    intro Y _ hy
    exact drop_right H X (fun i => Y i) (fun i => hy _ (by rw [Fin.val_natAdd];omega))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  let F : Mat A := ((Fintype.card A:ℝ)⁻¹) • 1
  have hf : tester V F := uniform_tester hv
  refine ⟨join H (copies m F),join_psd hh (copies_psd m hf.1),?_⟩
  intro Y hy _
  rw [tape,join_pair,(hf.normalized m) _ (fun i => hy _),mul_one]
  rfl

lemma window [Nonempty A] (hv : traceless V) (hx : proc V X) (hh : H.PosSemidef) (n m : ℕ) :
    ∃ G : Mat (Fin m → A), G.PosSemidef ∧
      ∀ Y : Fin m → Mat A, (∀ i, proc V (Y i)) →
        (G * Phase.tensor Y).trace = (H * tape l (feed X n Y)).trace := by
  obtain ⟨F,hf,he⟩ := cutoff hv hx hh (n+m)
  refine ⟨_,removeLeft_psd (hf.submatrix (split A n m)) (copies_psd n hx.1),?_⟩
  intro Y hy
  rw [← he _ (feed_valid hx n hy) (fun _ hi => feed_after X n Y hi)]
  have hh' := drop_left F X (fun i => feed X n Y i)
    (fun i => feed_before X n Y (by rw [Fin.val_castAdd];exact i.isLt))
  simp only [Fin.val_natAdd,feed_inside] at hh'
  exact hh'

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
