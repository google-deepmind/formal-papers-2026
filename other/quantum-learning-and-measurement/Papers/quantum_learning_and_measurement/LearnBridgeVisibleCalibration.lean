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

public import Papers.quantum_learning_and_measurement.LearnBridgeVisibleSeparation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Restricting arbitrary accurate calibration laws to a finite set of alternatives
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick

open Wick.Readout
variable {i : ι} {z z' : Line}

namespace Visible

open scoped Classical in
/-- `Fits` is given by `∃ W : Line → {z // admissible M s z} → ℝ, Policy (Physical G d) (Hit G ε
i) batches N W ∧ ∀ z, p ≤ W z.val z`. -/
def Fits (i : ι) (M s G : ℝ) (d : Option BinaryDevice) (ε p : ℝ) (batches N : ℕ) :=
  ∃ W : Line → {z // admissible M s z} → ℝ,
    Policy (Physical G d) (Hit G ε i) batches N W ∧ ∀ z, p ≤ W z.val z

open scoped Classical in
/-- `Reports` is given by `∃ W : Line → {z // admissible M s z} → ℝ, Archive.Tree G (Hit G ε i) N
W ∧ ∀ z, p ≤ W z.val z`. -/
def Reports (i : ι) (M s G ε p : ℝ) (N : ℕ) :=
  ∃ W : Line → {z // admissible M s z} → ℝ,
    Archive.Tree G (Hit G ε i) N W ∧ ∀ z, p ≤ W z.val z

open scoped Classical in
/-- `Restricted` is given by `∀ {J : Type} [Fintype J] (v : J → {z // admissible M s z}), ∃ K,
Policy (Physical G d) (fun j => Hit G ε i (v j)) batches N K ∧ ∀ j, p ≤ K (v j).val j`. -/
def Restricted (i : ι) (M s G : ℝ) (d : Option BinaryDevice) (ε p : ℝ) (batches N : ℕ) :=
  ∀ {J : Type} [Fintype J] (v : J → {z // admissible M s z}),
    ∃ K, Policy (Physical G d) (fun j => Hit G ε i (v j)) batches N K ∧
      ∀ j, p ≤ K (v j).val j

open scoped Classical in
theorem Fits.restrict (h : Fits i M s G d ε p batches N) :
    Restricted i M s G d ε p batches N := by
  obtain ⟨W,hW,hp⟩ := h
  exact fun v => ⟨_,hW.observe v,fun j => hp (v j)⟩

open scoped Classical in
theorem Reports.restrict (h : Reports i M s G ε p N) :
    Restricted i M s G none ε p N N := by
  obtain ⟨W,hW,hp⟩ := h
  intro J hJ v
  obtain ⟨K,hK,he⟩ := hW.finite (fun j => (v j).val) v
  exact ⟨K,hK,fun j => (hp (v j)).trans_eq (he j j).symm⟩

open scoped Classical in
omit [Fintype I] in
theorem Restricted.compare [Finite I] (h : Restricted i M s G d ε p batches N)
    (v w : I → {z // admissible M s z})
    (hs : ∀ j, 2 * ε < During.distance G (spike i (v j).property) (spike i (w j).property)) :
    ∃ K, Policy (Physical G d) (fun j => Hit G ε i (v j)) batches N K ∧
      ∀ j, 2*p-1 ≤ K (v j).val j - K (w j).val j := by
  let _ := Fintype.ofFinite I
  obtain ⟨K,P,hp⟩ := h (Sum.elim v w)
  refine ⟨_,P.observe (@Sum.inl I I),fun j => ?_⟩
  have ht := P.disjoint (.inl j) (.inr j) (Hit.exclusive (hs j)) (w j).val
  have hl : p ≤ K (v j).val (.inl j) := hp (.inl j)
  have hr : p ≤ K (w j).val (.inr j) := hp (.inr j)
  linarith


end Visible
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
