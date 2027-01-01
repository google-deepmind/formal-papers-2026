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

public import Papers.quantum_learning_and_measurement.CombFactorAllowed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Legal reference inputs for a physical process

A single dynamics witness per exposure works for every tester. No
omitted-drive condition is imposed on inaccessible reference inputs.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

variable {p : Port} {D E : Register}
    {u : Update (p.input × R) (p.output × D)} {S : Set (Ket (p.input × R))}

/-- `Process.Legal` in legal reference inputs for a physical process. -/
def Process.Legal : {P : List Port} → {R : Register} → Process P R → Prop
  | _, _, .start => True
  | _, _, @Process.add P R p D pre u =>
      pre.Legal ∧ ∃ S, Allowed (pairReg p.input R) (pairReg p.output D) u S ∧
        ∀ {G E : Register} (old : Tester P G) (T : Matrix (p.input × E) G ℂ), Isometric T →
        ∀ i, ketColumn (incoming T (old.standby pre)) i ∈ S

variable {d : Process P R}

theorem Process.Physical.legal (h : d.Physical) : d.Legal := by
  induction d with
  | start => trivial
  | add _ _ _ _ ih =>
    rw [Physical] at h
    exact ⟨ih h.1, Set.univ, h.2.allowed, fun _ _ _ _ => trivial⟩

theorem Process.Legal.regular (h : d.Legal) (i : history P) (r : R) :
    Regular (fun z => d.active z i r) := by
  induction d with
  | start => exact Regular.const _
  | add p D pre u ih =>
    rcases i with ⟨b,a,k⟩
    rw [Process.Legal] at h
    obtain ⟨hh,_,hu,_⟩ := h
    simp only [active, assemble_apply]
    exact Regular.sum univ (fun j z => pre.active z k j * u.active z (b,r) (a,j))
      (fun j => (ih hh k j).mul (hu.valid.regular _ _))

theorem Process.Legal.transfer (h : d.Legal) (hk : 0 < κ) :
    Transfer (fun z => d.active (halfplane κ z)) :=
  fun i j => regular_transfer hk (h.regular i j)

theorem interact_active (h : ValidOn (A := pairReg p.input R) (B := pairReg p.output D) u S)
    (T : Matrix (p.input × E) G ℂ) (ht : Isometric T) (X : Matrix G R ℂ) (x : ℝ) :
    overlap (interact (u.active (edge x)) T X) (interact (u.active (edge x)) T X) =
      overlap X X := by
  rw [interact, overlap_ungroup, overlap_transpose, overlap_iso _ (h.isometry x),
    overlap_incoming _ ht]

theorem ketColumn_mul {A B E : Type} [Fintype A] (M : Matrix B A ℂ) (X : Matrix A E ℂ) (i : E) :
    ketColumn (M * X) i = act M (ketColumn X i) := rfl

theorem interact_reference (h : ValidOn (A := pairReg p.input R) (B := pairReg p.output D) u S)
    (T : Matrix (p.input × E) G ℂ) (ht : Isometric T) (Y : Matrix G R ℂ)
    (hr : ∀ i, ketColumn (incoming T Y) i ∈ S) :
    overlap (interact u.rest T Y) (interact u.rest T Y) = overlap Y Y := by
  rw [interact, overlap_ungroup, overlap_transpose, ← overlap_incoming T ht Y Y,
    ← column_norms, ← column_norms]
  apply congrArg (fun a : ℝ => (a:ℂ))
  refine sum_congr rfl (fun i _ => ?_)
  rw [ketColumn_mul]
  exact h.reference _ (hr i)

theorem interact_bound (h : ValidOn (A := pairReg p.input R) (B := pairReg p.output D) u S)
    (T : Matrix (p.input × E) G ℂ) (ht : Isometric T) (X Y : Matrix G R ℂ)
    (hr : ∀ i, ketColumn (incoming T Y) i ∈ S) {y : ℝ} (hy : 0 < y) :
    arrayPotential y (interact (u.active y) T X) (interact u.rest T Y) ≤
      arrayPotential y X Y + ∑ i, u.charge (ketColumn (incoming T Y) i) := by
  rw [interact, interact, arrayPotential_ungroup, arrayPotential_transpose,
    ← arrayPotential_incoming y X Y T ht, arrayPotential_sum, arrayPotential_sum,
    ← sum_add_distrib]
  exact sum_le_sum (fun i _ =>
    h.estimate (ketColumn (incoming T X) i) _ (hr i) y hy)

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
