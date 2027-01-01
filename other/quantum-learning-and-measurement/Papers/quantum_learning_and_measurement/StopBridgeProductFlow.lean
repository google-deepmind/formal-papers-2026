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

public import Papers.quantum_learning_and_measurement.StopBridgeProductRoute

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

namespace Product
open QuantumLearning.StopBridge
variable {J : Mat (D × D)} {X₀ : Mat B} {G₀ : Mat C} {D₀ E₀ : Type}
  {W₀ : Matrix C B ℂ} {u₀ : Col B} {R : ℕ → Mat (D × D)}

variable {B' Y' : I → Type} [∀ i, Fintype (B' i)] [∀ i, DecidableEq (B' i)]
  [∀ i, Fintype (Y' i)] {R' : ∀ i, Matrix (B' i) B ℂ} {G' : ∀ i, Flow D (B' i) (Y' i)}
  {F' : Flow D (D × E) Y} {M' : Matrix Y B ℂ}


/-- `measured` in the companion construction. -/
def measured (F : Flow D B Y) :=
  ∃ H : ∀ y, Mat (Slots (F.length y) D × B), (∀ y, (H y).PosSemidef) ∧
    (∀ (R : ℕ → Mat (D × D)), (∀ i, Channel (R i)) → ∀ P : Mat B,
      (∑ y, (H y * (product (F.length y) R ⊗ₖ P)).trace) = P.trace) ∧
    ∀ J P y, rp (H y) (copies (F.length y) J ⊗ₖ P) = F.output J P y

theorem measured_read (hm : M'ᴴ * M' = 1) : measured (Flow.read D M') := by
  refine ⟨detect D M',detect_psd _ _,?_,?_⟩
  · intro R _ P
    exact (sum_congr rfl fun y _ => detect_trace M' R P y).trans (push_trace hm P)
  intro J P y
  exact congrArg Complex.re (detect_trace M' (fun _ => J) P y)

omit [∀ i, DecidableEq (B' i)] in
theorem measured_branch (hr : Complete R') (hg : ∀ i, measured (G' i)) :
    measured (Flow.branch R' G') := by
  unfold measured at hg
  choose H hh hn hm using hg
  let T := fun y : Σ i, Y' i => back
    ((1:Mat (Slots ((G' y.1).length y.2) D)) ⊗ₖ R' y.1) (H y.1 y.2)
  refine ⟨T,fun y => back_psd _ (hh _ _),?_,?_⟩
  · intro R hR P
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (hr.trace P)
    refine sum_congr rfl fun i _ => Eq.trans ?_ (hn i R hR (push (R' i) P))
    exact sum_congr rfl fun y _ => back_right _ (R' i) P (H i y)
  rintro J P ⟨i,y⟩
  exact (congrArg Complex.re (back_right (copies _ J) (R' i) P (H i y))).trans
    (hm i J _ y)

theorem measured_next (hw : Wᴴ * W = 1) (hg : measured F') : measured (Flow.next W F') := by
  obtain ⟨H,hh,hn,hm⟩ := hg
  refine ⟨fun y => route W (H y),fun y => route_psd _ (hh _),?_,?_⟩
  · intro R hR P
    exact (sum_congr rfl fun y _ => route_trace W (H y) R P).trans
      ((hn (skip 1 R) (fun i => hR (1+i)) (send (R 0) (push W P))).trans
        ((send_trace (hR 0) _).trans (push_trace hw P)))
  intro J P y
  exact (congrArg Complex.re (route_trace W (H y) (fun _ => J) P)).trans (hm _ _ _)

theorem measured_tree (h : Tree D cap fresh S F) : measured F := by
  induction h with
  | read _ hm => exact measured_read hm
  | branch _ hr _ ih => exact measured_branch hr ih
  | call _ _ _ hw _ ih => exact measured_next hw ih

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
