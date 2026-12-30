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

public import Papers.quantum_learning_and_measurement.StopBridgeProductFlow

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


/-- `records` in the companion construction. -/
def records (U : Run D Y) :=
  ∃ H : ∀ y, Mat (Slots (U.length y) D), (∀ y, (H y).PosSemidef) ∧
    (∀ (R : ℕ → Mat (D × D)), (∀ i, Channel (R i)) →
      (∑ y, (H y * product (U.length y) R).trace) = 1) ∧
    ∀ J, Channel J → ∀ y, (H y * copies (U.length y) J).trace = (U.output J y : ℂ)

omit [DecidableEq B] in
theorem records_start (hf : measured F) (ha : weight u₀ = 1) : records (Run.start F u₀) := by
  obtain ⟨H,hh,hn,hm⟩ := hf
  refine ⟨fun y => back (transfer u₀ _) (H y),fun y => back_psd _ (hh y),?_,?_⟩
  · intro R hR
    exact (sum_congr rfl fun y _ => transfer_trace u₀ (H y) (product (F.length y) R)).trans
      ((hn R hR _).trans ((Finite.outer_trace _).trans (by simp [ha])))
  intro J hJ y
  have hp := copies_psd (F.length y) hJ.1
  refine (transfer_trace u₀ (H y) (copies (F.length y) J)).trans ?_
  rw [← trace_re_eq (hh y) (hp.kronecker (Finite.outer_pos u₀)),hm]
  rfl

omit [DecidableEq D] in
theorem join_pair (H : Mat (Slots n D)) (K : Mat (Slots m D))
    (R : ℕ → Mat (D × D)) :
    (Dyadic.join H K * product (n+m) R).trace =
      (H * product n R).trace * (K * product m (skip n R)).trace :=
  Dyadic.join_pair H K _

theorem records_join (hu : records U) (hg : ∀ y, records (G y)) :
    records (U.thenDo G) := by
  obtain ⟨H,hh,hn,hm⟩ := hu
  unfold records at hg
  choose K hk hkn hkm using hg
  refine ⟨fun y => Dyadic.join (H y.1) (K y.1 y.2),fun y =>
    Dyadic.join_psd (hh _) (hk _ _),?_,?_⟩
  · intro R hR
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (hn R hR)
    refine sum_congr rfl fun y _ => ?_
    refine (sum_congr rfl fun z _ => join_pair (H y) (K y z) R).trans ?_
    rw [← Finset.mul_sum,hkn y (skip (U.length y) R) (fun i => hR (U.length y+i)),mul_one]
  rintro J hJ ⟨y,z⟩
  refine (Dyadic.join_copies (H y) (K y z) J).trans ?_
  rw [hm J hJ,hkm y J hJ,← Complex.ofReal_mul]
  rfl

theorem records_adaptive (hu : Adaptive D cap S U) : records U := by
  induction hu with
  | start hf ha => exact records_start (measured_tree hf) ha
  | join _ _ ih ig => exact records_join ih ig

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
