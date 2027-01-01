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

public import Papers.quantum_learning_and_measurement.StopBridgeFlowLaw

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
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
namespace Flow
variable {G : ∀ i, Flow D (L i) (Y' i)} {F : Flow D B Y} {M : Matrix Y B ℂ}

theorem valid_read (D : Type) [Fintype D] [DecidableEq D] (hm : Mᴴ * M = 1) :
    Valid (read D M) := by
  refine ⟨fun _ a => funext fun y => terminal_weights a y,?_,?_⟩
  · intro J hJ P
    change ∑ y, (push M P y y).re = _
    rw [← Complex.re_sum]
    exact congrArg Complex.re (push_trace hm P)
  · intro J K hJ hj P Q hp hpq y
    have hh : 0 ≤ (push M Q - push M P) y y :=
      (Matrix.le_iff.mp (push_mono M hpq)).diag_nonneg
    rw [Matrix.sub_apply,Complex.nonneg_iff,Complex.sub_re,sub_nonneg] at hh
    exact hh.1

theorem valid_branch (hr : Complete R') (hg : ∀ i, Valid (G i)) :
    Valid (branch R' G) := by
  refine ⟨?_,?_,?_⟩
  · intro V a
    funext ⟨i,y⟩
    change (G i).output (choiOp V) (push (R' i) (project a)) y = _
    rw [push_pure,(hg i).pure]
    rfl
  · intro J hJ P
    rw [Fintype.sum_sigma]
    simp only [branch,fun i => (hg i).trace _ hJ,← Complex.re_sum,hr.trace]
  · intro J K hJ hj P Q hp hpq y
    exact (hg y.1).order _ _ hJ hj _ _ (push_psd _ hp) (push_mono _ hpq) _

theorem valid_next {F : Flow D (D × E) Y} (hw : Wᴴ * W = 1) (hf : Valid F) :
    Valid (next W F) := by
  refine ⟨?_,?_,?_⟩
  · intro V a
    change F.output (choiOp V) (send (choiOp V) (push W (project a))) = _
    rw [push_pure,send_pure,hf.pure]
    rfl
  · intro J hJ P
    change ∑ y, F.output J (send J (push W P)) y = _
    rw [hf.trace _ hJ,send_trace hJ,push_trace hw]
  · intro J K hJ hj P Q hp hpq y
    have hk := Matrix.nonneg_iff_posSemidef.mp (hJ.nonneg.trans hj)
    exact hf.order J K hJ hj _ _ (send_psd hJ (push_psd W hp))
      ((send_le hj (push_psd W hp)).trans (send_mono hk (push_mono W hpq))) y

end Flow
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
