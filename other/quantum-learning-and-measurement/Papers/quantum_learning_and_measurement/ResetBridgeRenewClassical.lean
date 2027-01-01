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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewLegal

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {r : Mat A → ℝ}
  {depth : ι → ℕ} {H : ∀ i, Mat (Fin (depth i) → A)}
  {l : List ℕ} {ε : ℝ}

/-- `lottery` is given by `∑ i, p i * r i X`. -/
def lottery (p : ι → ℝ) (r : ι → Mat A → ℝ) (X : Mat A) := ∑ i, p i * r i X

/-- `continueOn` is given by `∑ i, Dyadic.base H X i * r i X`. -/
def continueOn {depth : ι → ℕ} (H : ∀ i, Mat (Fin (depth i) → A))
    (r : ι → Mat A → ℝ) (X : Mat A) :=
  ∑ i, Dyadic.base H X i * r i X

/-- Classic in the companion construction. -/
inductive Classic (V : Submodule ℝ (Mat A)) : Set (List ℕ) → (Mat A → ℝ) → Prop
  | finish {L : Set (List ℕ)} {q : ℝ} (hl : [] ∈ L) (hq : q ∈ Set.Icc (0:ℝ) 1) :
      Classic V L (fun _ => q)
  | mix {L : Set (List ℕ)} {ι : Type} [Fintype ι] {p : ι → ℝ} {r : ι → Mat A → ℝ}
      (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (next : ∀ i, Classic V L (r i)) :
      Classic V L (lottery p r)
  | step {L : Set (List ℕ)} {ι : Type} [Fintype ι] {depth : ι → ℕ}
      {H : ∀ i, Mat (Fin (depth i) → A)} {r : ι → Mat A → ℝ}
      (hh : Dyadic.Readout V depth H) (hl : ∀ i, (Declared.after L (depth i)).Nonempty)
      (next : ∀ i, Classic V (Declared.after L (depth i)) (r i)) :
      Classic V L (continueOn H r)

omit [Nonempty A] in
theorem classic_run (h : Run (tests V id) l P) (hl : l ∈ L)
    (hd : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) :
    Classic V L (expect P d) := by
  induction h generalizing L with
  | empty =>
    have he : expect (fun _ : Unit => fun _ : Mat A => 1) d = fun _ => d () := by
      funext X
      simp [expect]
    rw [he]
    exact .finish hl (hd _)
  | @cons m t ι Ω _ _ Q P hq _ ih =>
    obtain ⟨H,hh,ht,rfl⟩ := hq
    have hr : Dyadic.Readout V (fun _ : ι => m) H := by
      refine ⟨hh,fun X hx => ?_⟩
      simp only [Dyadic.prob,rp,← Complex.re_sum,← trace_sum,← Matrix.sum_mul]
      exact congrArg Complex.re (ht (fun i => X i) (fun i => hx i))
    let r := fun i => expect P (fun y => d ⟨i,y⟩)
    have hs : Classic V L (continueOn (depth := fun _ : ι => m) H r) :=
      .step hr (fun _ => ⟨t,hl⟩) (fun i => ih (L := Declared.after L m) hl (fun y => hd _))
    convert hs using 1
    funext X
    rw [expect,Fintype.sum_sigma,continueOn]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold r expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    change d ⟨i,y⟩ * (rp (H i) (copies m X) * P y X) =
      rp (H i) (copies m X) * (d ⟨i,y⟩ * P y X)
    ring

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
