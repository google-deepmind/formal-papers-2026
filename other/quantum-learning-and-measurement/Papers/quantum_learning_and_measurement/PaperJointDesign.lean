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

public import Papers.quantum_learning_and_measurement.WordBinaryNetwork
public import Papers.quantum_learning_and_measurement.WordFamilyReceiver

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common family of sensors and a common budget for the two tasks
-/

noncomputable section
namespace QuantumLearning.PaperJoint

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped Real RealInnerProductSpace ComplexConjugate

open CombFactor WordFamily WordBinary

variable {ι Ω : Type} [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    {P : ι → List Port} {c : ℝ → ∀ i, Circuit (P i)} {z : ℝ → ι → ℂ}
    {D : ∀ i, Sq (P i) ℂ} {l u x y t : ℝ}

/-- Probability of a correct guess at equal priors. -/
def balanced (p q : ℝ) : ℝ := (1-p+q)/2

/-- A single budget and a single physical family. The two designs are
chosen before the comparison tester. Their selected words may differ.
The pair of hypotheses and the information point all refer to that family. -/
theorem two_tasks (slots : Ω → Finset ι)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u) (ht : t ∈ Ioo l u)
    (hc : ∀ s ∈ Ioo l u, ∀ i, (c s i).ValidAt (z s i))
    (hf : ∀ i, HasDerivAt (fun s => (c s i).scaled (z s i)) (D i) t)
    (hn : ∃ w, (slots w).Nonempty) :
    let f := fun s i => (c s i).scaled (z s i)
    let S := spaces P
    ∃ (w v : Ω) (a b : ∀ i : slots w, Arm (P i)) (r : ℂ) (J : ℝ),
      r * conj r = 1 ∧ (slots v).Nonempty ∧
      (∀ {m : ℕ} (e : Fin m ≃ slots w),
        let p := fun s => sequential e a b (fun i => c s i) (fun i => z s i) r
        let q := fun s => parallel e a b (fun i => c s i) (fun i => z s i) r
        (∀ s ∈ Ioo l u, p s = q s) ∧
        familyT slots S (f x) (f y)/12 ≤ balanced (p x) (p y) - 1/2 ∧
        ∀ H : ∀ w, Bool → Mat (Row (wiresOf P) (slots w)), Test slots S H →
          let best := balanced (accept slots H (f x)) (accept slots H (f y))
          (best-1/2)/6 ≤ balanced (p x) (p y)-1/2 ∧
          (0.500006 ≤ best → 0.500001 ≤ balanced (p x) (p y))) ∧
      (∀ {m : ℕ} (e : Fin m ≃ slots v) (hm : 1 ≤ m),
        Readout hm (fun s i => c s (e i)) (fun s i => z s (e i)) (fun i => D (e i)) t J) ∧
      J ≤ optimum slots S f t ∧ optimum slots S f t / 10 ≤ J ∧
      ∀ j ∈ WordFamily.values slots S f t, j / 10 ≤ J := by
  intro f S
  let _ : ∀ i, Nonempty (history (P i)) := fun i => history_nonempty _ (ha i) (ho i)
  have hp (s : ℝ) (hs : s ∈ Ioo l u) (i : ι) : proc (S i) (f s i) :=
    (c s i).physical _ (hc s hs i)
  obtain ⟨w,⟨a,b,r,hr,_,hd⟩,_,_⟩ := network_sixth (P := P) (X := f x) (Y := f y) slots
    ha ho (hp x hx) (hp y hy)
  obtain ⟨v,hv,_,hl,hu,hj⟩ := circuit_ten (slots := slots) ha ho ht hc hf hn
  refine ⟨w,v,a,b,r,_,hr,hv,?_,hj,hl,hu,?_⟩
  · intro m e p q
    have h := (hd m e (fun i => c x i) (fun i => c y i) (fun i => z x i) (fun i => z y i)
      ⟨fun i => hc _ hx i,fun _ => rfl⟩ ⟨fun i => hc _ hy i,fun _ => rfl⟩).1
    change familyT slots S (f x) (f y)/6 ≤ p y - p x at h
    refine ⟨fun s hs => (readouts_eq e a b _ _ r (fun i => hc _ hs i)).symm,?_,?_⟩
    · unfold balanced
      linarith only [h]
    · intro H hH
      have he := (le_abs_self _).trans (le_familyT hH (hp _ hx) (hp _ hy))
      dsimp only [balanced]
      constructor
      · linarith only [h,he]
      intro hbest
      linarith only [h,he,hbest]
  · intro j hs
    exact (div_le_div_of_nonneg_right
      (le_optimum (fun i => portSpace_traceless (P i)) ht hp hf hs) (by norm_num)).trans hu

end QuantumLearning.PaperJoint

end

end Papers.quantum_learning_and_measurement
