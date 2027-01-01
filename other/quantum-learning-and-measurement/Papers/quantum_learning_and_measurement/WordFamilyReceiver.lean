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

public import Papers.quantum_learning_and_measurement.WordFamilyOrder
public import Papers.quantum_learning_and_measurement.StreamFisherReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Network readouts for the selected sequence

The two physical readouts of the phase design have the same information.
The independent receivers have a product record. The choice between the
designs uses the two program values and precedes the observations.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily
open QuantumLearning.CombFactor QuantumLearning.CombFactor.Network

section List

variable {m : ℕ} {P : Fin m → List Port} {c : ℝ → ∀ i, Circuit (P i)}
    {z : ℝ → Fin m → ℂ} {D : ∀ i, Sq (P i) ℂ} {l t u : ℝ}

/-- A record measurement and a phase experiment on the ordered list.
The final inequality concerns the law of the chosen measurement. -/
def Readout (hm : 1 ≤ m) (c : ℝ → ∀ i, Circuit (P i)) (z : ℝ → Fin m → ℂ)
    (D : ∀ i, Sq (P i) ℂ) (t J : ℝ) : Prop :=
  let X := Stream.readings c z t
  let S := Stream.listSpace P
  ∃ (T : ∀ i, Tester (P i) (history (P i))) (E : ∀ i, history (P i) → Sq (P i) ℂ)
    (a b : ∀ i, Arm (P i)) (j : ℝ),
    (∀ i y, (E i y).PosSemidef) ∧ (∀ i, ∑ y, E i y = 1) ∧
    (-Complex.I) * conj (-Complex.I) = 1 ∧
    (∀ i, axes hm (-Complex.I) i * conj (axes hm (-Complex.I) i) = 1) ∧
    Stream.recordInformation T E c z t = ∑ i, jStar (S i) (X i) (D i) ∧
    bitInformation (fun x => serial (siteArms a b (c x) (z x)) (-Complex.I)) t = j ∧
    bitInformation (fun x => simultaneous (siteArms a b (c x) (z x)) (-Complex.I) hm) t = j ∧
    Stream.rSigma S X D ^ 2 ≤ j ∧
    J ≤ (if Stream.rSigma S X D ^ 2 ≤ ∑ i, jStar (S i) (X i) (D i)
      then Stream.recordInformation T E c z t else j)

/-- Use the physical realization and its exact record and bit laws.
Only the two individual design guarantees enter the comparison. -/
theorem readout (hm : 1 ≤ m) (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u) (hc : ∀ x ∈ Set.Ioo l u, ∀ i, (c x i).ValidAt (z x i))
    (hf : ∀ i, HasDerivAt (fun x => (c x i).scaled (z x i)) (D i) t) {J : ℝ}
    (hj : J ≤ max (∑ i, jStar (portSpace (P i)) (Stream.readings c z t i) (D i))
      (Stream.rSigma (Stream.listSpace P) (Stream.readings c z t) D ^ 2)) :
    Readout hm c z D t J := by
  obtain ⟨T,E,a,b,j,hE,h1,hu,haxis,hr,hs,hs',hb,_⟩ := Stream.circuit_thirty ha ho hm ht hc hf
  refine ⟨T,E,a,b,j,hE,h1,hu,haxis,hr,hs,hs',hb,hj.trans ?_⟩
  split
  next h => rw [hr]; exact max_le le_rfl h
  next h => exact max_le ((le_of_not_ge h).trans hb) hb

end List

variable {ι Ω : Type} {P : ι → List Port} {c : ℝ → ∀ i, Circuit (P i)}
    {z : ℝ → ι → ℂ} {D : ∀ i, Sq (P i) ℂ} {l t u : ℝ}

/-- Physical readout on any supplied ordering of a nonempty word. -/
theorem ordered_readout {I : Finset ι} {m : ℕ} (e : Fin m ≃ I) (hm : 1 ≤ m)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u) (hc : ∀ x ∈ Set.Ioo l u, ∀ i, (c x i).ValidAt (z x i))
    (hf : ∀ i, HasDerivAt (fun x => (c x i).scaled (z x i)) (D i) t) {J : ℝ}
    (hj : J ≤ score (fun i => portSpace (P i)) (fun i => (c t i).scaled (z t i)) D I) :
    Readout hm (fun x i => c x (e i)) (fun x i => z x (e i)) (fun i => D (e i)) t J := by
  rw [score_reindex e] at hj
  exact readout hm (fun i => ha (e i)) (fun i => ho (e i)) ht
    (fun x hx i => hc x hx (e i)) (fun i => hf (e i)) hj

/-- A single word, chosen from the known design values, can be read
in its permitted order. The record readout uses independent receivers.
For the phase readout the serial and simultaneous laws attain the
same information. If all words are empty, the benchmark is zero. -/
theorem circuit_ten [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u) (hc : ∀ x ∈ Set.Ioo l u, ∀ i, (c x i).ValidAt (z x i))
    (hf : ∀ i, HasDerivAt (fun x => (c x i).scaled (z x i)) (D i) t) {slots : Ω → Finset ι}
    (hn : ∃ w, (slots w).Nonempty) :
    let S := fun i => portSpace (P i)
    let f := fun x i => (c x i).scaled (z x i)
    let J := benchmark slots S (f t) D
    ∃ w, (slots w).Nonempty ∧ J = score S (f t) D (slots w) ∧
      J ≤ optimum slots S f t ∧ optimum slots S f t / 10 ≤ J ∧
      ∀ {m : ℕ} (e : Fin m ≃ slots w) (hm : 1 ≤ m),
        Readout hm (fun x i => c x (e i)) (fun x i => z x (e i)) (fun i => D (e i)) t J := by
  let _ : ∀ i, Nonempty (history (P i)) := fun i => history_nonempty _ (ha i) (ho i)
  let S := fun i => portSpace (P i)
  let f := fun x i => (c x i).scaled (z x i)
  have hv : ∀ i, traceless (S i) := fun i => portSpace_traceless _
  have hp (x : ℝ) (hx : x ∈ Set.Ioo l u) (i : ι) : proc (S i) (f x i) :=
    (c x i).physical _ (hc x hx i)
  obtain ⟨w,hw,he⟩ := nonempty_winner hv (hp t ht) D hn
  obtain ⟨hl,hu⟩ := ten hv ht hp hf slots
  refine ⟨w,hw,he,hl,?_,?_⟩
  · exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr (by rw [mul_comm]; exact hu)
  · intro m e hm
    exact ordered_readout e hm ha ho ht hc hf he.le

end QuantumLearning.WordFamily

end

end Papers.quantum_learning_and_measurement
