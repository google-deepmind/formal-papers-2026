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

public import Papers.quantum_learning_and_measurement.PaperAuditQRepeat
public import Papers.quantum_learning_and_measurement.WordFamilyTen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fixed apparatus for a differentiable observable family

The apparatus is chosen before the parameter, the ordering and the
circuits representing the processes. The information is computed from the
probabilities seen at the apparatus. The circuit representatives may jump.
-/

noncomputable section
open Matrix Phase Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

namespace QuantumLearning.RepeatedReadout
open CombFactor WordBinary WordDistance WordFamily Reset.Ports

variable {ι : Type} {P : ι → List Port} {l t u : ℝ}

/-- `Curve` is given by `∀ x ∈ Set.Ioo l u, realizes P (f x) (c x) (z x)`. -/
def Curve (P : ι → List Port) (f : ℝ → ∀ i, Sq (P i) ℂ) (l u : ℝ)
    (c : ℝ → ∀ i, Circuit (P i)) (z : ℝ → ι → ℂ) : Prop :=
  ∀ x ∈ Set.Ioo l u, realizes P (f x) (c x) (z x)

/-- `measuredInfo` is given by `∑ y, if 0 < p t y then deriv (fun x => p x y) t ^ 2 / p t y else
0`. -/
def measuredInfo {Y : Type} [Fintype Y] (p : ℝ → Y → ℝ) (t : ℝ) :=
  ∑ y, if 0 < p t y then deriv (fun x => p x y) t ^ 2 / p t y else 0

variable {f : ℝ → ∀ i, Sq (P i) ℂ}

theorem curve_exists (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (portSpace (P i)) (f x i)) :
    ∃ c, ∀ z, Curve P f l u c z := by
  classical
  let g (x : ℝ) := if x ∈ Set.Ioo l u then x else t
  have hg (x : ℝ) : g x ∈ Set.Ioo l u := by unfold g; split <;> assumption
  choose c hc using fun x => realizes_exists ha ho (hp (g x) (hg x))
  exact ⟨c,fun z x hx => by simpa only [g,ite_eq_left hx] using hc x (z x)⟩

variable [DecidableEq ι]

section Readout
variable [Fintype ι]

/-- `Frozen` has type `Prop` in A fixed apparatus for a differentiable observable family. -/
def Frozen (P : ι → List Port) (f : ℝ → ∀ i, Sq (P i) ℂ) (l t u J : ℝ) : Prop :=
  (∃ c, ∀ z, Curve P f l u c z) ∧
  ((∃ (T : ∀ i, Tester (P i) (history (P i))) (E : ∀ i, history (P i) → Sq (P i) ℂ),
      (∀ i y, (E i y).PosSemidef) ∧ (∀ i, ∑ y, E i y = 1) ∧
      ∀ c z, Curve P f l u c z →
        measuredInfo (fun x => localLaw T E (c x) (z x)) t = J) ∨
    (∃ (a b : ∀ i, Arm (P i)),
      ∀ (m : ℕ) (e : Fin m ≃ ι) c z, Curve P f l u c z →
        measuredInfo (fun x => toss (sequential e a b (c x) (z x) (-Complex.I))) t = J ∧
        measuredInfo (fun x => toss (parallel e a b (c x) (z x) (-Complex.I))) t = J))

theorem measured_eq {Y : Type} [Fintype Y] {p : ℝ → Y → ℝ}
    {H : Y → Mat (∀ i, wiresOf P i)}
    (ht : t ∈ Set.Ioo l u) (he : ∀ x ∈ Set.Ioo l u, p x = sample (f x) H) :
    measuredInfo p t = Stream.lawInformation H f t := by
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : (fun x => p x y) =ᶠ[𝓝 t] Stream.outcomeLaw H f y :=
    by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact congrFun (he x hx) y
  rw [h.eq_of_nhds,h.deriv_eq]

theorem product_frozen (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (portSpace (P i)) (f x i))
    {G : ∀ i, history (P i) → Sq (P i) ℂ}
    (hg : ∀ i y, (G i y).PosSemidef) (hs : ∀ i, tester (portSpace (P i)) (∑ y, G i y)) :
    Frozen P f l t u (Stream.lawInformation (Stream.independent G) f t) := by
  choose T E hE using fun i =>
    (tester_iff (F := G i) (ha i) (ho i)).mp ⟨hg i,hs i⟩
  refine ⟨curve_exists ha ho ht hp,Or.inl ⟨T,E,fun i => (hE i).1,fun i => (hE i).2.1,?_⟩⟩
  intro c z hc
  exact measured_eq ht fun x hx => (local_law ho (hp x hx) hg (fun i => (hE i).2.2)
    (hc x hx)).symm

theorem parity_frozen (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (portSpace (P i)) (f x i))
    {D F Z : ∀ i, Sq (P i) ℂ} {H K : Mat (∀ i, wiresOf P i)}
    (h : Stream.Parity (spaces P) (f t) D F Z H K) :
    Frozen P f l t u (Stream.lawInformation (Stream.bitEffects H K) f t) := by
  choose a b he using fun i => arms_realized (ha i) (ho i) (h.blocks i)
  refine ⟨curve_exists ha ho ht hp,Or.inr ⟨a,b,?_⟩⟩
  intro m e c z hc
  have law (x : ℝ) (hx : x ∈ Set.Ioo l u) :
      toss (sequential e a b (c x) (z x) (-Complex.I)) =
        sample (f x) (Stream.bitEffects H K) := by
    rw [ordered_bit e he _ _ _ (hc x hx).1,funext (hc x hx).2,
      bit_law (hp x hx) h.test,h.law _ (hp x hx)]
  refine ⟨measured_eq ht law,measured_eq ht fun x hx => ?_⟩
  exact (congrArg toss (readouts_eq e a b _ _ _ (hc x hx).1)).trans (law x hx)

end Readout

theorem design_frozen (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (portSpace (P i)) (f x i))
    {D : ∀ i, Sq (P i) ℂ} {I : Finset ι} (d : Design I (spaces P) f D t) :
    Frozen (fun i : I => P i) (fun x => onWord I (f x)) l t u d.earned := by
  unfold Design.earned
  split
  · exact product_frozen (P := fun i : I => P i) (f := fun x => onWord I (f x))
      (fun i => ha i) (fun i => ho i) ht (fun x hx i => hp x hx i)
      d.local_pos d.local_total
  · exact parity_frozen (P := fun i : I => P i) (f := fun x => onWord I (f x))
      (fun i => ha i) (fun i => ho i) ht (fun x hx i => hp x hx i)
      d.parity

end QuantumLearning.RepeatedReadout
end

end Papers.quantum_learning_and_measurement
