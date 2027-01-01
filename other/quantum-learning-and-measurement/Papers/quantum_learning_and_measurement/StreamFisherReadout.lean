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

public import Papers.quantum_learning_and_measurement.StreamFisherNetwork

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A thirtieth of the joint list information from finite network outcomes
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open QuantumLearning.CombFactor QuantumLearning.CombFactor.Network Filter Topology
open Metrology (jStar regular_receiver observed)

variable {m : ℕ} {P : Fin m → List Port}
  {c : ℝ → ∀ i, Circuit (P i)} {z : ℝ → Fin m → ℂ} {l t u : ℝ}
  {H K : Mat (∀ i, history (P i))} {X D F Z : ∀ i, Sq (P i) ℂ}

/-- Both circuit laws are evaluated at the design point with fixed receivers.
Only the observable scaled processes are required to have derivatives. -/
theorem circuit_thirty (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hm : 1 ≤ m) (ht : t ∈ Set.Ioo l u)
    (hc : ∀ x ∈ Set.Ioo l u, ∀ i, (c x i).ValidAt (z x i))
    (hf : ∀ i, HasDerivAt (fun x => (c x i).scaled (z x i)) (D i) t) :
    let X := readings c z t
    let V := listSpace P
    ∃ (T : ∀ i, Tester (P i) (history (P i))) (E : ∀ i, history (P i) → Sq (P i) ℂ)
      (a b : ∀ i, Arm (P i)) (j : ℝ),
      (∀ i y, (E i y).PosSemidef) ∧ (∀ i, ∑ y, E i y = 1) ∧
      (-Complex.I) * conj (-Complex.I) = 1 ∧
      (∀ i, axes hm (-Complex.I) i * conj (axes hm (-Complex.I) i) = 1) ∧
      recordInformation T E c z t = ∑ i, jStar (V i) (X i) (D i) ∧
      bitInformation (fun x => serial (siteArms a b (c x) (z x)) (-Complex.I)) t = j ∧
      bitInformation (fun x => simultaneous (siteArms a b (c x) (z x)) (-Complex.I) hm) t = j ∧
      rSigma V X D ^ 2 ≤ j ∧ max (recordInformation T E c z t) j ≤ jAll V X D ∧
      jAll V X D ≤ 30 *
        (if rSigma V X D ^ 2 ≤ ∑ i, jStar (V i) (X i) (D i)
          then recordInformation T E c z t else j) := by
  let _ : ∀ i, Nonempty (history (P i)) := fun i => history_nonempty _ (ha i) (ho i)
  let f := readings c z
  have hv : ∀ i, traceless (listSpace P i) := fun i => portSpace_traceless _
  have hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (listSpace P i) (f x i) :=
    fun x hx i => (c x i).physical _ (hc x hx i)
  obtain ⟨G,F,Z,H,K,hg,htest,hfloor,_,_,_,h,_,he,_,hlo,hhi,hup⟩ := attained_thirty hv ht hp hf
  choose T E hE h1 hobs using fun i =>
    regular_receiver (ha i) (ho i) (hg i) (htest i) (hfloor i)
  have hrecord := record_eq T E G hg hobs ht hc
  obtain ⟨a,b,_,hnet⟩ := h.network ha ho hm
  have hu : (-Complex.I) * conj (-Complex.I) = 1 := by simp
  refine ⟨T,E,a,b,lawInformation (bitEffects H K) f t,hE,h1,hu,axes_unit hm hu,
    hrecord.trans he,?_,?_,hlo,?_,?_⟩
  · apply bitInformation_eq
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact (hnet _ _ (hc x hx)).1
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hn := hnet _ _ (hc x hx)
    exact (congrArg (fun y => 1-y) hn.1).trans hn.2.2
  · apply bitInformation_eq
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact (hnet _ _ (hc x hx)).2.1
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hn := hnet _ _ (hc x hx)
    exact (congrArg (fun y => 1-y) hn.2.1).trans hn.2.2
  · rw [hrecord]
    exact hhi
  rw [hrecord]
  exact hup


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
