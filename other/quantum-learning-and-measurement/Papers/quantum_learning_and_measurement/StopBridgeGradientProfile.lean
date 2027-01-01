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

public import Papers.quantum_learning_and_measurement.StopBridgeGradientStop

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace Gradient
open StopHull StopTail
variable {E α β Ω ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Ω]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {Z : Ω → ℝ}
  {g : E →L[ℝ] ℝ} {T : Layout E}
open MeasurablePolicy.Secant.Menu (CompactMenus)
open MeasurablePolicy.Secant.Menu.Ordered.Feed (laboratory Realizable)
variable [FiniteDimensional ℝ E] {I : Type} {σ : I → Segment E} (S : Declared.Schedules I)

theorem sign (σ : I → Segment E) : Regular (S.simple σ) := by
  intro Ω _ P hp
  obtain ⟨_,_,T,_,h⟩ := hp
  exact physical (QubitTree.physical h)

theorem profile (h : CompactMenus σ) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → S.value σ v ≤ S.value σ w) ∧
      ((S.value σ v = 0 ∧ variances (laboratory σ S) g = ∅) ∨
       (0 < S.value σ v ∧ IsLeast (variances (laboratory σ S) g) (1 / S.value σ v) ∧
         1 / S.value σ v ∈ variances (Draw (S.simple σ)) g)) :=
  exact_variance (MeasurablePolicy.Secant.Menu.Ordered.Feed.benchmark S h) (sign S σ) g hg

theorem menu_attain (h : CompactMenus σ) {g : E →L[ℝ] ℝ} {v : E} (hv : g v = 1)
    (hp : 0 < S.value σ v) (hm : ∀ w, g w = 1 → S.value σ v ≤ S.value σ w) :
    ∃ (ι : Type) (_ : Fintype ι) (Ω : ι → Type) (_ : ∀ i, Fintype (Ω i))
      (w : ι → ℝ) (P : ∀ i, Ω i → E → ℝ) (Z : (Σ i, Ω i) → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ E + 1 ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, S.simple σ (Ω i) (P i)) ∧ Realizable σ S.paths (mixed w P) ∧
      HasFDerivAt (expected (mixed w P) Z) g 0 ∧ risk (mixed w P) Z = 1 / S.value σ v := by
  obtain ⟨ι,f,Ω,d,w,P,Z,hc,hw,ht,hd,hh,hy,he⟩ :=
    MeasurablePolicy.Secant.Menu.Ordered.Feed.attain S h hv hp hm
  have hl : Draw (S.simple σ) _ (mixed w P) := .mix hc hw ht hd
  exact ⟨ι,f,Ω,d,w,P,Z,hc,hw,ht,hd,hh,full (Regular.draw (sign S σ) hl) hy,he⟩

end Gradient
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
