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

public import Papers.quantum_learning_and_measurement.WordSelectionContour

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An attained single-device optimization at the trial scale
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordContour WordArms
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}
/-- `Base` is given by `D = W*Vᴴ+V*Wᴴ ∧ ∀ F, tester S F → ampSq F W ≤ (Real.sqrt (jOne S X
D)/2)^2`. -/
def Base (S : Submodule ℝ (Mat n)) (X D V W : Mat n) :=
  D = W*Vᴴ+V*Wᴴ ∧ ∀ F, tester S F → ampSq F W ≤ (Real.sqrt (jOne S X D)/2)^2

/-- `Feasible` is given by `∃ g : Mat n, g.IsHermitian ∧ ∀ F, tester S F → charge V (twist V W g)
r F ≤ K`. -/
def Feasible (S : Submodule ℝ (Mat n)) (V W : Mat n) (r K : ℝ) :=
  ∃ g : Mat n, g.IsHermitian ∧ ∀ F, tester S F → charge V (twist V W g) r F ≤ K

/-- `Price` is given by `sInf {K | Feasible S V W r K}`. -/
def Price (S : Submodule ℝ (Mat n)) (V W : Mat n) (r : ℝ) :=
  sInf {K | Feasible S V W r K}

theorem base_exists (hv : traceless S) (hV : X = V * Vᴴ) (hD : D = W * Vᴴ + V * Wᴴ) :
    ∃ B, Base S X D V B := by
  obtain ⟨B,s,hB,hs,hb,he⟩ := optimal_amplitude hv hV ⟨W,hD⟩
  refine ⟨B,hB,?_⟩
  have hscale : Real.sqrt (jOne S X D)/2 = s := by
    rw [← he, show 4*s^2 = (2*s)^2 by ring, Real.sqrt_sq (by positivity)]
    ring
  rwa [hscale]

variable {r : ℝ}
theorem price_attained (hv : traceless S) (hx : proc S X) (hV : X = V * Vᴴ)
    (hW : Base S X D V W) (hr : 0 < r) :
    ∃ (U : Mat n) (d : ℝ), D = U*Vᴴ+V*Uᴴ ∧ 0 ≤ Price S V W r ∧ 0 ≤ d ∧
      Feasible S V W r (Price S V W r) ∧
      (∀ F, tester S F → charge V U r F ≤ Price S V W r) ∧
      ∀ l, 0 < l → l < 1 →
      ∃ (Z : Mat n) (y : ℝ), cross S Z ∧ (X*Z).trace = ((1-y : ℝ) : ℂ) ∧
        0 ≤ y ∧ y ≤ loss l*d^2 ∧ 0 ≤ (D*Z).trace.im ∧
        Price S V W r ≤ r^2*(Real.sqrt (jOne S X D)/2)^2 + r/l*(D*Z).trace.im +
          2*r*(Real.sqrt (jOne S X D)/2)*(ratio l)^2*d - d^2 := by
  obtain ⟨hB,hw⟩ := hW
  have hx' : proc S (V*Vᴴ) := hV ▸ hx
  obtain ⟨g,K,d,hg,hK,hd,hu,hmin,ha⟩ := optimal_phase hv hx' hr
    (show 0 ≤ Real.sqrt (jOne S X D)/2 by positivity) (W := W) hw
  have he : IsLeast {k | Feasible S V W r k} K := by
    refine ⟨⟨g,hg,hu⟩,?_⟩
    rintro t ⟨b,hb,ht⟩
    obtain ⟨F,hf,h⟩ := hmin b hb
    exact h.trans (ht F hf)
  have hU := hB.trans (twist_tangent V W hg).symm
  have hD : D.IsHermitian := hB.symm ▸ gram_derivative_hermitian V W
  rw [Price, he.csInf_eq]
  refine ⟨_,d,hU,hK,hd,he.1,hu,fun l hl hl' => ?_⟩
  apply orient hx.1.isHermitian hD
  have haa := ha l hl hl'
  rw [← hB, ← hV] at haa
  exact haa

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
