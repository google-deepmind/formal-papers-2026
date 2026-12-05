/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierFreeModelPolynomialTests
public import Papers.fourier_ten_percent.FourierFreeModelObserved

/-! On the simultaneous reduced-word event, the finite eigenbasis cutoff and
inverse tests approximate the free conditional tests of the same affine pencil. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open FourierPencilComparison RandomColorSpectralWindow
open scoped Matrix Matrix.Norms.L2Operator

variable {B J I Ω : Type*} [DecidableEq B] [Monoid J] [Fintype J] [DecidableEq J]
  [Fintype I]

open Classical in
/-- The observed centered-word event through twice the test order controls both
finite spectral tests against their actual reduced-model conditional references. -/
theorem observed_affine_spectral_tests (p : ColorMass B J) (U : B → Matrix I I ℂ)
    (unitary : ∀ s, (U s)ᴴ * U s = 1) (color : B → I → Ω → J)
    (σ : I → Ω) (s t : B) (i j : I) (hk : 0 < (p s).val (color s i (σ i)))
    (poly : Terms B J) (affine : ∀ u ∈ poly, u.2.length ≤ 1)
    (herm : (eval (sampledAtoms U color σ) poly).IsHermitian)
    (self : IsSelfAdjoint (eval (freeAtoms p) poly)) (K a : ℝ) (m : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (good : ∀ w : List (B × J), (w.map Prod.fst).IsChain (· ≠ ·) → w.length ≤ 2 * m →
      ‖FourierWordProbability.observe U s t (FourierWordProbability.word U
        (fun k u z => indicatorCentered p k (color k.1 u z)) σ w) i j -
      FourierWordProbability.referenceEntry s t
        (fun k u z => indicatorCentered p k (color k.1 u z)) σ w i j‖ ≤ η) :
    let T := FourierCenteredWords.mass poly * 2
    let R := freeObservation p s t i j (color s i (σ i))
    let L := entryObservation U s t i j
    let A := eval (freeAtoms p) poly
    ‖L ((spectral herm (cutoff K a)) ^ m) -
      R (cfc (fun x : ℝ => (cutoff K a x) ^ m) A)‖ ≤
      (|K ^ 2 / (K ^ 2 - a ^ 2)| + |(K ^ 2 - a ^ 2)⁻¹| * T ^ 2) ^ m * η ∧
    ‖L (spectral herm (fun x => inverseTest K x m)) -
      R (cfc (fun x : ℝ => inverseTest K x m) A)‖ ≤
      |(K ^ 2)⁻¹| * T * (∑ k ∈ Finset.range m, (1 + |(K ^ 2)⁻¹| * T ^ 2) ^ k) * η := by
  dsimp only
  rw [finite_cutoff_eq, free_cutoff_eq _ self, finite_inverseTest_eq, free_inverseTest_eq _ self]
  let P := sampledAtoms U color σ
  let Q := freeAtoms p
  let L := entryObservation U s t i j
  let R := freeObservation p s t i j (color s i (σ i))
  have moments (k : ℕ) (hk' : k ≤ 2*m) :
      ‖L ((eval P poly)^k)-R ((eval Q poly)^k)‖ ≤
          (FourierCenteredWords.mass poly * 2)^k * η := by
    have obs := observed_polynomial_comparison p U unitary color σ s t i j hk
      (raise poly k) k (raise_degree poly k affine) hη
      (fun w hw hl => good w hw (hl.trans hk'))
    simpa only [raise_evaluates, raise_mass, mul_pow, mul_assoc] using obs
  exact ⟨cutoff_test_error L R _ _ K a m moments, inverse_test_error L R _ _ K m moments⟩

end FourierFreeModel

end

end Papers.fourier_ten_percent
