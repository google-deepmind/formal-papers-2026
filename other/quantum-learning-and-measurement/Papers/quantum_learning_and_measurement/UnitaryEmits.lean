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

public import Papers.quantum_learning_and_measurement.UnitaryPlay

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Composing nominal and derivative coordinates across calls
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

/-- `Emits` is given by `∃ X, Play K E m X ∧ ∀ w, RealResponse D (X w) (x w) (b w)`. -/
def Emits (K : MatrixPath r p) (D : Matrix (Fin r) (Fin p) ℝ) (m : ℕ)
    (x : H → E → ℝ) (b : H → Fin r → E → ℝ) : Prop :=
  ∃ X, Play K E m X ∧ ∀ w, RealResponse D (X w) (x w) (b w)

theorem Emits.start {x : H → E → ℝ} {b : H → Fin r → E → ℝ}
    (h : ∑ w, ∑ j, x w j ^ 2 = 1) (hz : ∀ w i, b w i = 0) :
    Emits K D 0 x b := by
  refine ⟨_,Play.start x h,fun w => ⟨fun j => rfl,fun i j => ?_⟩⟩
  exact ⟨0,hasDerivAt_const _ _,by simp [hz]⟩

theorem Emits.next {x : H → E → ℝ} {b : H → Fin r → E → ℝ}
    {x' : H × J → E → ℝ} {b' : H × J → Fin r → E → ℝ}
    (hx : Emits K D m x b) (hk : Adapted K D)
    (Q : H → Matrix (Direction r) E ℝ) (P : H → J → Matrix E (Direction r) ℝ)
    (hq : ∀ w, (Q w)ᵀ * Q w = 1) (hp : ∀ w, ∑ j, (P w j)ᵀ * P w j = 1)
    (a : H → ℝ) (ha : ∀ w, Q w *ᵥ x w = a w • basis none)
    (h0 : ∀ w j, P w j *ᵥ (a w • basis none) = x' (w, j))
    (h1 : ∀ w j t, P w j *ᵥ (a w • basis (some t) + Q w *ᵥ b w t) = b' (w, j) t) :
    Emits K D (m+1) x' b' := by
  obtain ⟨X,hpX,hr⟩ := hx
  refine ⟨_,Play.call hpX Q P hq hp,?_⟩
  rintro ⟨w,j⟩
  have he := (hr w).fixed (Q w)
  rw [ha] at he
  have ht := (he.signal hk).fixed (P w j)
  simp only [h0,h1] at ht
  exact ht

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
