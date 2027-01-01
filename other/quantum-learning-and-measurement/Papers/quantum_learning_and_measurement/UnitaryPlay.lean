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

public import Papers.quantum_learning_and_measurement.UnitaryJet
public import Papers.quantum_learning_and_measurement.VectorLift

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical histories with a fixed number of stored quantum levels
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

/-- `rawMass` is given by `‖(WithLp.toLp 2 v : EuclideanSpace ℂ T)‖ ^ 2`. -/
def rawMass {T : Type} [Fintype T] (v : T → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ T)‖ ^ 2

omit [DecidableEq E] in
theorem rawMass_as_dot (v : E → ℂ) : (rawMass v : ℂ) = star v ⬝ᵥ v := by
  rw [dotProduct_comm]
  have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ E)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hh
  simpa [rawMass] using hh.symm

theorem Adapted.short (hk : Adapted K D) (θ : Fin p → ℝ) (v : Direction r → ℂ) :
    rawMass (K θ *ᵥ v) ≤ rawMass v := by
  rw [← Complex.real_le_real,rawMass_as_dot,rawMass_as_dot,
    star_mulVec,← dotProduct_mulVec,mulVec_mulVec,← sub_nonneg,← dotProduct_sub]
  have h := (hk.contraction θ).dotProduct_mulVec_nonneg v
  rwa [sub_mulVec,one_mulVec] at h

/-- `operate` is given by `fun w => realAction (P w.1 w.2) (fun θ => K θ *ᵥ realAction (Q w.1) (X
w.1) θ)`. -/
def operate (K : MatrixPath r p) (X : H → (Fin p → ℝ) → E → ℂ)
    (Q : H → Matrix (Direction r) E ℝ)
    (P : H → J → Matrix E (Direction r) ℝ) :
    (H × J) → (Fin p → ℝ) → E → ℂ :=
  fun w => realAction (P w.1 w.2) (fun θ => K θ *ᵥ realAction (Q w.1) (X w.1) θ)

/-- Surviving histories of a real controller. The norm deficit is a
single extra classical outcome. All decision matrices are parameter-free. -/
inductive Play (K : MatrixPath r p) (E : Type) [Fintype E] [DecidableEq E] :
    ℕ → {H : Type} → [Fintype H] → (H → (Fin p → ℝ) → E → ℂ) → Prop
  | start {H : Type} [Fintype H] (x : H → E → ℝ) (h : ∑ a, ∑ j, x a j ^ 2 = 1) :
      Play K E 0 (fun a _ j => (x a j : ℂ))
  | call {H J : Type} [Fintype H] [Fintype J] {m : ℕ}
      {X : H → (Fin p → ℝ) → E → ℂ}
      (prev : Play K E m X)
      (Q : H → Matrix (Direction r) E ℝ) (P : H → J → Matrix E (Direction r) ℝ)
      (hq : ∀ w, (Q w)ᵀ * Q w = 1) (hp : ∀ w, ∑ j, (P w j)ᵀ * P w j = 1) :
      Play K E (m+1) (operate K X Q P)

theorem Play.mass {X : H → (Fin p → ℝ) → E → ℂ} (hx : Play K E m X)
    (hk : Adapted K D) (θ : Fin p → ℝ) : ∑ w, rawMass (X w θ) ≤ 1 := by
  induction hx with
  | start x h =>
    exact le_of_eq ((Finset.sum_congr rfl fun a _ => norm_liftKet_sq (x a)).trans h)
  | @call H J _ _ m X prev Q P hq hp ih =>
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) ih
    let v : EuclideanSpace ℂ E := WithLp.toLp 2 (X w θ)
    let u := realAction (Q w) (X w) θ
    have he : rawMass u = rawMass (X w θ) :=
      congrArg (fun a : ℝ => a^2) ((liftIso (Q w) (hq w)).norm_map v)
    exact (liftOp_complete (P w) (hp w) (WithLp.toLp 2 (K θ *ᵥ u))).le.trans
      ((hk.short θ u).trans_eq he)

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
