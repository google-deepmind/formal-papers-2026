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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitIntersection

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}


/-- `totalPrice` is given by `32768 * price d (stepSize j) ξ + 67108864 * b * price d η ξ`. -/
def totalPrice (d j b : ℕ) (η ξ : ℝ) :=
  32768 * price d (stepSize j) ξ + 67108864 * b * price d η ξ

omit [Nonempty n] [DecidableEq n] [Fintype n] in
lemma mapped_miss (q : Eval n α) (g : α → β) (X : Mat n) (G : β → Prop) :
    mapped q g X (miss G) = q X (miss (fun x => G (g x))) := rfl

omit [Nonempty n] in
lemma Lab.post_miss {q : Eval n α} (hq : Lab V R N q) (hx : proc V X)
    {g : α → β} {G : α → Prop} {G' : β → Prop}
    (h : ∀ a, G a → G' (g a)) (hm : q X (miss G) ≤ ξ) :
    mapped q g X (miss G') ≤ ξ := by
  rw [mapped_miss]
  exact hq.improve hx h hm

theorem joint (hv : traceless V) (hp : 0 < dim V) (hb : 0 < b) (hr : b ≤ R)
    (he : 0 < η) (he' : η ≤ 1 / 8) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (j : ℕ) :
    ∃ p : Eval n (Model V), Lab V R ⌊totalPrice (dim V) j b η ξ⌋₊ p ∧
      ∀ X, proc V X → p X (miss (fun W => certified V b (stepSize j) η X W.val)) ≤ 2*ξ := by
  obtain ⟨p,hp',hp₁⟩ := real_dyadic hv hp (hb.trans_le hr) hξ hξ' j
  obtain ⟨q,hq,hq₁⟩ := phase_final hv hp hb hr he he' hξ hξ'
  let post := fun Y W : Model V => chooseModel V b (stepSize j) η Y.val W.val
  have hq' := fun Y => hq.map (post Y)
  have hcost : 32768 * price (dim V) (stepSize j) ξ + 67108864 * b * price (dim V) η ξ ≤
      totalPrice (dim V) j b η ξ :=
    le_refl (32768 * price (dim V) (stepSize j) ξ + 67108864 * b * price (dim V) η ξ)
  refine ⟨_,hp'.combine hq' (mul_nonneg (by norm_num) (price_nn _ _ hξ.le))
    (mul_nonneg (by positivity) (price_nn _ _ hξ.le)) hcost,fun X hx => ?_⟩
  have hpost (Y : Model V) (hy : Accurate V (stepSize j) X Y.val) :
      mapped q (post Y) X (miss (fun W => certified V b (stepSize j) η X W.val)) ≤ ξ := by
    have h (W : Model V) (hw : Coherent V b η X W.val) :
        certified V b (stepSize j) η X (post Y W).val := by
      have hh : X ∈ accepted V b (stepSize j) η Y.val W.val := ⟨kept hv hx hy, hw⟩
      exact certify hv Y.prop hb he.le he' hh (chosen hh)
    exact hq.post_miss hx (g := post Y) (G := fun W => Coherent V b η X W.val)
      (G' := fun W => certified V b (stepSize j) η X W.val) (fun W hw => h W hw) (hq₁ X hx)
  exact (hp'.union hq' hx hξ.le (hp₁ X hx) hpost).trans_eq (two_mul ξ).symm

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
