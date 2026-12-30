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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitMargin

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

variable {p j : ℕ} {u : ℝ}


theorem from_proxy (hv : traceless V) (hx : proc V X) (hy : proc V Y) (hξ : 0 < ξ)
    (hb : 0 < b) (hbR : b = R ∨ 1 ≤ 128 * b * scale (dim V) N ξ)
    (hp : proxySq V X Y b ≤ 80 * scale (dim V) N ξ) : allUses V N R ξ X Y := by
  intro L w hw hl
  have h₁ : √(10*w)*proxy V X Y b ≤ margin (dim V) N ξ w := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (proxy_nonneg _ _ _ _))
      (margin_nonneg _ _ _ _)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),proxy_sq,margin_sq _ _ hξ hw]
    linarith only [mul_le_mul_of_nonneg_left hp hw]
  have h₂ (h : Paths b L w) :=
    (segment hv hx hy hb hw h).trans (min_le_min le_rfl h₁)
  rcases hbR with rfl|hr
  · exact h₂ hl
  rcases le_or_gt w b with h|h
  · exact h₂ (hl.short hb h)
  have hn : 0 ≤ scale (dim V) N ξ := by unfold scale; positivity
  have hh : 1 ≤ 800*w*scale (dim V) N ξ :=
    hr.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  exact (distance_range hx hy _).2.trans (le_min le_rfl (margin_large hξ hw hh))

omit [Nonempty n] in
lemma fixed (G : Mat n → Model V → Prop) (hG : ∀ X, proc V X → ∀ Y, G X Y)
    (N R : ℕ) (ht : 0 ≤ t) :
    ∃ P : Eval n (Model V), Lab V R N P ∧
      ∀ X, proc V X → P X (miss (G X)) ≤ t := by
  let Y : Model V := ⟨1,proc_one V⟩
  exact ⟨ret Y, (Lab.pure Y).cap (Nat.zero_le _),
    fun X hx => (miss_refl (G := G X) (hG X hx Y)).le.trans ht⟩

theorem simultaneous (hv : traceless V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ P : Eval n (Model V), Lab V R N P ∧
      ∀ X, proc V X → P X (miss (fun W => allUses V N R ξ X W.val)) ≤ 2*ξ := by
  by_cases hd : dim V = 0
  · exact fixed _ (fun _ hx Y => constant_bound hd hx Y.prop N R ξ) N R (by positivity)
  by_cases hu : scale (dim V) N ξ ≤ 1/64
  · obtain ⟨hb,_,hbR,P,hP,h⟩ := accurate_model hv (Nat.pos_of_ne_zero hd) hn hr hξ hξ' hu
    refine ⟨P,hP,fun X hx => ?_⟩
    exact hP.improve hx (fun W hw => from_proxy hv hx W.prop hξ hb hbR hw) (h X hx)
  exact fixed _ (fun _ hx Y => trivial_bound hv hx Y.prop hr hξ (lt_of_not_ge hu))
    N R (by positivity)

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
