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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitVariance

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : E} {a : Ω → E} {p : Eval n E}


omit [Nonempty n] [DecidableEq n] in
lemma normalized_mean (H : Ω → Mat n) (f : Ω → ℝ) (h : ℝ) (X Y : Mat n) :
    ∑ i, rp (H i) X • (f i / √(denom (bundle H f) Y h)) =
      normalizedMean Y h (bundle H f) X := by
  rw [normalizedMean,bundle_mean,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul,← mul_div_assoc,mul_comm]

omit [Nonempty n] in
lemma normalized_square (H : Ω → Mat n) (f : Ω → ℝ) (hq : bundle H f ∈ reports V)
    (hy : proc V Y) (hh : 0 < h) (hxy : Comparable V h X Y) :
    ∑ i, rp (H i) X * ‖f i / √(denom (bundle H f) Y h)‖ ^ 2 ≤ 2 := by
  have hd := denom_pos hy hh hq
  simp only [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt hd.le,
    ← mul_div_assoc, ← Finset.sum_div]
  rw [div_le_iff₀ hd]
  have he : ∑ i, rp (H i) X * f i ^ 2 = square (bundle H f) X := by
    rw [bundle_square]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact (le_add_of_nonneg_right (sq_nonneg h)).trans (hxy _ hq).1

omit [Nonempty n] in
theorem real_trial {q : Report n} (hr : 0 < R) (hq : q ∈ reports V) (hy : proc V Y)
    (hh : 0 < h) :
    ∃ p : Eval n ℝ, Lab V R 1 p ∧
      ∀ X, proc V X → Comparable V h X Y →
        Centered (p X) (normalizedMean Y h q X) ∧ p X (risk (normalizedMean Y h q X)) ≤ 2 := by
  obtain ⟨Ω, _, H, f, hp, ht, hf, rfl⟩ := realized hq
  let a := fun i => f i / √(denom (bundle H f) Y h)
  refine ⟨_, (Lab.single hr hp ht).map a, fun X hx hxy => ?_⟩
  have hl := (sample_law hp ht hx).2
  have he := normalized_mean H f h X Y
  exact ⟨centered_draw hl he, (variance_draw (r := fun T i => rp (H i) T)
    (a := a) (X := X) hl he).trans (normalized_square H f hq hy hh hxy)⟩

omit [Nonempty n] in
theorem phase_trial (hm : 0 < m) (hr : m ≤ R) (hz : cross V Z) :
    ∃ p : Eval n ℂ, Lab V R m p ∧
      ∀ X, proc V X → Centered (p X) (z Z X ^ m) ∧ p X (risk (z Z X ^ m)) ≤ 4 :=
  ⟨_,(Lab.coherent hm hr hz).map read,fun _ hx => phase_variance hz hx m⟩

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
