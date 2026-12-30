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

public import Papers.quantum_learning_and_measurement.ResetBridgeGradient

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Variance-one budgets and root-length responses for fresh shots
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {U G F K T Y Z W : Mat n}


variable {H : Ω → Mat n} {y : Ω → ℝ}

/-- `standard` is given by `recordScore y a / √M`. -/
def standard (M : ℕ) (y : Ω → ℝ) (a : Fin M → Ω) : ℝ := recordScore y a / √M

omit [DecidableEq n] [Nonempty n] in
lemma weighted_moment (X : Mat n) (H : Ω → Mat n) (y : Ω → ℝ) :
    ∑ i, rp (H i) X * y i = rp X (moment H y) := by
  rw [moment_eval]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Nonempty n] in
lemma shot_normalized (hx : proc V X) (ht : tester V (∑ i, H i)) :
    ∑ i, rp (H i) X = 1 := by
  rw [← ht.rp_eq hx,rp_sum]
  exact Finset.sum_congr rfl fun _ _ => rp_comm _ _

omit [Nonempty n] in
lemma standard_mean (hx : proc V X) (hh : ∀ i, (H i).PosSemidef)
    (ht : tester V (∑ i, H i)) (M : ℕ) (y : Ω → ℝ) :
    ∑ a, standard M y a * rp (Phase.Metrology.independent M H a) (copies M X) =
      √M * rp (moment H y) X := by
  have he := (product_moments _ y (shot_normalized hx ht) M).2.1
  rw [weighted_moment,rp_comm] at he
  calc
    _ = (∑ a : Fin M → Ω, recordWeight (fun i => rp (H i) X) a * recordScore y a) / √M := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [standard,independent_weight hx.1 hh,div_mul_eq_mul_div,mul_comm]
    _ = _ := by rw [he,mul_div_right_comm,Real.div_sqrt]

omit [Nonempty n] in
lemma standard_budget (hx : proc V X) (hh : ∀ i, (H i).PosSemidef)
    (ht : tester V (∑ i, H i)) (hm : 0 < M)
    (hc : rp X (moment H y) = 0) (hy : rp X (Reset.second H y) ≤ 1) :
    ∑ a, standard M y a ^ 2 * rp (Phase.Metrology.independent M H a) (copies M X) ≤ 1 := by
  have he := (product_moments _ y (shot_normalized hx ht) M).2.2
  rw [weighted_moment,weighted_moment,hc,zero_pow (by decide : 2≠0),mul_zero,add_zero] at he
  calc
    _ = (∑ a : Fin M → Ω, recordWeight (fun i => rp (H i) X) a * recordScore y a ^ 2) / M := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [standard,independent_weight hx.1 hh,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),
        div_mul_eq_mul_div,mul_comm]
    _ ≤ _ := by rw [he,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hm).ne'];exact hy

omit [Nonempty n] in
theorem Surface.standard_moments (h : Surface V f A) (hh : ∀ i, (H i).PosSemidef)
    (ht : tester V (∑ i, H i)) (hm : 0 < M)
    (hc : rp (f 0) (moment H y) = 0) (hy : rp (f 0) (Reset.second H y) ≤ 1) :
    Moments (outcomes (Phase.Metrology.independent M H) f) (standard M y)
      (√M • gradient A (moment H y)) := by
  have hl := h.outcome_law (independent_psd M hh) (independent_normalized M ht)
  refine ⟨?_,standard_budget (h.valid 0) hh ht hm hc hy,?_⟩
  · unfold outcomes
    rw [standard_mean (h.valid 0) hh ht,rp_comm,hc,mul_zero]
  intro v
  apply ((hl.smooth v).mean_deriv _).unique
  have he : StopBridge.mean (standard M y)
      (observe v (outcomes (Phase.Metrology.independent M H) f)) =
      fun x => √M * rp (moment H y) (StopBridge.line v f x) :=
    funext fun x => standard_mean (h.valid (x • v)) hh ht M y
  rw [he]
  exact ((hasDerivAt_rp (h.slope v) (moment H y)).const_mul √M).congr_deriv (by
    rw [rp_comm]
    rfl)

theorem Surface.copies_report (h : Surface V f A) (hx : f 0 = U * Uᴴ)
    (hk : K ∈ compactReports V (f 0) U G) (hm : 0 < M) :
    ∃ (P : (Fin M → n) → E → ℝ) (y : n → ℝ),
      Meter V f M (Fin M → n) P ∧ Moments P (standard M y) (√M • gradient A K) := by
  obtain ⟨H,y,hh,hf,rfl,hc,hy⟩ := compact_readout hx hk
  exact ⟨_,y,.fresh hh hf.1 hf.2,h.standard_moments hh hf.1 hm hc hy⟩

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
