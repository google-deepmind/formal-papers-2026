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

public import Papers.quantum_learning_and_measurement.LearnBridgePairIntegration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two Wick pair operators commute on bounded symmetric coefficients
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

theorem Tested.double_int (h : Tested f B) (P Q : Spectrum ι M)
    (a b c e : Slot ι) (l : List (Stamp ι)) :
    Integrable (Function.uncurry (fun z w =>
      pair P a b z * integrand Q c e f (addPair a b z l) w)) (law.prod law) := by
  let Y := Domain × Domain
  let L : List (Timer ι Y) :=
    ⟨some a,fun y => y.1.1,measurable_fst.fst⟩ ::
    ⟨some b,fun y => y.1.2,measurable_fst.snd⟩ :: l.map Timer.fixed
  have he (y : Y) : read L y = addPair a b y.1 l := by
    change addPair a b y.1 (read (l.map Timer.fixed) y) = _
    rw [read_fixed]
  have hm := Regular.integrand h.regular Q c e measurable_snd L
  simp_rw [he] at hm
  have h₁ : StronglyMeasurable (fun z : Y => pair P a b z.1) :=
    ((pair_continuous P a b).comp continuous_fst).stronglyMeasurable
  refine (integrable_const (M*(M*B))).mono' (h₁.mul hm).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry,norm_mul]
  exact mul_le_mul (pair_bound P a b z.1) (h.integrand_bound Q c e _ _)
    (norm_nonneg _) P.nonneg

omit [Fintype ι] in
theorem swap_pairs (a b c e : Slot ι) (z w : Domain) (l : List (Stamp ι)) :
    (addPair a b z (addPair c e w l)).Perm (addPair c e w (addPair a b z l)) := by
  let A := [atTime a z.1, atTime b z.2]
  let B := [atTime c w.1, atTime e w.2]
  exact (List.perm_append_comm (l₁ := A) (l₂ := B)).append_right l

theorem Tested.exchange (h : Tested f B) (P Q : Spectrum ι M)
    (a b c e : Slot ι) (l : List (Stamp ι)) :
    insertPair P a b (insertPair Q c e f) l =
      insertPair Q c e (insertPair P a b f) l := by
  have he (U V : Spectrum ι M) (a b c e : Slot ι) :
      insertPair U a b (insertPair V c e f) l =
        ∫ z, ∫ w, pair U a b z * integrand V c e f (addPair a b z l) w ∂law ∂law := by
    simp_rw [integral_const_mul]
    rfl
  rw [he,he,integral_integral_swap (h.double_int P Q a b c e l)]
  refine integral_congr_ae (Eventually.of_forall fun w =>
    integral_congr_ae (Eventually.of_forall fun z => ?_))
  dsimp only [integrand]
  rw [h.symmetric (swap_pairs c e a b w z l),mul_left_comm]


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
