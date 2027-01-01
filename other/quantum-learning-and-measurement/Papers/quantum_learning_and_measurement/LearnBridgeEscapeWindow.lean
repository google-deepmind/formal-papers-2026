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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpectralSquare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local spectral mass and independence from the chosen width
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
variable {X : Type*} {P : X → Spectrum ι M} {a b d ε : ℝ}

open Spectrum

/-- `Escape` is given by `∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ x w, K ≤ |w| → (P x).ν.real (Set.Icc
(w-a) (w+a)) ≤ ε`. -/
def Escape (P : X → Spectrum ι M) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ x w, K ≤ |w| →
    (P x).ν.real (Set.Icc (w-a) (w+a)) ≤ ε

/-- `PowerTail` is given by `∀ ε : ℝ, 0 < ε → ∃ S : Finset ℤ, ∀ n ∉ S, ∀ x, (P x).power n ≤ ε`. -/
def PowerTail (P : X → Spectrum ι M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset ℤ, ∀ n ∉ S, ∀ x, (P x).power n ≤ ε

theorem shifts (ha : 0 < a) (b : ℝ) :
    ∃ S : Finset ℝ, (∀ v ∈ S, |v| ≤ b) ∧
      ∀ w : ℝ, Set.Icc (w-b) (w+b) ⊆ ⋃ v ∈ S, Set.Icc (w+v-a) (w+v+a) := by
  obtain ⟨s,hs,hf,h⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := -b) (b := b)).totallyBounded a ha
  refine ⟨hf.toFinset,fun v hv => abs_le.mpr (hs (hf.mem_toFinset.mp hv)),?_⟩
  intro w u hu
  have hm : u-w ∈ Set.Icc (-b) b := by
    obtain ⟨hl,hr⟩ := hu
    constructor <;> linarith
  obtain ⟨v,hv,hb⟩ := Set.mem_iUnion₂.mp (h hm)
  refine Set.mem_iUnion₂.mpr ⟨v,hf.mem_toFinset.mpr hv,?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hb
  constructor <;> linarith [hb.1,hb.2]

theorem Escape.change (h : Escape P a) (ha : 0 < a) (hb : 0 < b) : Escape P b := by
  intro ε he
  obtain ⟨S,hs,hf⟩ := shifts ha b
  let δ := ε / (S.card+1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hk,hp⟩ := h _ hd
  refine ⟨K+b,by positivity,fun x w hw => ?_⟩
  refine (measureReal_mono (μ := (P x).ν) (hf w) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _v ∈ S, δ := by
      refine sum_le_sum fun v hv => hp x _ ?_
      have h₁ : |w| ≤ |w+v| + |v| := by
        simpa only [add_sub_cancel_right] using abs_sub (w+v) v
      linarith [hs v hv]
    _ ≤ ε := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
      exact mul_div_cancel₀ _ (by positivity)

theorem escape_iff (P : X → Spectrum ι M) (ha : 0 < a) (hb : 0 < b) :
    Escape P a ↔ Escape P b :=
  ⟨fun h => h.change ha hb,fun h => h.change hb ha⟩


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
