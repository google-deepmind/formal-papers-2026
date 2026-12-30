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

public import Papers.quantum_learning_and_measurement.ResetBridgeMaximizers

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two three-call limits and the optimizer for any vanishing angle
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


open Filter Topology
namespace Candidate

variable {α : Type*} {F : Filter α} {f : α → Candidate}


lemma declared_formula (c : Candidate) (a : Bool) :
    (tree c.γ).value a true Tree.prior / c.γ.θ =
      Real.sqrt ((c.γ.s/c.γ.θ)^2+c.γ.k^2*((1-(c.γ.ks 2)^2)/c.γ.θ^2)) := by
  rw [Tree.declared_contrast,overlap,← Real.sqrt_sq c.positive.le,
    ← Real.sqrt_div' _ (sq_nonneg _)]
  congr 1
  rw [Real.sqrt_sq c.positive.le]
  have h := c.positive
  field_simp
  linarith only [c.γ.unit]

lemma declared_limit (h : shrinks F f) (a : Bool) :
    Tendsto (fun i => (tree (f i).γ).value a true Tree.prior / (f i).γ.θ)
      F (𝓝 (Real.sqrt 5)) := by
  have hh := (((sine_ratio h).pow 2).add (((cosine h).pow 2).mul (double_sine h))).sqrt
  rw [show (1:ℝ)^2+1^2*4=5 by norm_num] at hh
  exact hh.congr' (Eventually.of_forall fun i => ((f i).declared_formula a).symm)

end Candidate

open Candidate

variable {α : Type*} {F : Filter α} {g : α → Angle}

theorem small_limit (a b : Bool)
    (hg : Tendsto (fun i => (g i).θ) F (𝓝[>] 0)) :
    Tendsto (fun i => (tree (g i)).value a false Tree.prior / (g i).θ) F (𝓝 coefficient) ∧
    Tendsto (fun i => (tree (g i)).value b true Tree.prior / (g i).θ) F (𝓝 (Real.sqrt 5)) := by
  classical
  have he (i) : ∃ c : Candidate, c.best a ∧ (0 < (g i).θ → c.γ = g i) := by
    by_cases hi : 0 < (g i).θ
    · obtain ⟨c,hc,h⟩ := exists_best _ hi a
      exact ⟨c,h,fun _ => hc⟩
    · let γ : Angle := ⟨Real.pi/2,Real.pi_div_two_pos.le,le_rfl⟩
      obtain ⟨c,_,h⟩ := exists_best γ Real.pi_div_two_pos a
      exact ⟨c,h,fun h' => (hi h').elim⟩
  choose f hf hk using he
  obtain ⟨h,h'⟩ := tendsto_nhdsWithin_iff.mp hg
  have he : ∀ᶠ i in F, (f i).γ = g i := h'.mono hk
  have hs : shrinks F f := h.congr' (he.mono fun i hi => congrArg Angle.θ hi.symm)
  constructor
  · refine (best_limit hs (Eventually.of_forall hf)).congr' ?_
    filter_upwards [he] with i hi
    rw [Candidate.value,show _ = _ from hf i,hi]
  · refine (declared_limit hs b).congr' ?_
    filter_upwards [he] with i hi
    rw [hi]

theorem optimum_limit (a : Bool) (hg : Tendsto (fun i => (g i).θ) F (𝓝 0))
    {p s : α → ℝ} (hpos : ∀ i, 0 < (g i).θ)
    (hl : ∀ i, Legal (g i) (p i) (s i))
    (hm : ∀ i, result (g i) (p i) (s i) = (tree (g i)).value a false Tree.prior) :
    Tendsto p F (𝓝 probability) := by
  choose t ht he using fun i => (hl i).reparametrize (hpos i)
  let f := fun i => (⟨g i,hpos i,p i,t i,ht i⟩ : Candidate)
  have hb (i) : (f i).best a := by
    change result (g i) (p i) (overlapAt (g i) (p i) (t i)) = _
    rw [← he i]
    exact hm i
  exact (best_parameters (f := f) (F := F) hg (Eventually.of_forall hb)).1

end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
