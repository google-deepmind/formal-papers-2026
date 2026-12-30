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

public import Papers.quantum_learning_and_measurement.StopBridgeCompact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


open StopTail

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Block
variable (b : Block E)

theorem gain_congr (u : b.Controls) {q p : ℕ → ℝ}
    (h : ∀ j < b.count, q j = p j) : b.gain u q = b.gain u p := by
  have ht : tail b.count q = tail b.count p := by
    ext i
    exact sum_congr rfl fun j hj => h j (mem_Ico.mp hj).2
  rw [gain, gain, partialResponse, partialResponse, ht]

theorem combineGain_congr (u : b.Controls) {q p : ℕ → ℝ}
    (h : ∀ j < b.count, q j = p j) (r : ℝ) (c : Fin b.count → ℝ)
    (G : Fin b.count → E →L[ℝ] ℝ) : b.combineGain u q r c G = b.combineGain u p r c G := by
  unfold combineGain
  rw [b.gain_congr u h]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [h i i.isLt])

/-- Variables at a node, in a fixed order independent of the chosen last
nonzero stopping time. -/
abbrev Params := b.Controls × (Fin b.count → ℝ) ×
  (ℝ × (Fin b.count → ℝ)) × (Fin b.count → E →L[ℝ] ℝ)

/-- `assemble` is given by `b.combineGain x.1 (extendLaw x.2.1) x.2.2.1.1 x.2.2.1.2 x.2.2.2`. -/
def assemble (x : b.Params) :=
  b.combineGain x.1 (extendLaw x.2.1) x.2.2.1.1 x.2.2.1.2 x.2.2.2

theorem interval_continuous (i : ℕ) : Continuous fun u : b.Controls => b.response u i := by
  unfold response rate
  exact continuous_finsetSum _ fun j _ => (b.gates j).gain_continuous.comp (continuous_apply j)

theorem assemble_continuous : Continuous b.assemble := by
  have hq : Continuous fun x : b.Params => extendLaw x.2.1 :=
    (extendLaw_continuous _).comp (by fun_prop)
  have ht (i : ℕ) : Continuous fun x : b.Params => tail b.count (extendLaw x.2.1) i := by
    unfold tail
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp hq
  have hg : Continuous fun x : b.Params => b.gain x.1 (extendLaw x.2.1) := by
    unfold gain partialResponse StopFilter.response
    exact continuous_finsetSum _ fun i _ =>
      (ht i).sqrt.smul ((b.interval_continuous i).comp continuous_fst)
  unfold assemble combineGain
  fun_prop

theorem design_image (child : Fin b.count → Layout E) :
    {G | Design (.node b child) G} =
      b.assemble '' (Set.univ ×ˢ lottery (Fin b.count) ×ˢ budget (Fin b.count) ×ˢ
        {G | ∀ i, Design (child i) (G i)}) := by
  ext G
  constructor
  · intro h
    change Design _ _ at h
    cases h with
    | @node _ _ u q hq r c hw H hn =>
      refine ⟨⟨u, fun i => q i, (r, c), H⟩, ⟨Set.mem_univ _, restrict_lottery hq, hw, hn⟩,
        b.combineGain_congr u ?_ r c H⟩
      intro j hj
      simp only [extendLaw, dite_eq_left hj]
  · rintro ⟨⟨u, p, ⟨r, c⟩, H⟩, ⟨_, hp, hw, hn⟩, rfl⟩
    exact Design.node u (extendLaw_isLaw hp) r c hw hn

end Block

theorem Design.compact (T : Layout E) : IsCompact {G | Design T G} := by
  induction T with
  | done =>
    have he : {G | Design (.done : Layout E) G} = {0} := by
      ext G
      change Design _ _ ↔ G = 0
      constructor
      · intro h; cases h; rfl
      · rintro rfl; exact .done
    rw [he]
    exact isCompact_singleton
  | node b child ih =>
    rw [b.design_image]
    let : CompactSpace b.Controls := b.controls_compact
    exact (isCompact_univ.prod ((lottery_compact _).prod ((budget_compact _).prod
      (isCompact_pi_infinite (s := fun i => {G | Design (child i) G}) ih)))).image
        b.assemble_continuous

theorem Layout.supports (T : Layout E) : Supports {G | Design T G} T.value :=
  ⟨Design.compact T, fun _ h => Design.bound h, Design.support T⟩

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
