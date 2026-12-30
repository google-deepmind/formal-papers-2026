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

public import Papers.quantum_learning_and_measurement.ResetBridgeDesignBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset
open scoped Matrix

noncomputable section
namespace QuantumLearning.Reset.Reuse.Design

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {B : Matrix ι ι ℝ} {x y H : ι → ℝ} {v : κ → ι → ℝ}

/-- `Separating` is given by `∀ H : ι → ℝ, (∀ x ∈ S, x ⬝ᵥ H = 0) → H = 0`. -/
def Separating (S : Set (ι → ℝ)) : Prop :=
  ∀ H : ι → ℝ, (∀ x ∈ S, x ⬝ᵥ H = 0) → H = 0

omit [DecidableEq ι] in
theorem Separating.span {S : Set (ι → ℝ)} (hS : Separating S) :
    Submodule.span ℝ S = ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let b := Pi.basisFun ℝ ι
  let H := fun i => f (b i)
  have hf' (y : ι → ℝ) : y ⬝ᵥ H = f y := by
    have hy := congrArg f (b.sum_repr y)
    simpa [dotProduct, H, b] using hy
  have hH : H = 0 := by
    apply hS
    intro x hx
    rw [hf']
    exact hker (Submodule.subset_span hx)
  apply hf
  apply LinearMap.ext
  intro y
  rw [← hf', hH, dotProduct_zero]
  rfl

omit [DecidableEq ι] in
theorem Separating.basis {S : Set (ι → ℝ)} (hS : Separating S) :
    ∃ b : Module.Basis ι ℝ (ι → ℝ), ∀ i, b i ∈ S := by
  classical
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℝ S
  have hb : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : s → ι → ℝ)) := by
    rw [Subtype.range_coe_subtype]
    change ⊤ ≤ Submodule.span ℝ s
    rw [hspan, hS.span]
  let b := Module.Basis.mk hli hb
  refine ⟨b.reindex (b.indexEquiv (Pi.basisFun ℝ ι)), fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  simp only [b, Module.Basis.mk_apply]
  apply hs
  exact Subtype.prop _

theorem seed [Nonempty ι] {S : Set (ι → ℝ)} (hS : Separating S)
    (hr : Fintype.card ι ≤ Fintype.card κ) :
    ∃ v : κ → ι → ℝ, (∀ i, v i ∈ S) ∧ 0 < (information v).det := by
  obtain ⟨b, hb⟩ := hS.basis
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hr
  let u := Function.invFun f
  let v := fun j => b (u j)
  refine ⟨v, fun j => hb _, Matrix.PosDef.det_pos ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simpa using (symm v).apply i j
  intro H hH
  have hne : ∃ j, v j ⬝ᵥ H ≠ 0 := by
    by_contra! h
    apply hH
    have ha (x : ι → ℝ) : x ⬝ᵥ H = 0 := by
      have hi (i : ι) : b i ⬝ᵥ H = 0 := by
        simpa only [v, u, Function.leftInverse_invFun f.injective i] using h (f i)
      rw [← b.sum_repr x, sum_dotProduct]
      simp only [smul_dotProduct, hi, smul_zero, sum_const_zero]
    ext i
    simpa using ha (Pi.single i 1)
  obtain ⟨j, hj⟩ := hne
  rw [star_trivial, energy]
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, sq_pos_of_ne_zero hj⟩

end QuantumLearning.Reset.Reuse.Design

end

end Papers.quantum_learning_and_measurement
