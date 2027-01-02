/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2612_50207.WeightedTraceBounds
public import Papers.arxiv_2612_50207.SphericalPriorSupercriticalGap
import Mathlib.Tactic

/-! # Measurable events controlling both reduced inverse traces -/
@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory Metric
open scoped Matrix.Norms.L2Operator
local notation "I[" p "," q "]" => Fin (p+1) ⊕ Fin (q+1)
local notation "A[" p "," q "]" => Matrix (I[p,q]) (I[p,q]) ℝ

/-- The posterior matrix formed from the analyzed rows with the original divisor. -/
noncomputable def posteriorTraceDataMatrix (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) : A[p,q] :=
  posteriorOracleMatrix (empiricalGram (fun i ↦ (d i).ofLp))
    (((p+1 : ℕ) : ℝ)/n) (((q+1 : ℕ) : ℝ)/n) ρ

theorem posteriorTraceDataMatrix_hermitian (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q) :
    (posteriorTraceDataMatrix n p q ρ d).IsHermitian :=
  posteriorOracleMatrix_isHermitian _ (empiricalGram_posSemidef _).isHermitian _ _ _

theorem continuous_posteriorTraceDataMatrix (n p q : ℕ) (ρ : ℝ) :
    Continuous (posteriorTraceDataMatrix n p q ρ) := by
  have hs : Continuous (fun d : SphericalSample n p q ↦ empiricalGram (fun i ↦ (d i).ofLp)) := by
    apply continuous_matrix
    intro a b
    change Continuous (fun d : SphericalSample n p q ↦ (n : ℝ)⁻¹ * ∑ i, d i a * d i b)
    fun_prop
  apply Continuous.comp (g := fun m : A[p,q] ↦ posteriorOracleMatrix m
    (((p+1 : ℕ) : ℝ)/n) (((q+1 : ℕ) : ℝ)/n) ρ) _ hs
  apply continuous_matrix
  rintro (i|i) (j|j)
  all_goals dsimp [posteriorOracleMatrix, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
  all_goals fun_prop

/-- The traces of the two diagonal blocks divided by n. -/
noncomputable def posteriorMarginalTracePair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (n : ℕ) (G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ × ℝ :=
  (G.toBlocks₁₁.trace / n, G.toBlocks₂₂.trace / n)

/-- A bad trace event expressed using a bounded matrix and a vector witness. This
description also covers arbitrary choices of eigenbasis at ties. -/
def posteriorTraceWitnessEvent (n p q : ℕ) (ρ C : ℝ) (t : ℝ × ℝ) (ε : ℝ) :
    Set (SphericalSample n p q) :=
  {d | ∃ (G : A[p,q]) (w : EuclideanSpace ℝ (I[p,q])), ‖G‖ ≤ C ∧ ‖w‖ ≤ 1 ∧
    G.IsHermitian ∧ G * posteriorTraceDataMatrix n p q ρ d = 1 - vecMulVec w.ofLp w.ofLp ∧
    ε ≤ dist (posteriorMarginalTracePair n G) t}

/-- Projection along the compact matrix and vector balls gives a closed bad event. -/
theorem isClosed_posteriorTraceWitnessEvent (n p q : ℕ) (ρ C : ℝ) (t : ℝ × ℝ) (ε : ℝ) :
    IsClosed (posteriorTraceWitnessEvent n p q ρ C t ε) := by
  let B := (closedBall (0 : A[p,q]) C) × (closedBall (0 : EuclideanSpace ℝ (I[p,q])) 1)
  let G := fun z : SphericalSample n p q × B ↦ z.2.1.val
  let w := fun z : SphericalSample n p q × B ↦ z.2.2.val
  have hG : Continuous G := continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
  have hw : Continuous w := continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
  let T : Set (SphericalSample n p q × B) := {z | (G z).IsHermitian ∧
    G z * posteriorTraceDataMatrix n p q ρ z.1 = 1 - vecMulVec (w z).ofLp (w z).ofLp ∧
    ε ≤ dist (posteriorMarginalTracePair n (G z)) t}
  have ht : IsClosed T := by
    simp only [T, Set.ofPred_and, Matrix.IsHermitian]
    apply IsClosed.inter (isClosed_eq (f := fun z ↦ (G z)ᴴ) (by fun_prop) hG)
    apply IsClosed.inter
    · apply isClosed_eq (hG.mul ((continuous_posteriorTraceDataMatrix n p q ρ).comp continuous_fst))
      apply continuous_matrix
      intro i j
      simp only [Matrix.sub_apply, vecMulVec_apply]
      exact continuous_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hw))
    · change IsClosed {z : SphericalSample n p q × B | ε ≤ dist (posteriorMarginalTracePair n (G z)) t}
      apply isClosed_le (continuous_const : Continuous (fun _ : SphericalSample n p q × B ↦ ε))
      apply Continuous.dist _ continuous_const
      change Continuous (fun z ↦ ((∑ i : Fin (p+1), G z (.inl i) (.inl i)) / (n : ℝ),
        (∑ i : Fin (q+1), G z (.inr i) (.inr i)) / (n : ℝ)))
      fun_prop
  have h := isClosedMap_fst_of_compactSpace T ht
  convert h using 1
  ext d
  constructor
  · rintro ⟨G', w', h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨(d, ⟨⟨G', by simpa using h₁⟩, ⟨w', by simpa using h₂⟩⟩), ⟨h₃,h₄,h₅⟩, rfl⟩
  · rintro ⟨⟨d',G',w'⟩, ⟨h₃,h₄,h₅⟩, rfl⟩
    exact ⟨G'.val, w'.val, by simpa only [mem_closedBall, dist_zero_right] using G'.property,
      by simpa only [mem_closedBall, dist_zero_right] using w'.property, h₃,h₄,h₅⟩

end Papers.arxiv_2612_50207
