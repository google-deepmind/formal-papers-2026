/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Target
public import Papers.pisot.Pisot.CycleComparisonNorm

import Papers.pisot.Pisot.NativeHistoryRank
import Papers.pisot.Pisot.FinalSpectralNative

public section

/-!
# Reduction of the Pisot conjecture for alphabets with at least two letters
  to closed-chain comparison

The outstanding algebraic input is a uniform bound on the coefficient norms
of the actual substituted chains. The output concerns the subshift and the
tiling flow of the original substitution, including uniqueness of both measures.
-/

noncomputable section
open MeasureTheory TopologicalSpace
namespace Papers.pisot.Pisot.Native

theorem native_purePoint_of_cycle_comparison {alphabetCard : ℕ} [AlphabetSize alphabetCard]
    [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β)
    (hl : IsPerronLength σ β ℓ) (hcompare : CycleNormComparison σ) :
    SymbolicPurePoint σ ∧ TilingPurePoint σ ℓ := by
  obtain ⟨d⟩ := exists_native_torus_lift σ β ℓ hp hP hl
  let : MeasurableSpace d.historyGroup := borel _
  let : BorelSpace d.historyGroup := ⟨rfl⟩
  obtain ⟨o⟩ := NativeHistory.nonempty hp hl (zero_lt_one.trans hP.2.1).ne'
  exact d.purePoint_of_ae_singleton_historyFactor hp hP hl o (d.ae_unique_history hP hcompare o)

theorem native_nontrivial_pisot_of_cycle_comparison
    (hcompare : ∀ {alphabetCard : ℕ} [AlphabetSize alphabetCard] [Nat.AtLeastTwo
        alphabetCard] (σ : Substitution) (β : ℝ),
      IsPrimitive σ → IsIrreduciblePisot σ β → CycleNormComparison σ) :
          NativeNontrivialPisotConjecture := by
  intro alphabetCard hAlphabet hTwo σ β hp hP
  obtain ⟨ℓ, hl⟩ := exists_native_perron_length σ β hp hP
  have hc := hcompare σ β hp hP
  exact ⟨(native_purePoint_of_cycle_comparison σ β ℓ hp hP hl hc).1, ⟨ℓ, hl⟩,
    fun ℓ' hl' => (native_purePoint_of_cycle_comparison σ β ℓ' hp hP hl' hc).2⟩

/-- Algebraic input for every alphabet size: after clearing a nonzero Laurent
denominator, each closed chain lies in the span of finitely many iterates of
any specified nonzero closed chain. -/
theorem native_nontrivial_pisot_of_cleared_orbit_relations
    (hspan : ∀ {alphabetCard : ℕ} [AlphabetSize alphabetCard] [Nat.AtLeastTwo alphabetCard]
        (σ : Substitution) (β : ℝ),
      IsPrimitive σ → IsIrreduciblePisot σ β →
      ∀ C D : Chain, C ≠ 0 → boundary C = 0 → boundary D = 0 →
        ∃ (m : ℕ) (a : Laurent) (u : Fin m → Laurent), a ≠ 0 ∧
          ∀ i, a * D i = ∑ k, u k * ((edgeSubstitution σ)^[k.val] C) i) :
    NativeNontrivialPisotConjecture := by
  apply native_nontrivial_pisot_of_cycle_comparison
  intro alphabetCard hAlphabet hTwo σ β hp hP C D hne hC hD
  obtain ⟨ℓ, hl⟩ := exists_native_perron_length σ β hp hP
  obtain ⟨_, a, u, ha, he⟩ := hspan σ β hp hP C D hne hC hD
  exact cycle_comparison_of_cleared_iterates σ β ℓ hP hl C D a u ha he

end Papers.pisot.Pisot.Native
