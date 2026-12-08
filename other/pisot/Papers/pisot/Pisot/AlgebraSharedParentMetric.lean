/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraParentGrowth
public import Papers.pisot.Pisot.AlgebraPatchCloseness

public section

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Filter
open scoped Topology

/-- Collisions seen in the interior of a true parent tile are asymptotic
under every continuous metric observation of the inflated native rows. -/
theorem shared_parent_native_distance_tendsto {E : Type*} [PseudoMetricSpace E]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hβ : 1 < β)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ)
    (z w : Suspension σ ℓ) {a : ℝ} {i : Letter}
    (hz : nativeTileAt σ ℓ z a i) (hw : nativeTileAt σ ℓ w a i)
    (ha : a < 0) (he : 0 < a + ℓ i) (f : C(Suspension σ ℓ, E)) :
    Tendsto (fun n : ℕ ↦ dist (f ((nativeInflation σ β ℓ hσ hlen)^[n] z))
      (f ((nativeInflation σ β ℓ hσ hlen)^[n] w))) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hagree⟩ := shared_parent_gives_expanding_agreement σ β ℓ (by linarith)
    hσ hlen z w hz hw ha he
  have hlarge : Tendsto (fun n : ℕ ↦ δ*β^n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hδ (tendsto_pow_atTop_atTop_of_one_lt hβ)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨R,_,hR⟩ := uniform_closeness_of_agreeOnStarts σ ℓ hlen.1 f hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlarge.eventually (eventually_ge_atTop R))
  refine ⟨N,fun n hn ↦ ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  apply hR
  intro j s hs
  apply hagree n j s
  exact hs.trans (by simpa [mul_comm] using hN n hn)

end Papers.pisot.Pisot.Native
