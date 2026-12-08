/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.FiniteCycleComparison

public section

noncomputable section
open scoped BigOperators Matrix
namespace Papers.pisot.Pisot.FiniteCycleComparison

/-- Embed a nonzero row and its relations into the fraction field. -/
theorem fraction_row_span {I T R F : Type*} [Fintype I] [Fintype T]
    [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (b : I → R) (hb : ∃ i, b i ≠ 0) (x : T → I → R) (z : I → R)
    (hx : ∀ t, (∑ i, b i * x t i) = 0) (hz : (∑ i, b i * z i) = 0)
    (hsize : Fintype.card T + 1 = Fintype.card I)
    (hfree : LinearIndependent F (fun t i ↦ algebraMap R F (x t i))) :
    (fun i ↦ algebraMap R F (z i)) ∈ Submodule.span F
      (Set.range fun t i ↦ algebraMap R F (x t i)) := by
  classical
  let a := algebraMap R F
  let L : (I → F) →ₗ[F] F := dotProductBilin F F (fun i ↦ a (b i))
  have hn : L ≠ 0 := by
    obtain ⟨i,hi⟩ := hb
    intro he
    have h := LinearMap.congr_fun he (Pi.single i 1)
    change (fun j ↦ a (b j)) ⬝ᵥ Pi.single i 1 = 0 at h
    rw [dotProduct_single, mul_one] at h
    exact hi ((IsFractionRing.injective R F) (h.trans (map_zero a).symm))
  have hmap (v : I → R) (hv : (∑ i, b i * v i) = 0) : L (fun i ↦ a (v i)) = 0 := by
    change ∑ i, a (b i) * a (v i) = 0
    simpa only [map_sum, map_mul, map_zero] using congrArg a hv
  exact mem_span_of_closed_independent L hn _ (fun t ↦ hmap _ (hx t)) hfree hsize _ (hmap z hz)

end Papers.pisot.Pisot.FiniteCycleComparison
