/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.SpectralDiscrepancy
public import Papers.pisot.Pisot.SpectralMinimal
public import Papers.pisot.Pisot.SpectralCoboundary
public import Papers.pisot.Pisot.SpectralSuspension

public section

/-! # Native roof cohomology and suspension conjugacy

Uniform discrepancy controls the forward sums of the centered letter
observable. On the nonempty primitive legal subshift every forward orbit is
dense, so Gottschalk–Hedlund gives a continuous transfer. The shift of tile
offset by this transfer conjugates the native flow to a constant-roof flow.
-/

noncomputable section
open scoped BigOperators Matrix

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

theorem physicalHeight_population_block (q : Letter → ℝ) (x : ℤ → Letter) (k : ℤ) (n : ℕ) :
    physicalHeight q (population (block x k n)) = ∑ j ∈ Finset.range n, q (x (k + (j : ℤ))) := by
  induction n with
  | zero => simp [block, population]
  | succ n ih =>
    have h : block x k (n+1) = block x k n ++ [x (k + (n : ℤ))] := by
      simp [block, List.range_succ]
    rw [h, population_append, map_add, ih, Finset.sum_range_succ]
    simp [population]

/-- One positive normalized right Perron vector supplies the mean for every
letter observable. Each centered observable is a continuous coboundary on
the actual legal subshift. -/
theorem native_pisot_roof_coboundary (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) :
    ∃ f : Letter → ℝ, (∀ i, 0 < f i) ∧ (∑ i, f i) = 1 ∧
      ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f ∧
      ∀ ℓ : Letter → ℝ, ∃ g : Subshift σ → ℝ, Continuous g ∧
        ∀ x, g (shift σ x) - g x = roof ℓ x - ℓ ⬝ᵥ f := by
  obtain ⟨f, hpos, hsum, hf, hdisc⟩ := native_pisot_legal_block_discrepancy σ β hprim hP
  refine ⟨f, hpos, hsum, hf, fun ℓ ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := (hdisc ℓ).2
  apply continuous_coboundary_of_bounded_sums (shift σ) (continuous_shiftBy σ 1)
    (shift_denseRange_of_primitive σ hprim) (fun x ↦ roof ℓ x - ℓ ⬝ᵥ f)
    ((continuous_roof ℓ).sub continuous_const)
  refine ⟨K, fun x n ↦ ?_⟩
  simpa [physicalHeight_population_block, centeredLetterRow, shift_iterate_eq_shiftBy_nat,
    roof, shiftBy] using hK x 0 n

/-- For every native Perron length the roof mean is positive and the
conjugacy adds the continuous transfer to the offset. It intertwines every
real translation on the two native quotients. -/
theorem native_perron_suspension_conjugacy (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ) :
    ∃ f : Letter → ℝ, (∀ i, 0 < f i) ∧ (∑ i, f i) = 1 ∧
      ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f ∧ 0 < ℓ ⬝ᵥ f ∧
      ∃ g : Subshift σ → ℝ, Continuous g ∧ (∀ x, g (shift σ x) - g x = roof ℓ x - ℓ ⬝ᵥ f) ∧
      ∃ e : Suspension σ ℓ ≃ₜ Suspension σ (fun _ ↦ ℓ ⬝ᵥ f),
        (∀ x s, e (Quot.mk (roofRelation σ ℓ) (x, s)) =
          Quot.mk (roofRelation σ (fun _ ↦ ℓ ⬝ᵥ f)) (x, s + g x)) ∧
        ∀ t z, e (translate σ ℓ t z) = translate σ (fun _ ↦ ℓ ⬝ᵥ f) t (e z) := by
  obtain ⟨f, hpos, hsum, hf, hG⟩ := native_pisot_roof_coboundary σ β hprim hP
  obtain ⟨g, hg, he⟩ := hG ℓ
  exact ⟨f, hpos, hsum, hf, Finset.sum_pos (fun i _ ↦ mul_pos (hℓ.1 i) (hpos i))
    Finset.univ_nonempty, g, hg, he, constantRoofSuspensionHomeomorph σ ℓ _ g hg he,
    fun _ _ ↦ rfl, constantRoofSuspensionHomeomorph_translate σ ℓ _ g hg he⟩


end Papers.pisot.Pisot.Native
