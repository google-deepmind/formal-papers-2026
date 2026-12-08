/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Target

public section

/-! # Topology of the native legal subshift and its suspension -/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open MeasureTheory

theorem block_congr (x y : ℤ → Letter) (k : ℤ) (n : ℕ)
    (h : ∀ j : Fin n, x (k + (j : ℕ)) = y (k + (j : ℕ))) : block x k n = block y k n := by
  unfold block
  apply List.map_congr_left
  intro j hj
  change j ∈ (List.range n).flatMap (fun a : ℕ => [(a : ℤ)]) at hj
  obtain ⟨r, hr, hj⟩ := List.mem_flatMap.mp hj
  rw [List.mem_singleton.mp hj]
  exact h ⟨r, List.mem_range.mp hr⟩

theorem nativeSubshift_isClosed (σ : Substitution) :
    IsClosed {x : ℤ → Letter | ∀ k n, LegalWord σ (block x k n)} := by
  classical
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change ¬ ∀ k n, LegalWord σ (block x k n) at hx
  push Not at hx
  obtain ⟨k, n, hx⟩ := hx
  let U : Set (ℤ → Letter) := {y | ∀ j : Fin n, y (k + (j : ℕ)) = x (k + (j : ℕ))}
  refine ⟨U, ?_, ?_, by intro j; rfl⟩
  · intro y hy hlegal
    exact hx (by rw [← block_congr y x k n hy]; exact hlegal k n)
  · change IsOpen {y : ℤ → Letter | ∀ j : Fin n, y (k + (j : ℕ)) = x (k + (j : ℕ))}
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    let ev : (ℤ → Letter) → Letter := fun y => y (k + (j : ℕ))
    have hev : Continuous ev := continuous_apply _
    have ho : IsOpen ({x (k + (j : ℕ))} : Set Letter) := isOpen_discrete _
    exact ho.preimage hev

instance nativeSubshift_compact (σ : Substitution) : CompactSpace (Subshift σ) :=
  isCompact_iff_compactSpace.mp (nativeSubshift_isClosed σ).isCompact

theorem continuous_shiftBy (σ : Substitution) (k : ℤ) : Continuous (shiftBy σ k) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact (continuous_apply (k + j)).comp continuous_subtype_val

/-- The integer shift as a homeomorphism of the legal two-sided subshift. -/
@[expose] def shiftHomeomorph (σ : Substitution) (k : ℤ) : Subshift σ ≃ₜ Subshift σ where
  toFun := shiftBy σ k
  invFun := shiftBy σ (-k)
  left_inv x := by simp [← shiftBy_add]
  right_inv x := by simp [← shiftBy_add]
  continuous_toFun := continuous_shiftBy σ k
  continuous_invFun := continuous_shiftBy σ (-k)

theorem continuous_roof {σ : Substitution} (ℓ : Letter → ℝ) : Continuous (roof (σ := σ) ℓ) :=
  continuous_of_discreteTopology.comp ((continuous_apply (0 : ℤ)).comp continuous_subtype_val)

theorem continuous_translate (σ : Substitution) (ℓ : Letter → ℝ) (t : ℝ) :
    Continuous (translate σ ℓ t) := by
  apply continuous_coinduced_dom.mpr
  have hq : Continuous (Quot.mk (roofRelation σ ℓ) : Subshift σ × ℝ → Suspension σ ℓ) :=
    continuous_coinduced_rng
  exact hq.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))

instance suspensionBorelSpace (σ : Substitution) (ℓ : Letter → ℝ) :
    BorelSpace (Suspension σ ℓ) := ⟨rfl⟩

theorem measurable_translate (σ : Substitution) (ℓ : Letter → ℝ) (t : ℝ) :
    Measurable (translate σ ℓ t) := (continuous_translate σ ℓ t).measurable

end Papers.pisot.Pisot.Native
