/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Target

public section

/-! # Cohomologous roofs on the native suspension -/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- A continuous transfer to a constant roof gives a homeomorphism by adding the
transfer to the offset. The inverse subtracts the same transfer. -/
@[expose] def constantRoofSuspensionHomeomorph (σ : Substitution) (ℓ : Letter → ℝ) (c : ℝ)
    (g : Subshift σ → ℝ) (hg : Continuous g)
    (hcohom : ∀ x, g (shift σ x) - g x = roof ℓ x - c) :
    Suspension σ ℓ ≃ₜ Suspension σ (fun _ ↦ c) where
  toFun := Quot.lift (fun p : Subshift σ × ℝ ↦
    Quot.mk (roofRelation σ (fun _ ↦ c)) (p.1, p.2 + g p.1)) (by
      intro p q h
      apply Quot.sound
      refine ⟨h.1, ?_⟩
      change q.2 + g q.1 = p.2 + g p.1 - c
      rw [h.1, h.2]
      linarith only [hcohom p.1])
  invFun := Quot.lift (fun p : Subshift σ × ℝ ↦
    Quot.mk (roofRelation σ ℓ) (p.1, p.2 - g p.1)) (by
      intro p q h
      apply Quot.sound
      refine ⟨h.1, ?_⟩
      change q.2 - g q.1 = p.2 - g p.1 - roof ℓ p.1
      rw [h.1, h.2]
      change p.2 - c - g (shift σ p.1) = p.2 - g p.1 - roof ℓ p.1
      linarith only [hcohom p.1])
  left_inv z := Quot.inductionOn z fun p ↦ by
    change Quot.mk (roofRelation σ ℓ) (p.1, p.2 + g p.1 - g p.1) =
      Quot.mk (roofRelation σ ℓ) p
    rw [add_sub_cancel_right, Prod.eta]
  right_inv z := Quot.inductionOn z fun p ↦ by
    change Quot.mk (roofRelation σ (fun _ ↦ c)) (p.1, p.2 - g p.1 + g p.1) =
      Quot.mk (roofRelation σ (fun _ ↦ c)) p
    rw [sub_add_cancel, Prod.eta]
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    have hq : Continuous (Quot.mk (roofRelation σ (fun _ ↦ c)) :
        Subshift σ × ℝ → Suspension σ (fun _ ↦ c)) := continuous_coinduced_rng
    exact hq.comp (continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst)))
  continuous_invFun := by
    apply continuous_coinduced_dom.mpr
    have hq : Continuous (Quot.mk (roofRelation σ ℓ) :
        Subshift σ × ℝ → Suspension σ ℓ) := continuous_coinduced_rng
    exact hq.comp (continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst)))

theorem constantRoofSuspensionHomeomorph_translate (σ : Substitution) (ℓ : Letter → ℝ)
    (c : ℝ) (g : Subshift σ → ℝ) (hg : Continuous g)
    (hcohom : ∀ x, g (shift σ x) - g x = roof ℓ x - c)
    (t : ℝ) (z : Suspension σ ℓ) :
    constantRoofSuspensionHomeomorph σ ℓ c g hg hcohom (translate σ ℓ t z) =
      translate σ (fun _ ↦ c) t (constantRoofSuspensionHomeomorph σ ℓ c g hg hcohom z) := by
  refine Quot.inductionOn z fun p ↦ ?_
  change Quot.mk (roofRelation σ (fun _ ↦ c)) (p.1, (p.2 + t) + g p.1) =
    Quot.mk (roofRelation σ (fun _ ↦ c)) (p.1, (p.2 + g p.1) + t)
  rw [add_right_comm p.2 t (g p.1)]

theorem exists_constantRoofSuspension_conjugacy (σ : Substitution) (ℓ : Letter → ℝ) (c : ℝ)
    (g : Subshift σ → ℝ) (hg : Continuous g)
    (hcohom : ∀ x, g (shift σ x) - g x = roof ℓ x - c) :
    ∃ e : Suspension σ ℓ ≃ₜ Suspension σ (fun _ ↦ c),
      ∀ (t : ℝ) (z : Suspension σ ℓ),
        e (translate σ ℓ t z) = translate σ (fun _ ↦ c) t (e z) :=
  ⟨constantRoofSuspensionHomeomorph σ ℓ c g hg hcohom,
    constantRoofSuspensionHomeomorph_translate σ ℓ c g hg hcohom⟩


end Papers.pisot.Pisot.Native
