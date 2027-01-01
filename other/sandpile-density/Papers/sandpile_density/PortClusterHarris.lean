module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortClusterUpdate

/-!
# Disjoint detours under Bernoulli bond percolation

An increasing event can depend on infinitely many bonds. To bound its
intersection with the event that every detour fails, open the bonds of
one detour at a time. Earlier failures are unaffected because the detours
are edge-disjoint.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open MeasureTheory

variable {d : ℕ} {p : ℝ}

private def openDetour (F : Finset (Bond d)) : Set (Config d) :=
  {ω | ∀ e ∈ F, ω e = true}

private lemma measurableSet_openDetour (F : Finset (Bond d)) :
    MeasurableSet (openDetour F) :=
  measurableSet_cyl F (fun _ => true)

/-- The event only needs to be increasing in the coordinates of the detour. -/
private theorem openDetour_lower (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Bond d)) (B : Set (Config d)) (hB : MeasurableSet B)
    (hup : ∀ e ∈ F, ∀ ω ∈ B, Function.update ω e true ∈ B) :
    p ^ F.card * (bernoulliPercolation d p).real B ≤
      (bernoulliPercolation d p).real (B ∩ openDetour F) := by
  induction F using Finset.induction_on with
  | empty => simp [openDetour]
  | @insert e F he ih =>
    have hsub : B ∩ openDetour F ⊆
        {ω | Function.update ω e true ∈ B ∩ openDetour F} := by
      rintro ω ⟨hb, hF⟩
      refine ⟨hup e (Finset.mem_insert_self _ _) ω hb, ?_⟩
      intro f hf
      have hne : f ≠ e := fun h => he (h ▸ hf)
      rw [Function.update_of_ne hne]
      exact hF f hf
    have hsplit : B ∩ openDetour (insert e F) =
        (B ∩ openDetour F) ∩ {ω | ω e = true} := by
      ext ω
      simp only [openDetour, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert]
      tauto
    rw [hsplit, update_prob hp hp1 e _ (hB.inter (measurableSet_openDetour F)),
      Finset.card_insert_of_notMem he, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((ih (fun f hf => hup f (Finset.mem_insert_of_mem hf))).trans
        (measureReal_mono hsub)) hp

/-- Harris's bound for a finite family of edge-disjoint detours and
an arbitrary measurable increasing event on the full product space. -/
theorem disjoint_detour_bound {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {I : Type} [Fintype I] (D : I → Finset (Bond d))
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (A : Set (Config d)) (hA : MeasurableSet A) (hmono : IsUpperSet A) :
    (bernoulliPercolation d p).real (A ∩ {ω | ∀ i, ¬∀ e ∈ D i, ω e = true}) ≤
      (∏ i, (1 - p ^ (D i).card)) * (bernoulliPercolation d p).real A := by
  classical
  let μ := bernoulliPercolation d p
  let B (T : Finset I) := A ∩ {ω | ∀ i ∈ T, ω ∉ openDetour (D i)}
  have hbound (T : Finset I) : MeasurableSet (B T) ∧
      μ.real (B T) ≤ (∏ i ∈ T, (1 - p ^ (D i).card)) * μ.real A := by
    induction T using Finset.induction_on with
    | empty => simpa [B] using hA
    | @insert i T hi ih =>
      have hup : ∀ e ∈ D i, ∀ ω ∈ B T, Function.update ω e true ∈ B T := by
        rintro e he ω ⟨hω, hT⟩
        have hle : ω ≤ Function.update ω e true := by
          intro f
          by_cases h : f = e
          · subst f
            simp
          · rw [Function.update_of_ne h]
        refine ⟨hmono hle hω, ?_⟩
        intro j hj hall
        apply hT j hj
        intro f hf
        have hne : f ≠ e := by
          rintro rfl
          exact Finset.disjoint_left.mp (hD (fun h => hi (h ▸ hj) : i ≠ j)) he hf
        simpa only [Function.update_of_ne hne] using hall f hf
      have hsplit : B (insert i T) = B T \ openDetour (D i) := by
        ext ω
        simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert,
          Set.mem_sdiff]
        tauto
      rw [hsplit, Finset.prod_insert hi, mul_assoc]
      have hmeas := measurableSet_openDetour (D i)
      refine ⟨ih.1.diff hmeas, ?_⟩
      have hnn : 0 ≤ 1 - p ^ (D i).card :=
        sub_nonneg.mpr (pow_le_one₀ hp hp1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.2 hnn)
      have hopen : p ^ (D i).card * μ.real (B T) ≤ μ.real (B T ∩ openDetour (D i)) :=
        openDetour_lower hp hp1 (D i) (B T) ih.1 hup
      have hsum := measureReal_inter_add_sdiff (μ := μ) (s := B T) hmeas
      linarith
  simpa only [B, μ, Finset.mem_univ, forall_true_left, openDetour, Set.mem_ofPred_eq] using
    (hbound Finset.univ).2

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
