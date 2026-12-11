module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/
public import Papers.arxiv_2610_02983.Spatial.ExhaustionPeriodicDensity
public import Papers.arxiv_2610_02983.Spatial.HeatFieldEnergies
/-! A common inner-domain estimate passes to every original weak periodic state. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem dirichletHeat_le_of_exhaustion (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (T : ℕ → Set (SpatialCoordinates d)) (hT : ∀ n, IsOpen (T n)) (hTS : ∀ n, T n ⊆ S)
    (hm : Monotone T) (hcover : S ⊆ ⋃ n, T n)
    (g : TimeGrid) (ρ : SpatialProfile (volume.restrict S))
    (ρn : ∀ n, SpatialProfile (volume.restrict (T n)))
    (hρ : ∀ n, ρ.value =ᵐ[volume.restrict (T n)] (ρn n).value)
    (w : TimeWeight) (hq : AEStronglyMeasurable w.q g.timeMeasure)
    (ε C : ℝ) (W : Set (SpatialCoordinates d)) (hW : MeasurableSet W)
    (hCE : ∀ n (p : (boundedDirichletOriginalForm (hT n) hd (hb.subset
        (hTS n))).model.PeriodicGraph g),
      dirichletHeatLeft (hT n) hd (hb.subset (hTS n)) g (ρn n) w p ≤
      C * dirichletHeatRight (hT n) hd (hb.subset (hTS n)) g (ρn n) w ε W hW p) :
    ∀ p, dirichletHeatLeft hS hd hb g ρ w p ≤ C*dirichletHeatRight hS hd hb g ρ w ε W hW p := by
  have hc := isClosed_le (continuous_dirichletHeatLeft hS hd hb g ρ w hq)
    ((continuous_dirichletHeatRight hS hd hb g ρ w hq ε W hW).const_mul C)
  have hdense := dirichletExhaustionApproximable_dense hS hd hb T hT hTS g hm hcover
  have hall : ∀ p ∈ dirichletExhaustionApproximable hS hd hb T hT hTS g,
      dirichletHeatLeft hS hd hb g ρ w p ≤ C*dirichletHeatRight hS hd hb g ρ w ε W hW p := by
    intro p hp
    obtain ⟨P,hP⟩ := hp
    have hL := (continuous_heatFieldsLeft g ρ w hq).continuousAt.tendsto.comp hP
    have hR := ((continuous_heatFieldsRight g ρ w hq ε W hW).const_mul C).continuousAt.tendsto.comp
        hP
    have hn (n : ℕ) :
        heatFieldsLeft g ρ w (subdomainHeatFields S (T n) g
          (dirichletHeatFields (hT n) hd (hb.subset (hTS n)) g (P n))) ≤
        C*heatFieldsRight g ρ w ε W hW (subdomainHeatFields S (T n) g
          (dirichletHeatFields (hT n) hd (hb.subset (hTS n)) g (P n))) := by
      let F := dirichletHeatFields (hT n) hd (hb.subset (hTS n)) g (P n)
      calc
        heatFieldsLeft g ρ w (subdomainHeatFields S (T n) g F)=heatFieldsLeft g (ρn n) w F :=
          heatFieldsLeft_subdomain (hT n).measurableSet (hTS n) g ρ (ρn n) (hρ n) w F
        _ ≤ C*heatFieldsRight g (ρn n) w ε W hW F := hCE n (P n)
        _ = C*heatFieldsRight g ρ w ε W hW (subdomainHeatFields S (T n) g F) :=
          congrArg (C*·)
            (heatFieldsRight_subdomain (hT n).measurableSet (hTS n) g ρ (ρn n)
              (hρ n) w ε W hW F).symm
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hn)
  intro p
  exact closure_minimal (fun x hx => hall x hx) hc (hdense p)

end Papers.arxiv_2610_02983
