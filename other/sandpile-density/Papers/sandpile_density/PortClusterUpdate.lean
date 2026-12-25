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

public import Papers.sandpile_density.PortClusterModel

/-!
# Resampling one Bernoulli bond

Forcing a bond to a fixed state makes a measurable event depend only on
the other bonds. Independence then gives the joint probability of the
original event and the prescribed state, including when that state has
probability zero.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open MeasureTheory ProbabilityTheory

variable {d : ℕ} {p : ℝ}

theorem measurable_update (e : Bond d) (b : Bool) :
    Measurable (fun ω : Config d => Function.update ω e b) :=
  measurable_update_left

private abbrev coordField (i : Bond d) : MeasurableSpace (Config d) :=
  MeasurableSpace.comap (fun ω : Config d => ω i) inferInstance

private theorem update_measurable_off (e : Bond d) (b : Bool)
    [m : MeasurableSpace (Config d)] (hm : ∀ i, i ≠ e → coordField i ≤ m) :
    Measurable[m, MeasurableSpace.pi] (fun ω : Config d => Function.update ω e b) := by
  refine (measurable_pi_iff (X := fun _ : Bond d => Bool)).mpr fun i => ?_
  by_cases hi : i = e
  · subst i
    simp only [Function.update_self]
    exact measurable_const
  · simp only [Function.update_of_ne hi]
    exact (comap_measurable (fun ω : Config d => ω i)).mono (hm i hi) le_rfl

private theorem update_prob_bool (hp : 0 ≤ p) (hp1 : p ≤ 1) (e : Bond d) (b : Bool)
    (S : Set (Config d)) (hS : MeasurableSet S) :
    (bernoulliPercolation d p).real (S ∩ {ω | ω e = b}) =
      (if b then p else 1 - p) *
        (bernoulliPercolation d p).real {ω | Function.update ω e b ∈ S} := by
  let μ := bernoulliPercolation d p
  let E : Set (Config d) := {ω | ω e = b}
  let T : Set (Config d) := {ω | Function.update ω e b ∈ S}
  have hi : iIndep coordField μ :=
    iIndepFun_infinitePi (P := fun _ : Bond d => bernBool p)
      (X := fun _ x => x) (fun _ => measurable_id)
  have he : Indep (coordField e) (⨆ i ∈ ({e} : Set (Bond d))ᶜ, coordField i) μ := by
    have h := indep_iSup_of_disjoint
      (m := coordField (d := d)) (fun i => (measurable_pi_apply i).comap_le)
      hi (disjoint_compl_right (a := ({e} : Set (Bond d))))
    rwa [iSup_singleton] at h
  have hE : MeasurableSet[coordField e] E :=
    (comap_measurable (fun ω : Config d => ω e)) (measurableSet_singleton b)
  have hT : MeasurableSet[⨆ i ∈ ({e} : Set (Bond d))ᶜ, coordField i] T :=
    update_measurable_off e b (m := ⨆ i ∈ ({e} : Set (Bond d))ᶜ, coordField i)
      (fun i hi => le_iSup₂_of_le i (show i ∈ ({e} : Set (Bond d))ᶜ from hi) le_rfl) hS
  have hET : S ∩ E = E ∩ T := by
    ext ω
    by_cases h : ω e = b
    · subst b
      simp [E, T]
    · simp [E, h]
  have hprob : μ E = ENNReal.ofReal (if b then p else 1 - p) := by
    simpa [μ, E] using (bernoulliPercolation_law (d := d) hp hp1).cyl {e} (fun _ => b)
  have hn : 0 ≤ (if b then p else 1 - p) := by
    split
    · exact hp
    · exact sub_nonneg.mpr hp1
  change μ.real (S ∩ E) = _ * μ.real T
  rw [measureReal_def, hET, (Indep_iff _ _ _).mp he E T hE hT, hprob,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hn, measureReal_def]

/-- Joint probability of a measurable event and an open bond. -/
theorem update_prob (hp : 0 ≤ p) (hp1 : p ≤ 1) (e : Bond d)
    (S : Set (Config d)) (hS : MeasurableSet S) :
    (bernoulliPercolation d p).real (S ∩ {ω | ω e = true}) =
      p * (bernoulliPercolation d p).real {ω | Function.update ω e true ∈ S} :=
  update_prob_bool hp hp1 e true S hS

/-- Joint probability of a measurable event and a closed bond. -/
theorem update_prob_false (hp : 0 ≤ p) (hp1 : p ≤ 1) (e : Bond d)
    (S : Set (Config d)) (hS : MeasurableSet S) :
    (bernoulliPercolation d p).real (S ∩ {ω | ω e = false}) =
      (1 - p) * (bernoulliPercolation d p).real {ω | Function.update ω e false ∈ S} :=
  update_prob_bool hp hp1 e false S hS

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
