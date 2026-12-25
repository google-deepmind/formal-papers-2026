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
public import Papers.sandpile_density.PortShellBonds

/-!
# Comparing the two lattice descriptions

A lower endpoint and a positive coordinate direction label each unordered
lattice bond exactly once. Reindexing the Bernoulli product by this bijection
preserves the law, the open cluster, and the degree at the origin.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open MeasureTheory ProbabilityTheory Sandpile.Density
open scoped NNReal

variable {d : ℕ}

theorem neighbor_positive (e : Bond d) :
    Shell.neighbor (bondLo e) (bondHi e) := by
  refine ⟨e.2, ?_, ?_⟩
  · simp [bondLo, bondHi]
  · intro j hj
    simp [bondLo, bondHi, unitVec_ne hj]

/-- Forget the orientation used to name a bond by its lower endpoint. -/
def shellBond (e : Bond d) : Shell.Bond d :=
  ⟨s(bondLo e, bondHi e), _, _, rfl, neighbor_positive e⟩

theorem shellBond_step (x : Site d) (s : Step d) :
    (shellBond (stepBond x s)).val = s(x, stepSite x s) := by
  rcases stepBond_endpoints x s with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · change s(bondLo _, bondHi _) = _
    rw [hl, hh]
  · change s(bondLo _, bondHi _) = _
    rw [hl, hh, Sym2.eq_swap]

theorem shellBond_injective : Function.Injective (shellBond (d := d)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have he : s(x, x + unitVec i) = s(y, y + unitVec j) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with ⟨rfl, hi⟩ | ⟨hx, hy⟩
  · have hvec := add_left_cancel hi
    have hij : i = j := by
      by_contra hne
      have := congrFun hvec i
      simp [unitVec_ne hne] at this
    subst j
    rfl
  · have hx' := congrFun hx i
    have hy' := congrFun hy i
    by_cases hij : i = j
    · subst j
      simp at hx' hy'
      omega
    · simp [unitVec_ne hij] at hx' hy'
      omega

theorem step_of_neighbor {x y : Site d} (h : Shell.neighbor x y) :
    ∃ s : Step d, y = stepSite x s := by
  obtain ⟨i, hi, hrest⟩ := h
  refine ⟨(i, decide (x i < y i)), ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    by_cases hs : x i < y i
    · simp [stepSite, stepDelta, hs]
      omega
    · simp [stepSite, stepDelta, hs]
      omega
  · have he := hrest j hj
    by_cases hs : x i < y i <;> simp [stepSite, stepDelta, hs, unitVec_ne hj, he]

theorem shellBond_surjective : Function.Surjective (shellBond (d := d)) := by
  intro e
  obtain ⟨x, y, he, hxy⟩ := e.property
  obtain ⟨s, rfl⟩ := step_of_neighbor hxy
  exact ⟨stepBond x s, Subtype.ext ((shellBond_step x s).trans he.symm)⟩

/-- Each lattice bond has exactly one positive-direction label. -/
noncomputable def shellBondEquiv (d : ℕ) : Bond d ≃ Shell.Bond d :=
  Equiv.ofBijective shellBond ⟨shellBond_injective, shellBond_surjective⟩

/-- Read a configuration of unordered bonds in positive-direction coordinates. -/
noncomputable def readShell (d : ℕ) : (Shell.Bond d → Bool) ≃ᵐ Config d :=
  (MeasurableEquiv.piCongrLeft (fun _ => Bool) (shellBondEquiv d)).symm

@[simp] theorem readShell_apply (ω : Shell.Bond d → Bool) (e : Bond d) :
    readShell d ω e = ω (shellBond e) :=
  Equiv.piCongrLeft_symm_apply (fun _ => Bool) (shellBondEquiv d) ω e

theorem bernBool_eq (p : unitInterval) :
    bernBool (p : ℝ) = bernoulliMeasure true false p := by
  rw [bernBool, clampUnit_eq_self p.property.1 p.property.2, bernoulliMeasure_def]
  change ENNReal.ofReal ((unitInterval.toNNReal p : ℝ≥0) : ℝ) • Measure.dirac true +
    ENNReal.ofReal ((unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0) : ℝ) •
      Measure.dirac false = _
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  rfl

theorem readShell_preserving (d : ℕ) (p : unitInterval) :
    MeasurePreserving (readShell d) (Shell.iidBonds (Shell.Bond d) p)
      (bernoulliPercolation d p) := by
  refine MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ => Bool)
    (shellBondEquiv d)) ?_
  refine ⟨(MeasurableEquiv.piCongrLeft _ _).measurable, ?_⟩
  rw [bernoulliPercolation, bernBool_eq]
  exact Measure.infinitePi_map_piCongrLeft
    (fun _ : Shell.Bond d => bernoulliMeasure true false p) (shellBondEquiv d)

theorem readShell_adj (ω : Shell.Bond d → Bool) (x y : Site d) :
    OpenAdj (readShell d ω) x y ↔ Shell.linked Shell.opens ω Set.univ x y := by
  constructor
  · rintro ⟨s, rfl, ho⟩
    exact ⟨Set.mem_univ _, shellBond (stepBond x s), shellBond_step x s,
      (readShell_apply ω _).symm.trans ho⟩
  · rintro ⟨_, e, he, ho⟩
    obtain ⟨u, v, huv, hne⟩ := e.property
    have hn : Shell.neighbor x y := by
      rcases Sym2.eq_iff.mp (huv.symm.trans he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · obtain ⟨i, hi, hr⟩ := hne
        exact ⟨i, by omega, fun j hj => (hr j hj).symm⟩
    obtain ⟨s, rfl⟩ := step_of_neighbor hn
    have heq : shellBond (stepBond x s) = e := Subtype.ext ((shellBond_step x s).trans he.symm)
    exact ⟨s, rfl, by rw [readShell_apply, heq]; exact ho⟩

theorem readShell_infinite (d : ℕ) :
    readShell d ⁻¹' InfClusterEvent d =
      Shell.infiniteReach Shell.opens Set.univ (0 : Site d) := by
  ext ω
  change {z | Relation.ReflTransGen (OpenAdj (readShell d ω)) 0 z}.Infinite ↔
    {z | Relation.ReflTransGen (Shell.linked Shell.opens ω Set.univ) 0 z}.Infinite
  rw [show OpenAdj (readShell d ω) = Shell.linked Shell.opens ω Set.univ from
    funext fun x => funext fun y => propext (readShell_adj ω x y)]

theorem theta_eq_escape (d : ℕ) (p : unitInterval) :
    theta d p = Shell.escape p (0 : Site d) ∅ := by
  unfold theta thetaOf Shell.escape
  rw [Set.compl_empty, ← readShell_infinite, measureReal_def,
    (readShell_preserving d p).measure_preimage (measurableSet_infClusterEvent d).nullMeasurableSet]

/-- The open degree, counted directly among unordered bonds. -/
noncomputable def shellDegree (ω : Shell.Bond d → Bool) : ℝ :=
  ({e : Shell.Bond d | (0 : Site d) ∈ e.val ∧ ω e = true}.ncard : ℝ)

theorem readShell_degree (ω : Shell.Bond d → Bool) :
    degZeroR (readShell d ω) = shellDegree ω := by
  classical
  let F := (incidentBonds (0 : Site d)).filter (fun e => ω (shellBond e) = true)
  have heq : {e : Shell.Bond d | (0 : Site d) ∈ e.val ∧ ω e = true} =
      (F.image shellBond : Set (Shell.Bond d)) := by
    ext e
    obtain ⟨x, rfl⟩ := shellBond_surjective e
    simp only [Set.mem_ofPred, Finset.mem_coe, Finset.mem_image, shellBond_injective.eq_iff,
      exists_eq_right]
    change (0 ∈ s(bondLo x, bondHi x) ∧ _) ↔ x ∈ F
    simp only [F, Finset.mem_filter, mem_incidentBonds_iff, Sym2.mem_iff]
    exact and_congr (or_congr eq_comm eq_comm) Iff.rfl
  rw [shellDegree, heq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ shellBond_injective]
  simp only [degZeroR, readShell_apply, Finset.sum_boole, F]

/-- Half the conditional mean of the origin degree for the unordered bond law. -/
noncomputable def shellMeanHalfDeg (d : ℕ) (p : unitInterval) : ℝ :=
  ((1 / 2 : ℝ) * ∫ ω in Shell.infiniteReach Shell.opens Set.univ (0 : Site d),
    shellDegree ω ∂Shell.iidBonds (Shell.Bond d) p) / Shell.escape p (0 : Site d) ∅

theorem meanHalfDeg_eq_shell (d : ℕ) (p : unitInterval) :
    meanHalfDeg d p = shellMeanHalfDeg d p := by
  rw [meanHalfDeg, thetaMulMOf, theta_eq_escape, shellMeanHalfDeg,
    ← (readShell_preserving d p).setIntegral_preimage_emb
      (readShell d).measurableEmbedding degZeroR (InfClusterEvent d),
    readShell_infinite]
  simp_rw [readShell_degree]

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
