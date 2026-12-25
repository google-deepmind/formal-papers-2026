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

public import Papers.sandpile_density.PortDensity
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# First and last exits on a finite shell

Section 4 of the density paper chooses an eligible exit using exterior bonds,
then asks that a fixed interior route to that exit be open. The eligible exits
may depend on infinitely many bonds. Routes to distinct exits may overlap.

Here the shell is any finite linearly ordered type. The geometric inputs are the
route edge sets, their length bound, and the action of reflection on eligible
exits. All probability bounds below use only the independent bond law and the
reflection symmetry of that law.
-/

namespace Papers.sandpile_density

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set Function
open scoped Function

namespace Sandpile.Density.Shell

variable {Ω I : Type*} {Y : Type} [LinearOrder Y]

/-- Event that x is the first eligible exit. On an empty shell of eligible
exits every one of these events is false. -/
def firstExit (A : Y → Set Ω) (x : Y) : Set Ω :=
  A x ∩ ⋂ y, ⋂ _ : y < x, (A y)ᶜ

/-- Last eligible exit, equivalently the first in the opposite order. -/
def lastExit (A : Y → Set Ω) (x : Y) : Set Ω :=
  firstExit (Y := Yᵒᵈ) A x

private theorem mem_first {A : Y → Set Ω} {x : Y} {ω : Ω} :
    ω ∈ firstExit A x ↔ ω ∈ A x ∧ ∀ y, y < x → ω ∉ A y := by
  simp only [firstExit, mem_inter_iff, mem_iInter, mem_compl_iff]

private theorem mem_last {A : Y → Set Ω} {x : Y} {ω : Ω} :
    ω ∈ lastExit A x ↔ ω ∈ A x ∧ ∀ y, x < y → ω ∉ A y :=
  mem_first (Y := Yᵒᵈ)

private theorem disjoint_first (A : Y → Set Ω) : Pairwise (Disjoint on firstExit A) := by
  intro x y hxy
  apply Set.disjoint_left.mpr
  intro ω hx hy
  rcases mem_first.mp hx with ⟨hx, hx'⟩
  rcases mem_first.mp hy with ⟨hy, hy'⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · exact hy' x h hx
  · exact hx' y h hy

/-- A reflection exchanges first and last exits in the two configurations.
The reflected initial choice need not be eligible in the original one. -/
theorem first_preimage_last (A : Y → Set Ω) (T : Ω → Ω) (r : Y → Y)
    (hr : Involutive r) (ha : StrictAnti r)
    (href : ∀ x ω, T ω ∈ A (r x) ↔ ω ∈ A x) (x : Y) :
    T ⁻¹' lastExit A (r x) = firstExit A x := by
  ext ω
  rw [mem_preimage, mem_last, mem_first, href]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h y hy hmem
    exact h (r y) (ha hy) ((href y ω).mpr hmem)
  · intro h y hy hmem
    obtain ⟨z, rfl⟩ := hr.surjective y
    exact h z (by simpa only [hr _] using ha hy) ((href z ω).mp hmem)

variable [Finite Y]

private theorem measurable_first {m : MeasurableSpace Ω} {A : Y → Set Ω}
    (hA : ∀ x, MeasurableSet[m] (A x)) (x : Y) : MeasurableSet[m] (firstExit A x) :=
  (hA x).inter (.iInter fun y => .iInter fun _ => (hA y).compl)

theorem union_first (A : Y → Set Ω) : (⋃ x, firstExit A x) = ⋃ x, A x := by
  classical
  have := Fintype.ofFinite Y
  ext ω
  rw [mem_iUnion, mem_iUnion]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (mem_first.mp hx).1⟩
  · intro h
    let s := Finset.univ.filter fun x => ω ∈ A x
    have hs : ∀ x, x ∈ s ↔ ω ∈ A x := by simp [s]
    obtain ⟨x, hx⟩ := h
    have hn : s.Nonempty := ⟨x, (hs x).mpr hx⟩
    refine ⟨s.min' hn, mem_first.mpr ⟨(hs _).mp (s.min'_mem hn), ?_⟩⟩
    intro y hy hmem
    exact hy.not_ge (s.min'_le y ((hs y).mpr hmem))

/-- The information carried by the bonds in a set. -/
abbrev bondField (b : I → Set Ω) (E : Set I) : MeasurableSpace Ω :=
  generateFrom {s | ∃ e ∈ E, b e = s}

/-- Some eligible exit is joined to the root by its assigned open route. -/
def connectedExit (b : I → Set Ω) (A : Y → Set Ω) (route : Y → Finset I) : Set Ω :=
  ⋃ x, A x ∩ ⋂ e ∈ route x, b e

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {b : I → Set Ω} {E : Set I} {p : ℝ} {A : Y → Set Ω}

private theorem field_le (hb : ∀ e, MeasurableSet (b e)) (U : Set I) :
    bondField b U ≤ mΩ := by
  apply generateFrom_le
  rintro s ⟨e, _, rfl⟩
  exact hb e

theorem prob_inter (hb : ∀ e, MeasurableSet (b e)) (hi : iIndepSet b μ)
    {U : Set I} (hd : Disjoint E U) {F G : Set Ω}
    (hF : MeasurableSet[bondField b E] F) (hG : MeasurableSet[bondField b U] G) :
    μ.real (F ∩ G) = μ.real F * μ.real G := by
  have h := (hi.indep_generateFrom_of_disjoint hb E U hd).indepSet_of_measurableSet hF hG
  rw [measureReal_def, h.measure_inter_eq_mul, ENNReal.toReal_mul]
  rfl

theorem prob_open (hi : iIndepSet b μ) (hp : ∀ e, μ.real (b e) = p)
    (s : Finset I) : μ.real (⋂ e ∈ s, b e) = p ^ s.card := by
  rw [measureReal_def, hi.meas_biInter, ENNReal.toReal_prod]
  change ∏ e ∈ s, μ.real (b e) = _
  simp only [hp, Finset.prod_const]

theorem prob_closed [IsProbabilityMeasure μ]
    (hb : ∀ e, MeasurableSet (b e)) (hi : iIndepSet b μ) (hp : ∀ e, μ.real (b e) = p)
    (s : Finset I) : μ.real (⋂ e ∈ s, (b e)ᶜ) = (1-p) ^ s.card := by
  have h : ∀ e ∈ s, MeasurableSet[generateFrom {b e}] (b e)ᶜ :=
    fun e _ => (measurableSet_generateFrom (by exact Set.mem_singleton _)).compl
  rw [measureReal_def, (iIndepSet_iff b μ).mp hi s h, ENNReal.toReal_prod]
  change ∏ e ∈ s, μ.real (b e)ᶜ = _
  simp only [probReal_compl_eq_one_sub (hb _), hp, Finset.prod_const]

omit [LinearOrder Y] in
/-- The star at the root consists entirely of interior bonds. Its state is
independent of the existence of an eligible exit. -/
theorem star_probability [IsProbabilityMeasure μ]
    (hb : ∀ e, MeasurableSet (b e)) (hi : iIndepSet b μ) (hp : ∀ e, μ.real (b e) = p)
    (hA : ∀ x, MeasurableSet[bondField b E] (A x))
    (star : Finset I) (hs : Disjoint E (star : Set I)) :
    μ.real ((⋃ x, A x) ∩ (⋃ e ∈ star, b e)) =
      (1 - (1 - p) ^ star.card) * μ.real (⋃ x, A x) := by
  have he : MeasurableSet[bondField b (star : Set I)] (⋃ e ∈ star, b e) :=
    star.measurableSet_biUnion fun e he => measurableSet_generateFrom ⟨e, he, rfl⟩
  rw [prob_inter hb hi hs (.iUnion hA) he, mul_comm]
  have hc : MeasurableSet (⋂ e ∈ star, (b e)ᶜ) :=
    star.measurableSet_biInter fun e _ => (hb e).compl
  have h : (⋃ e ∈ star, b e) = (⋂ e ∈ star, (b e)ᶜ)ᶜ := by
    simp only [compl_iInter, compl_compl]
  rw [h, probReal_compl_eq_one_sub hc, prob_closed hb hi hp]

omit [LinearOrder Y] [Finite Y] in
/-- For any disjoint exterior cases, opening the route assigned to each
case gives disjoint subevents of success. This uses no disjointness between
the routes themselves. -/
private theorem selector_bound [Fintype Y] [IsProbabilityMeasure μ]
    (hb : ∀ e, MeasurableSet (b e)) (hi : iIndepSet b μ) (hp : ∀ e, μ.real (b e) = p)
    (route : Y → Finset I) (hr : ∀ x, Disjoint E (route x : Set I))
    (B : Y → Set Ω) (f : Y → Y) (hB : ∀ x, MeasurableSet[bondField b E] (B x))
    (hd : Pairwise (Disjoint on B)) (hsub : ∀ x, B x ⊆ A (f x)) :
    (∑ x, μ.real (B x) * p ^ (route (f x)).card) ≤ μ.real (connectedExit b A route) := by
  let G := fun x => ⋂ e ∈ route (f x), b e
  have hG : ∀ x, MeasurableSet[bondField b (route (f x) : Set I)] (G x) :=
    fun x => (route (f x)).measurableSet_biInter fun e he =>
      measurableSet_generateFrom ⟨e, he, rfl⟩
  have pair : Pairwise (Disjoint on fun x => B x ∩ G x) :=
    fun _ _ hxy => (hd hxy).mono inter_subset_left inter_subset_left
  have hm : ∀ x, MeasurableSet (B x ∩ G x) := fun x =>
    (field_le hb E _ (hB x)).inter (field_le hb _ _ (hG x))
  calc
    _ = ∑ x, μ.real (B x ∩ G x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [prob_inter hb hi (hr _) (hB x) (hG x)]
      exact congrArg (μ.real (B x) * ·) (prob_open hi hp (route (f x))).symm
    _ = μ.real (⋃ x, B x ∩ G x) := (measureReal_iUnion_fintype pair hm).symm
    _ ≤ _ := by
      refine measureReal_mono ?_
      refine iUnion_subset fun x ω h => mem_iUnion.mpr ⟨f x, hsub x h.1, h.2⟩

omit [Finite Y] in
/-- Both marginals use the same weights. The second sum follows by reflecting
the configuration before using the last eligible exit. -/
theorem first_last_weights [Fintype Y] [IsProbabilityMeasure μ]
    (hb : ∀ e, MeasurableSet (b e)) (hi : iIndepSet b μ) (hp : ∀ e, μ.real (b e) = p)
    (hA : ∀ x, MeasurableSet[bondField b E] (A x))
    (route : Y → Finset I) (hroute : ∀ x, Disjoint E (route x : Set I))
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (r : Y → Y)
    (hr : Involutive r) (ha : StrictAnti r)
    (href : ∀ x ω, T ω ∈ A (r x) ↔ ω ∈ A x) :
    (μ.real (⋃ x, A x) = ∑ x, μ.real (firstExit A x)) ∧
    ((∑ x, μ.real (firstExit A x) * p ^ (route x).card) ≤ μ.real (connectedExit b A route)) ∧
    ((∑ x, μ.real (firstExit A x) * p ^ (route (r x)).card) ≤
      μ.real (connectedExit b A route)) := by
  have hfirst := measurable_first hA
  have hlast : ∀ x, MeasurableSet[bondField b E] (lastExit A (r x)) :=
    fun x => measurable_first (Y := Yᵒᵈ) hA (r x)
  have heq : ∀ x, μ.real (firstExit A x) = μ.real (lastExit A (r x)) := by
    intro x
    rw [← first_preimage_last A T r hr ha href x,
      ← map_measureReal_apply hT.measurable (field_le hb _ _ (hlast x)), hT.map_eq]
  have hpair : Pairwise (Disjoint on fun x => lastExit A (r x)) := by
    intro x y hxy
    exact disjoint_first (Y := Yᵒᵈ) A (hr.injective.ne hxy)
  refine ⟨?_, ?_, ?_⟩
  · rw [← union_first A]
    exact measureReal_iUnion_fintype (disjoint_first A) (fun x => field_le hb _ _ (hfirst x))
  · exact selector_bound hb hi hp route hroute (firstExit A) id hfirst (disjoint_first A)
      (fun _ => inter_subset_left)
  · simp_rw [heq]
    exact selector_bound hb hi hp route hroute _ r hlast hpair (fun _ => inter_subset_left)

/-- The probability that at least one route works, keeping the odd
total length in the case of the square with a leaf. Here k bounds the sum
of two reflected lengths, so the factor is the square root of the kth power. -/
theorem exit_probability [IsProbabilityMeasure μ]
    (hb : ∀ e, MeasurableSet (b e)) (hi : iIndepSet b μ) (hp : ∀ e, μ.real (b e) = p)
    (hA : ∀ x, MeasurableSet[bondField b E] (A x))
    (route : Y → Finset I) (hroute : ∀ x, Disjoint E (route x : Set I))
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (r : Y → Y)
    (hr : Involutive r) (ha : StrictAnti r)
    (href : ∀ x ω, T ω ∈ A (r x) ↔ ω ∈ A x)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {k : ℕ}
    (hlen : ∀ x, (route x).card + (route (r x)).card ≤ k) :
    μ.real (⋃ x, A x) * Real.sqrt (p ^ k) ≤ μ.real (connectedExit b A route) := by
  have := Fintype.ofFinite Y
  obtain ⟨hw, hfirst, hlast⟩ :=
    first_last_weights hb hi hp hA route hroute T hT r hr ha href
  have av (x : Y) :
      2 * Real.sqrt (p ^ k) ≤ p ^ (route x).card + p ^ (route (r x)).card := by
    have hmul := pow_le_pow_of_le_one hp₀ hp₁ (hlen x)
    rw [pow_add] at hmul
    have hsum : (2 * Real.sqrt (p ^ k)) ^ 2 ≤
        (p ^ (route x).card + p ^ (route (r x)).card) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (pow_nonneg hp₀ k)]
      nlinarith only [hmul, sq_nonneg (p ^ (route x).card - p ^ (route (r x)).card)]
    exact le_of_sq_le_sq hsum (by positivity)
  have both : μ.real (⋃ x, A x) * (2 * Real.sqrt (p ^ k)) ≤
      μ.real (connectedExit b A route) + μ.real (connectedExit b A route) := by
    apply le_trans _ (add_le_add hfirst hlast)
    rw [hw, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (av x) measureReal_nonneg
  linarith only [both]

/-- Every infinite path from the root uses a root bond and has a last exit.
Conversely a successful assigned route followed by the exterior path gives
a connection avoiding the prescribed nonroots. The two set inclusions below
express precisely these implications. -/
theorem root_exit_bound [IsProbabilityMeasure μ]
    (hb : ∀ e, MeasurableSet (b e)) (hi : iIndepSet b μ) (hp : ∀ e, μ.real (b e) = p)
    (hA : ∀ x, MeasurableSet[bondField b E] (A x))
    (route : Y → Finset I) (hroute : ∀ x, Disjoint E (route x : Set I))
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (r : Y → Y)
    (hr : Involutive r) (ha : StrictAnti r)
    (href : ∀ x ω, T ω ∈ A (r x) ↔ ω ∈ A x)
    (hp₀ : 0 < p) (hp₁ : p < 1) {d t : ℕ} (hd : 2 ≤ d)
    (hlen : ∀ x, (route x).card + (route (r x)).card ≤ 2 * t)
    (star : Finset I) (hs : Disjoint E (star : Set I)) (hcard : star.card = 2 * d)
    {root avoid : Set Ω}
    (hroot : root ⊆ (⋃ x, A x) ∩ (⋃ e ∈ star, b e)) (havoid : connectedExit b A route ⊆ avoid) :
    μ.real root * (p ^ t / (1 - (1 - p) ^ (2 * d))) ≤ μ.real avoid := by
  have := Fintype.ofFinite Y
  obtain ⟨hw, hfirst, hlast⟩ :=
    first_last_weights hb hi hp hA route hroute T hT r hr ha href
  have hcover := measureReal_mono (μ := μ) hroot
  rw [star_probability hb hi hp hA star hs, hcard, hw] at hcover
  have hfinal := measureReal_mono (μ := μ) havoid
  exact reflected_exit Finset.univ (fun x => μ.real (firstExit A x))
    (fun x => (route x).card) r hd hp₀ hp₁ (fun _ _ => measureReal_nonneg) hcover
    (fun x _ => hlen x) (hfirst.trans hfinal) (hlast.trans hfinal)

end Sandpile.Density.Shell

end

end Papers.sandpile_density
