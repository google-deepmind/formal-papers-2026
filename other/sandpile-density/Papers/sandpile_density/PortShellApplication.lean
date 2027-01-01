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

public import Papers.sandpile_density.PortShellSymmetry

/-!
# The reflected shell estimate in Bernoulli bond percolation

The lattice carries independent Bernoulli variables indexed by unoriented
nearest-neighbor bonds. A fixed interior root is joined to the shell by one
step. The prohibited set S can be any set of other interior vertices. We
compare the probability of an infinite connection avoiding S with the
unrestricted percolation probability. The final result also accounts for
prescribed openings and closures touching S.
-/

namespace Papers.sandpile_density

@[expose] public section

open Set Function MeasureTheory MeasurableSpace ProbabilityTheory

namespace Sandpile.Density.Shell

variable {d : ℕ} {w : Fin d → ℕ}

/-- The probability that the root reaches infinitely many sites while
avoiding S after its starting point. For the empty set this is the usual
percolation probability at r. -/
noncomputable def escape (p : unitInterval) (r : Vertex d) (S : Set (Vertex d)) : ℝ :=
  (iidBonds (Bond d) p).real (infiniteReach opens Sᶜ r)

/-- Convert a path's unordered pairs to the actual bond type. This
preserves the number of distinct bonds and the test for an open path. -/
private theorem routes_on_bonds (hd : 2 ≤ d) {r : Vertex d} (hr : interior w r)
    (y : Boundary w) (hy : neighbor r y.val) :
    ∃ route : Boundary w → Finset (Bond d),
      (∀ x, ∃ P : (graph w).Walk y x, ∀ e : Bond d, e.val ∈ routeBonds r P → e ∈ route x) ∧
      (∀ x, Disjoint (exterior w) (route x : Set (Bond d))) ∧
      (∀ x, (route x).card + (route (reflect x)).card ≤ 2 + ∑ i, w i) := by
  classical
  obtain ⟨R, hR, _, hlen, _, hin⟩ := exists_routes hd hr y hy
  have hedge (x : Boundary w) (e : ↥(R x)) :
      ∃ u v, e.val = s(u, v) ∧ neighbor u v := by
    obtain ⟨P, _, hP⟩ := hR x
    exact (route_endpoints hy P (hP ▸ e.property : e.val ∈ routeBonds r P)).1
  let f (x : Boundary w) : ↥(R x) ↪ Bond d :=
    ⟨fun e => ⟨e.val, hedge x e⟩,
      fun _ _ he => Subtype.ext (congrArg (fun e : Bond d => e.val) he)⟩
  let route := fun x => (R x).attach.map (f x)
  have he (x : Boundary w) (e : Bond d) : e ∈ route x ↔ e.val ∈ R x := by
    constructor
    · intro he
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp he
      exact z.property
    · intro he
      exact Finset.mem_map.mpr ⟨⟨e.val, he⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  refine ⟨route, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨P, _, hP⟩ := hR x
    exact ⟨P, fun e hm => (he x e).mpr (hP.symm ▸ hm)⟩
  · intro x
    refine Set.disjoint_left.mpr ?_
    rintro e ⟨z, hz, hout⟩ he'
    exact hout (hin x e.val ((he x e).mp he') z hz)
  · intro x
    simpa only [route, Finset.card_map, Finset.card_attach] using hlen x

/-- The probability bound before rounding the half exponent. The square
root contains the combined length of the two reflected routes. -/
theorem shell_escape_sqrt (hd : 2 ≤ d) {r : Vertex d} (hr : interior w r)
    (y : Boundary w) (hy : neighbor r y.val) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (S : Set (Vertex d)) (hS : ∀ z ∈ S, interior w z) :
    escape p r ∅ * (Real.sqrt ((p : ℝ) ^ (2 + ∑ i, w i)) /
      (1 - (1 - (p : ℝ)) ^ (2 * d))) ≤ escape p r S := by
  obtain ⟨star, hcard, hdis, hstar⟩ := exists_star hr
  obtain ⟨R, hpath, hR, hlen⟩ := routes_on_bonds hd hr y hy
  let μ := iidBonds (Bond d) p
  have hcov := measureReal_mono (μ := μ) (root_exits hr opens star hstar)
  rw [star_probability measurable_opens (iidBonds_indep _ p) (iidBonds_prob _ p)
    (measurable_eligible opens) star hdis, hcard, mul_comm] at hcov
  have hden : 0 < 1 - (1 - (p : ℝ)) ^ (2*d) :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr p.property.2)
      (by linarith only [hp]) (by omega))
  have hbound := exit_probability measurable_opens (iidBonds_indep _ p)
    (iidBonds_prob _ p) (measurable_eligible opens) R hR (flipConfig w)
    (flipConfig_preserving p) reflect reflect_involutive reflect_strictAnti
    (eligible_flip opens _ (fun _ _ => Iff.rfl)) p.property.1 p.property.2 hlen
  have hescape := measureReal_mono (μ := μ)
    (route_escapes hy opens R hpath Sᶜ (fun z hz => hS z (not_not.mp hz)))
  unfold escape
  rw [compl_empty, ← mul_div_assoc, mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hden).mpr hcov)
    (Real.sqrt_nonneg _)).trans (hbound.trans hescape)

/-- The integer version, in the form used in the attachment counts. -/
theorem shell_escape (hd : 2 ≤ d) {r : Vertex d} (hr : interior w r)
    (y : Boundary w) (hy : neighbor r y.val) (p : unitInterval)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (S : Set (Vertex d))
    (hS : ∀ z ∈ S, interior w z) {t : ℕ} (ht : 2 + ∑ i, w i ≤ 2 * t) :
    escape p r ∅ * ((p : ℝ) ^ t / (1 - (1 - (p : ℝ)) ^ (2 * d))) ≤ escape p r S := by
  obtain ⟨star, hcard, hdis, hstar⟩ := exists_star hr
  obtain ⟨R, hpath, hR, hlen⟩ := routes_on_bonds hd hr y hy
  unfold escape
  rw [compl_empty]
  exact root_exit_bound measurable_opens (iidBonds_indep _ p) (iidBonds_prob _ p)
    (measurable_eligible opens) R hR (flipConfig w) (flipConfig_preserving p) reflect
    reflect_involutive reflect_strictAnti (eligible_flip opens _ (fun _ _ => Iff.rfl))
    hp₀ hp₁ hd (fun x => (hlen x).trans ht) star hdis hcard
    (root_exits hr opens star hstar)
    (route_escapes hy opens R hpath Sᶜ (fun z hz => hS z (not_not.mp hz)))

/-- A bare square has exponent d+2. -/
theorem square_escape (hd : 2 ≤ d) {r : Vertex d} (hr : interior w r)
    (a b : Fin d) (hab : a ≠ b)
    (hw : ∀ k, w k = 2 + (if k = a then 1 else 0) + (if k = b then 1 else 0))
    (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (S : Set (Vertex d)) (hS : ∀ z ∈ S, interior w z) :
    escape p r ∅ * ((p : ℝ) ^ (d+2) / (1 - (1 - (p : ℝ)) ^ (2*d))) ≤ escape p r S := by
  obtain ⟨y, hy⟩ := rectangle_first_step hr a b hab 1 hw
  exact shell_escape hd hr y hy p hp₀ hp₁ S hS (by rw [rectangle_widths a b 1 hw]; omega)

/-- A square with a leaf has combined reflected length at most 2d+5.
The choice of the leaf direction includes a transverse leaf. -/
theorem leaf_escape (hd : 2 ≤ d) {r : Vertex d} (hr : interior w r)
    (a b c : Fin d) (hab : a ≠ b)
    (hw : ∀ k, w k = 2 + (if k = a then 1 else 0) + (if k = b then 1 else 0) +
      (if k = c then 1 else 0))
    (p : unitInterval) (hp : 0 < (p : ℝ))
    (S : Set (Vertex d)) (hS : ∀ z ∈ S, interior w z) :
    escape p r ∅ * (Real.sqrt ((p : ℝ) ^ (2*d+5)) /
      (1 - (1 - (p : ℝ)) ^ (2*d))) ≤ escape p r S := by
  obtain ⟨y, hy⟩ := leaf_first_step hr a b c hab hw
  rw [← leaf_widths a b c hw]
  exact shell_escape_sqrt hd hr y hy p hp S hS

/-- A four-by-two ladder has exponent d+3. -/
theorem ladder_escape (hd : 2 ≤ d) {r : Vertex d} (hr : interior w r)
    (a b : Fin d) (hab : a ≠ b)
    (hw : ∀ k, w k = 2 + (if k = a then 3 else 0) + (if k = b then 1 else 0))
    (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (S : Set (Vertex d)) (hS : ∀ z ∈ S, interior w z) :
    escape p r ∅ * ((p : ℝ) ^ (d+3) / (1 - (1 - (p : ℝ)) ^ (2*d))) ≤ escape p r S := by
  obtain ⟨y, hy⟩ := rectangle_first_step hr a b hab 3 hw
  exact shell_escape hd hr y hy p hp₀ hp₁ S hS (by rw [rectangle_widths a b 3 hw]; omega)

section

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b : I → Set Ω} {E : Set I} {p : ℝ}

/-- The probability of prescribing the states of two disjoint sets of bonds
and requiring an event determined by bonds outside both sets. -/
theorem prescribed_probability
    (hb : ∀ i, MeasurableSet (b i)) (hi : iIndepSet b μ) (hp : ∀ i, μ.real (b i) = p)
    (O C : Finset I) (hd : Disjoint O C)
    (hO : Disjoint E (O : Set I)) (hC : Disjoint E (C : Set I))
    {F : Set Ω} (hF : MeasurableSet[bondField b E] F) :
    μ.real (((⋂ e ∈ O, b e) ∩ (⋂ e ∈ C, (b e)ᶜ)) ∩ F) =
      p ^ O.card * (1-p) ^ C.card * μ.real F := by
  have h₁ (U : Set I) (h : (O : Set I) ⊆ U) :
      MeasurableSet[bondField b U] (⋂ e ∈ O, b e) :=
    O.measurableSet_biInter fun e he => measurableSet_generateFrom ⟨e, h he, rfl⟩
  have h₂ (U : Set I) (h : (C : Set I) ⊆ U) :
      MeasurableSet[bondField b U] (⋂ e ∈ C, (b e)ᶜ) :=
    C.measurableSet_biInter fun e he =>
      MeasurableSet.compl (measurableSet_generateFrom ⟨e, h he, rfl⟩)
  have hd' : Disjoint (O : Set I) (C : Set I) :=
    Set.disjoint_left.mpr fun _ ho hc => Finset.disjoint_left.mp hd ho hc
  have hU : Disjoint ((O : Set I) ∪ (C : Set I)) E :=
    Set.disjoint_union_left.mpr ⟨hO.symm, hC.symm⟩
  rw [prob_inter hb hi hU ((h₁ _ subset_union_left).inter (h₂ _ subset_union_right)) hF,
    prob_inter hb hi hd' (h₁ _ Subset.rfl) (h₂ _ Subset.rfl),
    prob_open hi hp, prob_closed hb hi hp]

end

/-- Prescribe the states of the bonds touching the nonroots, and require
an infinite connection avoiding the nonroots. -/
def rootedEvent (r : Vertex d) (S : Set (Vertex d)) (O C : Finset (Bond d)) :
    Set (Bond d → Bool) :=
  ((⋂ e ∈ O, opens e) ∩ (⋂ e ∈ C, (opens e)ᶜ)) ∩ infiniteReach opens Sᶜ r

/-- The factorization in Section 4. Every bond in O or C touches S, so no
prescribed state enters the event of an infinite connection avoiding S. -/
theorem rooted_probability (r : Vertex d) (S : Set (Vertex d)) (hr : r ∉ S)
    (O C : Finset (Bond d)) (hd : Disjoint O C)
    (hO : ∀ e ∈ O, ∃ z ∈ e.val, z ∈ S) (hC : ∀ e ∈ C, ∃ z ∈ e.val, z ∈ S)
    (p : unitInterval) :
    (iidBonds (Bond d) p).real (rootedEvent r S O C) =
      (p : ℝ) ^ O.card * (1 - (p : ℝ)) ^ C.card * escape p r S := by
  let E : Set (Bond d) := {e | ∀ z ∈ e.val, z ∉ S}
  have away (F : Finset (Bond d)) (hF : ∀ e ∈ F, ∃ z ∈ e.val, z ∈ S) :
      Disjoint E (F : Set (Bond d)) := by
    refine Set.disjoint_left.mpr fun e he hm => ?_
    obtain ⟨z, hz, h⟩ := hF e hm
    exact he z hz h
  have hm : MeasurableSet[bondField opens E] (infiniteReach opens Sᶜ r) := by
    apply measurable_infiniteReach
    intro e u v he hu hv z hz
    rw [he] at hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hu.elim (fun h => h.symm ▸ hr) id
    · exact hv
  exact prescribed_probability measurable_opens (iidBonds_indep _ p) (iidBonds_prob _ p)
    O C hd (away O hO) (away C hC) hm

/-- The resulting probability estimate with the individual root retained.
No limit theorem or assumption on the density enters this calculation. -/
theorem rooted_lower (hd : 2 ≤ d) {r : Vertex d} (hr : interior w r)
    (y : Boundary w) (hy : neighbor r y.val) (p : unitInterval)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (S : Set (Vertex d)) (hn : r ∉ S) (hS : ∀ z ∈ S, interior w z)
    (O C : Finset (Bond d)) (hdis : Disjoint O C)
    (hO : ∀ e ∈ O, ∃ z ∈ e.val, z ∈ S) (hC : ∀ e ∈ C, ∃ z ∈ e.val, z ∈ S)
    {t : ℕ} (ht : 2 + ∑ i, w i ≤ 2 * t) :
    (p : ℝ) ^ O.card * (1 - (p : ℝ)) ^ C.card *
      (escape p r ∅ * ((p : ℝ) ^ t / (1 - (1 - (p : ℝ)) ^ (2*d)))) ≤
        (iidBonds (Bond d) p).real (rootedEvent r S O C) := by
  rw [rooted_probability r S hn O C hdis hO hC]
  exact mul_le_mul_of_nonneg_left (shell_escape hd hr y hy p hp₀ hp₁ S hS ht)
    (mul_nonneg (pow_nonneg hp₀.le _) (pow_nonneg (sub_nonneg.mpr hp₁.le) _))

end Sandpile.Density.Shell

end

end Papers.sandpile_density
