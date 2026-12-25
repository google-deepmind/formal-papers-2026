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

public import Papers.sandpile_density.PortShellBonds

/-!
# Translating lattice attachments

A translation relabels the independent bond variables. It preserves
both the probability of avoiding a finite set and the intensity of an
induced attachment. This allows a different containing box for each
orientation and leaf position.
-/

namespace Papers.sandpile_density

@[expose] public section

open Set Function MeasureTheory MeasurableSpace ProbabilityTheory

namespace Sandpile.Density.Shell


variable {d : ℕ}

open scoped Classical in
/-- Translate both endpoints of an unordered bond. -/
def bondTranslate (t : Vertex d) (e : Bond d) : Bond d :=
  ⟨e.val.map (fun x => x + t), by
    obtain ⟨u, v, huv, i, hi, hrest⟩ := e.property
    rw [huv, Sym2.map_mk]
    refine ⟨_, _, rfl, i, ?_, ?_⟩
    · simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hi
    · intro j hj
      simp only [Pi.add_apply, hrest j hj]⟩

open scoped Classical in
theorem bondTranslate_cancel (t : Vertex d) (e : Bond d) :
    bondTranslate (-t) (bondTranslate t e) = e := by
  apply Subtype.ext
  obtain ⟨u, v, huv, _⟩ := e.property
  change Sym2.map (fun z => z + -t) (Sym2.map (fun z => z + t) e.val) = e.val
  simp only [huv, Sym2.map_mk, add_neg_cancel_right]

open scoped Classical in
theorem bondTranslate_bijective (t : Vertex d) : Bijective (bondTranslate t) :=
  ⟨LeftInverse.injective (bondTranslate_cancel t),
   RightInverse.surjective (g := bondTranslate (-t)) (by
     intro e
     simpa using bondTranslate_cancel (-t) e)⟩

open scoped Classical in
theorem bondTranslate_mem (t x : Vertex d) (e : Bond d) :
    x + t ∈ (bondTranslate t e).val ↔ x ∈ e.val := by
  obtain ⟨u, v, huv, _⟩ := e.property
  change x + t ∈ Sym2.map (fun z => z + t) e.val ↔ _
  rw [huv, Sym2.map_mk, Sym2.mem_iff, Sym2.mem_iff, add_left_inj, add_left_inj]

open scoped Classical in
private theorem translate_mem (t x : Vertex d) (S : Finset (Vertex d)) :
    x + t ∈ S.image (fun z => z + t) ↔ x ∈ S := by
  simp only [Finset.mem_image, add_left_inj, exists_eq_right]

open scoped Classical in
private theorem translated_endpoints (t : Vertex d) (e : Bond d) (P : Vertex d → Prop) :
    (∀ z ∈ (bondTranslate t e).val, P z) ↔ ∀ z ∈ e.val, P (z+t) := by
  constructor
  · exact fun h z hz => h _ ((bondTranslate_mem _ _ _).mpr hz)
  · intro h z hz
    obtain ⟨y, rfl⟩ : ∃ y, y + t = z := ⟨z - t, sub_add_cancel _ _⟩
    exact h y ((bondTranslate_mem _ _ _).mp hz)

open scoped Classical in
theorem internal_translate (t r : Vertex d) (S : Finset (Vertex d)) (e : Bond d) :
    bondTranslate t e ∈ internal (r+t) (S.image (fun z => z + t)) ↔ e ∈ internal r S := by
  simp only [internal, mem_ofPred_eq, translated_endpoints, translate_mem, add_left_inj]

open scoped Classical in
private theorem ncard_translate (t : Vertex d) {A B : Set (Bond d)}
    (h : ∀ e, bondTranslate t e ∈ B ↔ e ∈ A) : B.ncard = A.ncard := by
  have he : B = bondTranslate t '' A := by
    ext e
    obtain ⟨b, rfl⟩ := (bondTranslate_bijective t).surjective e
    rw [h]
    refine ⟨fun hb => ⟨b, hb, rfl⟩, ?_⟩
    rintro ⟨a, ha, he⟩
    exact (bondTranslate_bijective t).injective he ▸ ha
  rw [he, Set.ncard_image_of_injective _ (bondTranslate_bijective t).injective]

open scoped Classical in
theorem internal_ncard_translate (t r : Vertex d) (S : Finset (Vertex d)) :
    (internal (r+t) (S.image (fun z => z + t))).ncard = (internal r S).ncard :=
  ncard_translate t (internal_translate t r S)

open scoped Classical in
theorem rootDegree_translate (t r : Vertex d) (S : Finset (Vertex d)) :
    rootDegree (r+t) (S.image (fun z => z + t)) = rootDegree r S := by
  apply ncard_translate t
  intro e
  simp only [mem_ofPred_eq, internal_translate, bondTranslate_mem]

open scoped Classical in
/-- Pull back a configuration by the inverse translation. -/
def configTranslate (t : Vertex d) (ω : Bond d → Bool) : Bond d → Bool :=
  ω ∘ bondTranslate (-t)

open scoped Classical in
theorem configTranslate_cancel (t : Vertex d) (ω : Bond d → Bool) :
    configTranslate (-t) (configTranslate t ω) = ω := by
  funext e
  simp only [configTranslate, Function.comp_apply, neg_neg, bondTranslate_cancel]

open scoped Classical in
theorem configTranslate_preserving (t : Vertex d) (p : unitInterval) :
    MeasurePreserving (configTranslate t) (iidBonds (Bond d) p) (iidBonds (Bond d) p) :=
  bond_measure_preserving measurable_opens (iidBonds_indep _ p) (iidBonds_prob _ p)
    (opens_generate _) _ (bondTranslate (-t)) (bondTranslate_bijective _).injective
    (fun _ _ => Iff.rfl)

open scoped Classical in
private theorem push_ray (t r : Vertex d) (S : Finset (Vertex d))
    {ω : Bond d → Bool} (h : ω ∈ infiniteReach opens (S : Set (Vertex d))ᶜ r) :
    configTranslate t ω ∈
      infiniteReach opens (S.image (fun z => z + t) : Set (Vertex d))ᶜ (r+t) := by
  obtain ⟨v, hv, hi, hstep⟩ := (infiniteReach_iff_ray _ _ _ _).mp h
  refine (infiniteReach_iff_ray _ _ _ _).mpr
    ⟨fun n => v n + t, congrArg (· + t) hv, fun _ _ h => hi (add_right_cancel h), ?_⟩
  intro n
  obtain ⟨e, he, hop⟩ := (hstep n).2
  refine ⟨fun h => (hstep n).1 ((translate_mem _ _ _).mp h), bondTranslate t e, ?_, ?_⟩
  · change Sym2.map (fun z => z + t) e.val = _
    rw [he, Sym2.map_mk]
  · change ω (bondTranslate (-t) (bondTranslate t e)) = true
    rw [bondTranslate_cancel]
    exact hop

open scoped Classical in
theorem infiniteReach_translate (t r : Vertex d) (S : Finset (Vertex d))
    (ω : Bond d → Bool) :
    configTranslate t ω ∈
      infiniteReach opens (S.image (fun z => z + t) : Set (Vertex d))ᶜ (r+t) ↔
      ω ∈ infiniteReach opens (S : Set (Vertex d))ᶜ r := by
  refine ⟨fun h => ?_, push_ray t r S⟩
  simpa only [configTranslate_cancel, add_neg_cancel_right, Finset.image_image,
    Function.comp_def, Finset.image_id'] using push_ray (-t) _ _ h

open scoped Classical in
theorem inducedAttachment_translate (t r : Vertex d) (S : Finset (Vertex d))
    (ω : Bond d → Bool) :
    configTranslate t ω ∈ inducedAttachment (r+t) (S.image (fun z => z + t)) ↔
      ω ∈ inducedAttachment r S := by
  simp only [inducedAttachment, mem_ofPred_eq, infiniteReach_translate]
  refine and_congr_left fun _ => ?_
  rw [(bondTranslate_bijective t).surjective.forall]
  refine forall_congr' fun e => ?_
  have h : (∃ z ∈ (bondTranslate t e).val, z ∈ S.image (fun z => z + t)) ↔
      ∃ z ∈ e.val, z ∈ S := by
    constructor
    · rintro ⟨z, hz, hm⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
      exact ⟨y, (bondTranslate_mem _ _ _).mp hz, hy⟩
    · rintro ⟨z, hz, hm⟩
      exact ⟨z+t, (bondTranslate_mem _ _ _).mpr hz, (translate_mem _ _ _).mpr hm⟩
  rw [h, internal_translate]
  simp only [configTranslate, Function.comp_apply, bondTranslate_cancel]

open scoped Classical in
private theorem prob_translate (p : unitInterval) (t : Vertex d)
    {A B : Set (Bond d → Bool)} (h : ∀ ω, configTranslate t ω ∈ B ↔ ω ∈ A) :
    (iidBonds (Bond d) p).real B = (iidBonds (Bond d) p).real A := by
  let e : (Bond d → Bool) ≃ᵐ (Bond d → Bool) :=
    { toFun := configTranslate t
      invFun := configTranslate (-t)
      left_inv := configTranslate_cancel t
      right_inv := fun ω => by simpa using configTranslate_cancel (-t) ω
      measurable_toFun := (configTranslate_preserving t p).measurable
      measurable_invFun := (configTranslate_preserving (-t) p).measurable }
  have hm : Measure.map e (iidBonds (Bond d) p) = iidBonds (Bond d) p :=
    (configTranslate_preserving t p).map_eq
  have he : e ⁻¹' B = A := Set.ext h
  rw [measureReal_def, measureReal_def, ← hm, e.measurableEmbedding.map_apply,
    he, hm]

open scoped Classical in
theorem escape_translate (p : unitInterval) (t r : Vertex d) (S : Finset (Vertex d)) :
    escape p (r+t) (S.image (fun z => z + t)) = escape p r S :=
  prob_translate p t (infiniteReach_translate t r S)

open scoped Classical in
theorem induced_probability_translate (p : unitInterval) (t r : Vertex d)
    (S : Finset (Vertex d)) :
    (iidBonds (Bond d) p).real (inducedAttachment (r+t) (S.image (fun z => z + t))) =
      (iidBonds (Bond d) p).real (inducedAttachment r S) :=
  prob_translate p t (inducedAttachment_translate t r S)

open scoped Classical in
/-- Every finite set admits a translate in the interior of a box. -/
theorem finite_inside (S : Finset (Vertex d)) :
    ∃ (t : Vertex d) (w : Fin d → ℕ), ∀ z ∈ S, interior w (z + t) := by
  let m := fun i => ∑ z ∈ S, (z i).natAbs
  refine ⟨fun i => (m i : ℤ) + 1, fun i => 2 * m i + 2, ?_⟩
  intro z hz i
  have h : (z i).natAbs ≤ m i :=
    Finset.single_le_sum (f := fun z : Vertex d => (z i).natAbs)
      (fun _ _ => Nat.zero_le _) hz
  simp only [Pi.add_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

open scoped Classical in
/-- The probability formula for an induced shape at any lattice
position. No placement condition on the root or the nonroots is needed. -/
theorem induced_probability_any (r : Vertex d) (S : Finset (Vertex d))
    (hn : r ∉ S) (p : unitInterval) :
    (iidBonds (Bond d) p).real (inducedAttachment r S) =
      (p : ℝ) ^ (internal r S).ncard *
      (1 - (p : ℝ)) ^ (2*d*S.card + rootDegree r S - 2*(internal r S).ncard) *
      escape p r S := by
  obtain ⟨t, w, h⟩ := finite_inside S
  have hi : ∀ z ∈ S.image (fun z => z + t), interior w z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact h x hx
  have hr : r + t ∉ S.image (fun z => z + t) := mt (translate_mem t r S).mp hn
  have ht : Injective (fun z : Vertex d => z + t) := fun _ _ he => add_right_cancel he
  rw [← induced_probability_translate p t r S, induced_probability _ _ hr hi p,
    escape_translate, internal_ncard_translate, rootDegree_translate,
    Finset.card_image_of_injective _ ht]

end Sandpile.Density.Shell

end

end Papers.sandpile_density
