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
public import Papers.sandpile_density.PortClusterExpansion

/-!
# Last exits on a finite set of lattice sites

If a vertex reaches infinity, some vertex of the finite set has a ray
that leaves the set immediately. To improve the resulting union bound,
isolate each vertex in turn. A potential exit at any other vertex is
independent of this isolation.
-/

namespace Papers.sandpile_density

@[expose] public section

open Set Function MeasureTheory MeasurableSpace ProbabilityTheory

namespace Sandpile.Density.Shell


variable {d : ℕ}

open scoped Classical in
private theorem unrestricted_measurable (x : Vertex d) :
    MeasurableSet (infiniteReach opens univ x) := by
  have h : bondField (opens (I := Bond d)) univ ≤
      (inferInstance : MeasurableSpace (Bond d → Bool)) := by
    apply generateFrom_le
    rintro _ ⟨i, _, rfl⟩
    exact measurable_opens i
  exact h _ (measurable_infiniteReach opens univ univ x (fun _ _ _ _ _ _ => mem_univ _))

open scoped Classical in
private theorem reflect_reach (a : Fin d → ℕ) {x : Vertex d} {ω : Bond d → Bool}
    (h : ω ∈ infiniteReach opens univ x) :
    flipConfig a ω ∈ infiniteReach opens univ (flipSite a x) := by
  obtain ⟨v, hv, hi, hstep⟩ := (infiniteReach_iff_ray _ _ _ _).mp h
  refine (infiniteReach_iff_ray _ _ _ _).mpr ⟨flipSite a ∘ v, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hv]
  · exact flipSite_involutive.injective.comp hi
  · intro n
    obtain ⟨e, he, hop⟩ := (hstep n).2
    refine ⟨mem_univ _, flipBond a e, ?_, ?_⟩
    · change Sym2.map (flipSite a) e.val = s(flipSite a (v n), flipSite a (v (n + 1)))
      rw [he, Sym2.map_mk]
    · change ω (flipBond a (flipBond a e)) = true
      rw [flipBond_involutive e]
      exact hop

open scoped Classical in
private theorem reflect_inside (x : Vertex d) :
    ∃ a w : Fin d → ℕ, interior w (flipSite a x) := by
  refine ⟨fun i => (x i).natAbs + 1, fun i => 2 * (x i).natAbs + 2, ?_⟩
  intro i
  simp only [flipSite, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  omega

open scoped Classical in
/-- Translation invariance of the unrestricted percolation probability
at every lattice vertex, including those outside the positive orthant. -/
theorem unrestricted_probability (x : Vertex d) (p : unitInterval) :
    (iidBonds (Bond d) p).real (infiniteReach opens univ x) =
      escape p (0 : Vertex d) ∅ := by
  obtain ⟨a, w, h⟩ := reflect_inside x
  have he : flipConfig a ⁻¹' infiniteReach opens univ (flipSite a x) =
      infiniteReach opens univ x := by
    ext ω
    rw [mem_preimage]
    refine ⟨fun h => ?_, reflect_reach a⟩
    have hh := reflect_reach a h
    rwa [flipConfig_involutive, flipSite_involutive] at hh
  have ht := flipConfig_preserving (w := a) p
  rw [← escape_univ_eq_origin h p, escape, compl_empty, ← he,
    ← map_measureReal_apply ht.measurable (unrestricted_measurable _), ht.map_eq]

open scoped Classical in
private theorem flip_incident (x : Vertex d) (a : Fin d → ℕ) (e : Bond d) :
    flipSite a x ∈ (flipBond a e).val ↔ x ∈ e.val := by
  obtain ⟨u, v, huv, _⟩ := e.property
  change flipSite a x ∈ Sym2.map (flipSite a) e.val ↔ _
  rw [huv, Sym2.map_mk, Sym2.mem_iff, Sym2.mem_iff,
    flipSite_involutive.injective.eq_iff, flipSite_involutive.injective.eq_iff]

open scoped Classical in
/-- Every lattice vertex has exactly two incident bonds per coordinate. -/
theorem exists_incident_bonds (x : Vertex d) :
    ∃ S : Finset (Bond d), S.card = 2*d ∧ ∀ e : Bond d, e ∈ S ↔ x ∈ e.val := by
  obtain ⟨a, w, h⟩ := reflect_inside x
  obtain ⟨S, _, _, hS⟩ := exists_star h
  let T := S.filter fun e => flipSite a x ∈ e.val
  have hT (e : Bond d) : e ∈ T ↔ flipSite a x ∈ e.val :=
    Finset.mem_filter.trans ⟨And.right, fun he => ⟨hS e he, he⟩⟩
  refine ⟨T.image (flipBond a), ?_, fun e => ?_⟩
  · rw [Finset.card_image_of_injective _ flipBond_involutive.injective]
    exact incident_card h T hT
  · rw [Finset.mem_image, ← flip_incident x a e, ← hT]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rwa [flipBond_involutive]
    · exact fun he => ⟨_, he, flipBond_involutive e⟩

open scoped Classical in
/-- The bonds a candidate exit is allowed to inspect. -/
def exitBonds (Q : Finset (Vertex d)) (r : Vertex d) : Set (Bond d) :=
  {e | ∀ x ∈ Q, x ≠ r → x ∉ e.val}

open scoped Classical in
/-- Isolation improves the bound for any family of exit events.
Only locality of the events and coverage of the infinite connections
are assumed. All probabilities use the iid Bernoulli lattice law. -/
theorem isolation_exit_bound (hd : 1 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (Q : Finset (Vertex d)) (hQ : 0 < Q.card)
    (F : Vertex d → Set (Bond d → Bool))
    (hF : ∀ r ∈ Q, MeasurableSet[bondField opens (exitBonds Q r)] (F r))
    (hc : ∀ x ∈ Q, infiniteReach opens univ x ⊆ ⋃ r ∈ Q, F r) :
    escape p (0 : Vertex d) ∅ *
      (1 - (1 - 1 / (Q.card : ℝ)) * (1 - (p : ℝ)) ^ (2*d))⁻¹ ≤
        (iidBonds (Bond d) p).real (⋃ r ∈ Q, F r) ∧
    (iidBonds (Bond d) p).real (⋃ r ∈ Q, F r) ≤
      ∑ r ∈ Q, (iidBonds (Bond d) p).real (F r) := by
  let μ := iidBonds (Bond d) p
  choose S hcard hS using (exists_incident_bonds (d := d))
  let Iso (x : Vertex d) := ⋂ e ∈ S x, (opens e)ᶜ
  have hm (r : Vertex d) (hr : r ∈ Q) : MeasurableSet (F r) := by
    have h : bondField opens (exitBonds Q r) ≤
        (inferInstance : MeasurableSpace (Bond d → Bool)) := by
      apply generateFrom_le
      rintro _ ⟨i, _, rfl⟩
      exact measurable_opens i
    exact h _ (hF r hr)
  refine Sandpile.ClusterExpansion.exit_union_bound μ Q hQ F hm
    (infiniteReach opens univ) (fun x _ => unrestricted_measurable x) Iso
    (θ := escape p (0 : Vertex d) ∅) (q := 1 - (p : ℝ))
    measureReal_nonneg (sub_nonneg.mpr p.property.2) (by linarith) hd hc ?_ ?_ ?_
  · intro x _
    rw [← unrestricted_probability x p, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · intro x _
    refine Set.disjoint_left.mpr ?_
    rintro ω ⟨his, _⟩ hreach
    obtain ⟨v, hv, _, hstep⟩ := (infiniteReach_iff_ray _ _ _ _).mp hreach
    obtain ⟨e, he, hop⟩ := (hstep 0).2
    have heS : e ∈ S x := (hS x e).mpr (by rw [he, hv]; exact Sym2.mem_mk_left _ _)
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp his e) heS) hop
  · intro x hx
    let U : Set (Bond d) := (S x : Set (Bond d))ᶜ
    have h₁ : MeasurableSet[bondField opens (S x : Set (Bond d))] (Iso x) :=
      (S x).measurableSet_biInter fun e he =>
        MeasurableSet.compl (measurableSet_generateFrom ⟨e, he, rfl⟩)
    have h₂ : MeasurableSet[bondField opens U] (⋃ r ∈ Q.erase x, F r) := by
      apply (Q.erase x).measurableSet_biUnion
      intro r hr
      have h : bondField opens (exitBonds Q r) ≤ bondField opens U := by
        apply generateFrom_le
        rintro _ ⟨e, he, rfl⟩
        apply measurableSet_generateFrom
        refine ⟨e, ?_, rfl⟩
        exact fun h => he x hx (Finset.ne_of_mem_erase hr).symm ((hS x e).mp h)
      exact h _ (hF r (Finset.mem_of_mem_erase hr))
    have hi := iidBonds_indep (Bond d) p
    have hI := (hi.indep_generateFrom_of_disjoint measurable_opens
      (S x : Set (Bond d)) U disjoint_compl_right).indepSet_of_measurableSet h₁ h₂
    have hprob : μ.real (Iso x) = (1 - (p : ℝ)) ^ (2*d) := by
      rw [← hcard x]
      exact prob_closed measurable_opens hi (iidBonds_prob _ p) (S x)
    rw [hI.measure_inter_eq_mul, ← hprob, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

open scoped Classical in
/-- Take the last visit of an injective ray to a finite set. The
resulting ray starts at an exit and immediately leaves the set. -/
theorem last_exit (Q : Finset (Vertex d)) {x : Vertex d} (hx : x ∈ Q) :
    infiniteReach opens univ x ⊆
      ⋃ r ∈ Q, infiniteReach opens (Q : Set (Vertex d))ᶜ r := by
  intro ω hω
  obtain ⟨v, hv, hi, hstep⟩ := (infiniteReach_iff_ray _ _ _ _).mp hω
  have hf : (v ⁻¹' (Q : Set (Vertex d))).Finite :=
    Q.finite_toSet.preimage hi.injOn
  have hn : hf.toFinset.Nonempty := ⟨0, hf.mem_toFinset.mpr (by
    change v 0 ∈ Q
    rwa [hv])⟩
  let k := hf.toFinset.max' hn
  have hk : v k ∈ Q := hf.mem_toFinset.mp (hf.toFinset.max'_mem hn)
  refine Set.mem_iUnion.mpr ⟨v k, Set.mem_iUnion.mpr ⟨hk, ?_⟩⟩
  refine (infiniteReach_iff_ray _ _ _ _).mpr
    ⟨fun n => v (k+n), rfl, fun _ _ h => Nat.add_left_cancel (hi h), ?_⟩
  intro n
  refine ⟨?_, (hstep (k+n)).2⟩
  intro h
  have hh : k + (n + 1) ≤ k := hf.toFinset.le_max' _ (hf.mem_toFinset.mpr h)
  omega

open scoped Classical in
/-- An immediate exit sees no bond with both endpoints in the visited
set. The two endpoints together only involve the starting vertex and
the exterior. -/
def outward (U : Finset (Vertex d)) (r : Vertex d) : Set (Bond d) :=
  {e | (∀ z ∈ e.val, z = r ∨ z ∉ U) ∧ (∃ z ∈ e.val, z ∉ U)}

open scoped Classical in
theorem measurable_last_exit (U : Finset (Vertex d)) (r : Vertex d) :
    MeasurableSet[bondField opens (outward U r)]
      (infiniteReach opens (U : Set (Vertex d))ᶜ r) := by
  apply measurable_infiniteReach
  intro e u v he hu hv
  refine ⟨?_, v, by rw [he]; exact Sym2.mem_mk_right _ _, hv⟩
  intro z hz
  rw [he] at hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact hu
  · exact Or.inr hv

open scoped Classical in
private theorem bondField_mono {E F : Set (Bond d)} (h : E ⊆ F) :
    bondField opens E ≤ bondField opens F := by
  apply generateFrom_le
  rintro _ ⟨e, he, rfl⟩
  exact measurableSet_generateFrom ⟨e, h he, rfl⟩

open scoped Classical in
private theorem exit_avoids (Q : Finset (Vertex d)) (r : Vertex d) :
    outward Q r ⊆ exitBonds Q r := by
  intro e he x hx hne hmem
  exact (he.1 x hmem).elim hne (fun hn => hn hx)

open scoped Classical in
/-- Requiring a simple ray to avoid the root after its first step
adds no restriction. -/
theorem exit_eq_erase (Q : Finset (Vertex d)) (r : Vertex d) :
    infiniteReach opens (Q : Set (Vertex d))ᶜ r =
      infiniteReach opens (Q.erase r : Set (Vertex d))ᶜ r := by
  ext ω
  rw [infiniteReach_iff_ray, infiniteReach_iff_ray]
  constructor
  · rintro ⟨v, hv, hi, hstep⟩
    exact ⟨v, hv, hi, fun n =>
      ⟨fun h => (hstep n).1 (Finset.mem_of_mem_erase h), (hstep n).2⟩⟩
  · rintro ⟨v, hv, hi, hstep⟩
    refine ⟨v, hv, hi, fun n => ⟨?_, (hstep n).2⟩⟩
    intro h
    apply (hstep n).1
    exact Finset.mem_erase.mpr ⟨fun he => Nat.succ_ne_zero n (hi (he.trans hv.symm)), h⟩

open scoped Classical in
/-- The factor g_N for ordinary attachments, with the nonroots
removed separately for each root. -/
theorem sum_escape_lower (hd : 1 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (Q : Finset (Vertex d)) (hQ : 0 < Q.card) :
    escape p (0 : Vertex d) ∅ *
      (1 - (1 - 1 / (Q.card : ℝ)) * (1 - (p : ℝ)) ^ (2*d))⁻¹ ≤
       ∑ r ∈ Q, escape p r (Q.erase r) := by
  have h := isolation_exit_bound hd p hp Q hQ
    (infiniteReach opens (Q : Set (Vertex d))ᶜ)
    (fun r _ => bondField_mono (exit_avoids Q r) _ (measurable_last_exit Q r))
    (fun _ hx => last_exit Q hx)
  refine (h.1.trans h.2).trans_eq ?_
  exact Finset.sum_congr rfl fun r _ =>
    congrArg (iidBonds (Bond d) p).real (exit_eq_erase Q r)

open scoped Classical in
/-- Assign an exterior site f(r) to every root. The event allows the
last visit to occur at either member of the pair. -/
def pairedExit (Q : Finset (Vertex d)) (f : Vertex d → Vertex d) (r : Vertex d) :
    Set (Bond d → Bool) :=
  let U := Q ∪ Q.image f
  infiniteReach opens (U : Set (Vertex d))ᶜ r ∪
    infiniteReach opens (U : Set (Vertex d))ᶜ (f r)

open scoped Classical in
private theorem paired_measurable (Q : Finset (Vertex d)) (f : Vertex d → Vertex d)
    (r : Vertex d) :
    MeasurableSet[bondField opens
      (outward (Q ∪ Q.image f) r ∪ outward (Q ∪ Q.image f) (f r))] (pairedExit Q f r) :=
  (bondField_mono subset_union_left _ (measurable_last_exit _ r)).union
    (bondField_mono subset_union_right _ (measurable_last_exit _ (f r)))

open scoped Classical in
/-- The extra sites do not enter the denominator. The isolation argument
still sums over the original set of roots. -/
theorem sum_paired_exit_lower (hd : 1 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (Q : Finset (Vertex d)) (hQ : 0 < Q.card)
    (f : Vertex d → Vertex d) (hout : ∀ x ∈ Q, f x ∉ Q) :
    escape p (0 : Vertex d) ∅ *
      (1 - (1 - 1 / (Q.card : ℝ)) * (1 - (p : ℝ)) ^ (2*d))⁻¹ ≤
       ∑ r ∈ Q, (iidBonds (Bond d) p).real (pairedExit Q f r) := by
  let U := Q ∪ Q.image f
  have hm (r : Vertex d) (hr : r ∈ Q) :
      MeasurableSet[bondField opens (exitBonds Q r)] (pairedExit Q f r) := by
    refine bondField_mono ?_ _ (paired_measurable Q f r)
    intro e he x hx hne hmem
    have hu : x ∈ U := Finset.mem_union.mpr (.inl hx)
    rcases he with h | h
    · exact (h.1 x hmem).elim hne (fun hn => hn hu)
    · exact (h.1 x hmem).elim (fun h => hout r hr (h ▸ hx)) (fun hn => hn hu)
  have hc (x : Vertex d) (hx : x ∈ Q) :
      infiniteReach opens univ x ⊆ ⋃ r ∈ Q, pairedExit Q f r := by
    intro ω hω
    have hu : x ∈ U := Finset.mem_union.mpr (.inl hx)
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (last_exit U hu hω)
    obtain ⟨hzU, h⟩ := Set.mem_iUnion.mp hz
    rcases Finset.mem_union.mp hzU with hzQ | hzF
    · exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hzQ, Or.inl h⟩⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hzF
      exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hr, Or.inr h⟩⟩
  have h := isolation_exit_bound hd p hp Q hQ (pairedExit Q f) hm hc
  exact h.1.trans h.2

open scoped Classical in
private theorem reach_mono {U V : Set (Vertex d)} {r : Vertex d} {ω : Bond d → Bool}
    (h : U ⊆ V) (hr : ω ∈ infiniteReach opens U r) :
    ω ∈ infiniteReach opens V r := by
  obtain ⟨v, hv, hi, hstep⟩ := (infiniteReach_iff_ray _ _ _ _).mp hr
  exact (infiniteReach_iff_ray _ _ _ _).mpr
    ⟨v, hv, hi, fun n => ⟨h (hstep n).1, (hstep n).2⟩⟩

open scoped Classical in
/-- An open bond to the assigned site suffices whichever member of
the pair supplies the exit. It costs a single independent factor p. -/
theorem paired_exit_escape (p : unitInterval) (Q : Finset (Vertex d))
    (f : Vertex d → Vertex d) {r : Vertex d} (hr : r ∈ Q) (hadj : neighbor r (f r))
    (S : Finset (Vertex d)) (hS : S ⊆ Q ∪ Q.image f) (hf : f r ∉ S) :
    (p : ℝ) * (iidBonds (Bond d) p).real (pairedExit Q f r) ≤ escape p r S := by
  let U := Q ∪ Q.image f
  let e : Bond d := ⟨s(r, f r), r, f r, rfl, hadj⟩
  let E := outward U r ∪ outward U (f r)
  have he : e ∉ E := by
    have ht (z : Vertex d) (hz : z ∈ e.val) : z ∈ U := by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Finset.mem_union.mpr (.inl hr)
      · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem f hr))
    intro h
    have ho : ∃ z ∈ e.val, z ∉ U := h.elim And.right And.right
    obtain ⟨z, hz, hn⟩ := ho
    exact hn (ht z hz)
  have hdis : Disjoint ({e} : Set (Bond d)) E := Set.disjoint_singleton_left.mpr he
  have hop : MeasurableSet[bondField opens ({e} : Set (Bond d))] (opens e) :=
    measurableSet_generateFrom ⟨e, Set.mem_singleton e, rfl⟩
  have hprob := prob_inter measurable_opens (iidBonds_indep (Bond d) p)
    hdis hop (paired_measurable Q f r)
  rw [iidBonds_prob] at hprob
  rw [← hprob, escape]
  refine measureReal_mono ?_
  rintro ω ⟨hω, hreach⟩
  have hsub : (U : Set (Vertex d))ᶜ ⊆ (S : Set (Vertex d))ᶜ :=
    fun _ hz h => hz (hS h)
  rcases hreach with h | h
  · exact reach_mono hsub h
  · have hh := reach_mono hsub h
    have hstep : linked opens ω (S : Set (Vertex d))ᶜ r (f r) := ⟨hf, e, rfl, hω⟩
    exact Set.Infinite.mono (fun _ hz => Relation.ReflTransGen.head hstep hz) hh

open scoped Classical in
/-- The lower bound for assignments of a leaf at another corner t(r).
Distinct assigned sites ensure that the opening from r to f(r) never
touches the removed leaf. -/
theorem sum_leaf_escape_lower (hd : 1 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (Q : Finset (Vertex d)) (hQ : 0 < Q.card)
    (f t : Vertex d → Vertex d) (hout : ∀ x ∈ Q, f x ∉ Q)
    (hinj : Set.InjOn f (Q : Set (Vertex d))) (hadj : ∀ x ∈ Q, neighbor x (f x))
    (ht : ∀ r ∈ Q, t r ∈ Q ∧ t r ≠ r) :
    (p : ℝ) * (escape p (0 : Vertex d) ∅ *
      (1 - (1 - 1 / (Q.card : ℝ)) * (1 - (p : ℝ)) ^ (2*d))⁻¹) ≤
       ∑ r ∈ Q, escape p r ((insert (f (t r)) Q).erase r) := by
  refine (mul_le_mul_of_nonneg_left (sum_paired_exit_lower hd p hp Q hQ f hout) hp.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => paired_exit_escape p Q f hr (hadj r hr) _ ?_ ?_
  · intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with rfl | h
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ (ht r hr).1))
    · exact Finset.mem_union.mpr (.inl h)
  · intro h
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase h) with he | he
    · exact (ht r hr).2 (hinj (ht r hr).1 hr he.symm)
    · exact hout r hr he

end Sandpile.Density.Shell

end

end Papers.sandpile_density
