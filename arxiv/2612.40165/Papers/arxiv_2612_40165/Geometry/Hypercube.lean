/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
   Registered source snapshot at caiusfolkerts/cubical_lower_bound,
   99eebcc7ea45b1bc2638160db1100941a4ff77a9.
-/

/-
Adapted from SolarYs431/lean-eval-platonic-classification, original modules
Submission.Ipercubo and Submission.Ortoplesse (cospherical vertices lemma).
Copyright 2026 Daniele Cappello. Licensed under Apache-2.0.
Source provenance and adaptation details: THIRD_PARTY.md.
-/

public import Mathlib.Analysis.Convex.Strict.Extreme
public import Papers.arxiv_2612_40165.Geometry.Diamond
public import Papers.arxiv_2612_40165.Geometry.FinitePerturbation

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The standard geometric cube

We use sign vectors as vertices and identify a face by the coordinates that
can vary within it. Flipping the free coordinates spans its direction space,
so the number of free coordinates agrees with the affine dimension.
-/

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

/-- Un vertice dell'ipercubo, codificato dai suoi segni. -/
noncomputable def vertIper {d : ℕ} (s : Fin d → Bool) : E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => if s i then 1 else -1)

@[simp] theorem vertIper_apply {d : ℕ} (s : Fin d → Bool) (i : Fin d) :
    vertIper s i = if s i then (1 : ℝ) else -1 := by
  simp [vertIper]

theorem vertIper_injective {d : ℕ} :
    Function.Injective (vertIper (d := d)) := by
  intro s t h
  funext i
  have hi := congrArg (fun x : E d => x i) h
  simp only [vertIper_apply] at hi
  cases hsi : s i <;> cases hti : t i <;> simp_all <;> norm_num at hi

/-- I `2^d` vertici dell'ipercubo. -/
noncomputable def verticiIper (d : ℕ) : Finset (E d) :=
  (Finset.univ : Finset (Fin d → Bool)).image vertIper

theorem mem_verticiIper {d : ℕ} {x : E d} :
    x ∈ verticiIper d ↔ ∃ s : Fin d → Bool, vertIper s = x := by
  simp [verticiIper]

theorem card_verticiIper (d : ℕ) : (verticiIper d).card = 2 ^ d := by
  rw [verticiIper, Finset.card_image_of_injective _ vertIper_injective]
  simp

theorem norm_sq_vertIper {d : ℕ} (s : Fin d → Bool) :
    ‖vertIper s‖ ^ 2 = d := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vertIper_apply]
  have hone : ∀ i : Fin d,
      ‖(if s i = true then (1 : ℝ) else -1)‖ ^ 2 = 1 := by
    intro i
    cases s i <;> norm_num
  simp_rw [hone]
  simp

theorem norm_vertIper {d : ℕ} (s : Fin d → Bool) :
    ‖vertIper s‖ = Real.sqrt d := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), norm_sq_vertIper]
  simp

/-- Points on a common Euclidean sphere are all extreme in their convex hull. -/
theorem cosferico_extremePoints {A : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [Nontrivial A]
    (x : A) (r : ℝ) (V : Set A) (hV : V ⊆ sphere x r) :
    (convexHull ℝ V).extremePoints ℝ = V := by
  refine le_antisymm extremePoints_convexHull_subset ?_
  have hball : convexHull ℝ V ⊆ closedBall x r :=
    convexHull_min (hV.trans sphere_subset_closedBall) (convex_closedBall x r)
  intro v hv
  have hsfera : v ∈ (closedBall x r).extremePoints ℝ := by
    rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
    exact hV hv
  exact inter_extremePoints_subset_extremePoints_of_subset hball
    ⟨subset_convexHull ℝ V hv, hsfera⟩

theorem verticiIper_eq_extremePoints (d : ℕ) :
    ((verticiIper d : Finset (E d)) : Set (E d)) =
      Set.extremePoints ℝ
        (convexHull ℝ ((verticiIper d : Finset (E d)) : Set (E d))) := by
  by_cases hd : d = 0
  · subst d
    have hsingle : ((verticiIper 0 : Finset (E 0)) : Set (E 0)) = {0} := by
      ext x
      constructor
      · intro _
        exact Subsingleton.elim x 0
      · rintro rfl
        exact_mod_cast (mem_verticiIper.mpr ⟨fun i => i.elim0, Subsingleton.elim _ _⟩)
    rw [hsingle]
    simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    let i : Fin d := ⟨0, hdpos⟩
    have hne : (0 : E d) ≠ vertIper (fun _ => true) := by
      intro h
      have hi := congrArg (fun x : E d => x i) h
      simp at hi
    have : Nontrivial (E d) := ⟨⟨0, vertIper (fun _ => true), hne⟩⟩
    symm
    apply cosferico_extremePoints 0 (Real.sqrt d)
    intro v hv
    rw [mem_sphere_zero_iff_norm]
    have hv' : v ∈ verticiIper d := by exact_mod_cast hv
    rw [mem_verticiIper] at hv'
    obtain ⟨s, rfl⟩ := hv'
    exact norm_vertIper s

theorem verticiIper_nonempty (d : ℕ) : (verticiIper d).Nonempty := by
  refine ⟨vertIper (fun _ => true), mem_verticiIper.mpr ?_⟩
  exact ⟨fun _ => true, rfl⟩

/-- L'ipercubo, sul dominio non degenere `d ≥ 1`. -/
noncomputable def ipercubo (d : ℕ) (_hd : 1 ≤ d) : ConvexPolytope d :=
  ⟨verticiIper d, verticiIper_nonempty d, verticiIper_eq_extremePoints d⟩

theorem card_ipercubo (d : ℕ) (hd : 1 ≤ d) :
    (ipercubo d hd).vertices.card = 2 ^ d :=
  card_verticiIper d

/-- Cambia il segno della sola coordinata `i`. -/
def boolFlip {d : ℕ} (s : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update s i (!s i)

@[simp] theorem boolFlip_same {d : ℕ} (s : Fin d → Bool) (i : Fin d) :
    boolFlip s i i = !s i := by
  simp [boolFlip]

@[simp] theorem boolFlip_ne {d : ℕ} (s : Fin d → Bool) {i j : Fin d} (h : j ≠ i) :
    boolFlip s i j = s j := by
  simp [boolFlip, h]

theorem vertIper_sub_flip {d : ℕ} (s : Fin d → Bool) (i : Fin d) :
    vertIper s - vertIper (boolFlip s i) =
      (if s i then (2 : ℝ) else -2) •
        (EuclideanSpace.basisFun (Fin d) ℝ) i := by
  ext j
  by_cases hji : j = i
  · subst j
    cases hsi : s i <;>
      simp [hsi, EuclideanSpace.basisFun_apply] <;> norm_num
  · cases s i <;> simp [hji, EuclideanSpace.basisFun_apply]

theorem ipercubo_isFullDim (d : ℕ) (hd : 1 ≤ d) :
    (ipercubo d hd).IsFullDim := by
  let W : Submodule ℝ (E d) := vectorSpan ℝ (ipercubo d hd).toSet
  let s : Fin d → Bool := fun _ => true
  have hbasis : ∀ i : Fin d, (EuclideanSpace.basisFun (Fin d) ℝ) i ∈ W := by
    intro i
    have hsV : vertIper s ∈ verticiIper d := mem_verticiIper.mpr ⟨s, rfl⟩
    have hfV : vertIper (boolFlip s i) ∈ verticiIper d :=
      mem_verticiIper.mpr ⟨boolFlip s i, rfl⟩
    have hs : vertIper s ∈ (ipercubo d hd).toSet :=
      subset_convexHull ℝ _ (by exact_mod_cast hsV)
    have hf : vertIper (boolFlip s i) ∈ (ipercubo d hd).toSet :=
      subset_convexHull ℝ _ (by exact_mod_cast hfV)
    have hdiff : vertIper s - vertIper (boolFlip s i) ∈ W :=
      vsub_mem_vectorSpan ℝ hs hf
    rw [vertIper_sub_flip] at hdiff
    simp only [s, ite_true] at hdiff
    exact (W.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hdiff
  have hW : W = ⊤ := by
    apply (Submodule.eq_top_iff').2
    intro x
    rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
    exact Submodule.sum_mem W fun i _ => W.smul_mem _ (hbasis i)
  rw [ConvexPolytope.IsFullDim, ConvexPolytope.dim]
  change Module.finrank ℝ W = d
  rw [hW, finrank_top, finrank_euclideanSpace]
  simp

/-- Mescola, coordinata per coordinata, due codici di vertice. -/
def boolMix {d : ℕ} (a b m : Fin d → Bool) : Fin d → Bool :=
  fun i => if m i then a i else b i

@[simp] theorem boolMix_apply {d : ℕ} (a b m : Fin d → Bool) (i : Fin d) :
    boolMix a b m i = if m i then a i else b i := rfl

theorem vertIper_mix_add {d : ℕ} (a b m : Fin d → Bool) :
    vertIper (boolMix a b m) + vertIper (boolMix a b (fun i => !(m i))) =
      vertIper a + vertIper b := by
  ext i
  cases hmi : m i
  · simp [hmi]
    ring
  · simp [hmi]

open Classical in
/-- Le facce dell'ipercubo sono chiuse rispetto al mescolamento indipendente
delle coordinate di due loro vertici. -/
theorem ipercubo_face_mix (d : ℕ) (hd : 1 ≤ d) {f : Set (E d)}
    (hf : (ipercubo d hd).IsFace f) {a b : Fin d → Bool}
    (haF : vertIper a ∈ f) (hbF : vertIper b ∈ f) (m : Fin d → Bool) :
    vertIper (boolMix a b m) ∈ f := by
  let P := ipercubo d hd
  let u := vertIper (boolMix a b m)
  let u' := vertIper (boolMix a b (fun i => !(m i)))
  have haP : vertIper a ∈ P.toSet :=
    subset_convexHull ℝ _ (by
      exact_mod_cast (mem_verticiIper.mpr ⟨a, rfl⟩))
  have hbP : vertIper b ∈ P.toSet :=
    subset_convexHull ℝ _ (by
      exact_mod_cast (mem_verticiIper.mpr ⟨b, rfl⟩))
  have huP : u ∈ P.toSet :=
    subset_convexHull ℝ _ (by
      exact_mod_cast (mem_verticiIper.mpr ⟨boolMix a b m, rfl⟩))
  have hu'P : u' ∈ P.toSet :=
    subset_convexHull ℝ _ (by
      exact_mod_cast
        (mem_verticiIper.mpr ⟨boolMix a b (fun i => !(m i)), rfl⟩))
  obtain ⟨l, hmem, hchar⟩ := espositore_di_faccia P hf
  have ha := hmem (vertIper a) haF
  have hb := hmem (vertIper b) hbF
  have hab : l (vertIper a) = l (vertIper b) :=
    le_antisymm (hb.2 _ haP) (ha.2 _ hbP)
  have hsum : u + u' = vertIper a + vertIper b :=
    vertIper_mix_add a b m
  have hlsum := congrArg l hsum
  simp only [map_add] at hlsum
  have hlu_le : l u ≤ l (vertIper a) := ha.2 _ huP
  have hlu'_le : l u' ≤ l (vertIper a) := ha.2 _ hu'P
  have hlu : l u = l (vertIper a) := by linarith
  apply hchar u huP
  intro z hz
  rw [hlu]
  exact ha.2 z hz

open Classical in
/-- Coordinate che possono variare in una faccia, rispetto a un suo vertice base. -/
noncomputable def iperFaceFree {d : ℕ} (f : Set (E d)) (s : Fin d → Bool) :
    Finset (Fin d) :=
  Finset.univ.filter (fun i => ∃ t : Fin d → Bool, vertIper t ∈ f ∧ t i ≠ s i)

open Classical in
theorem mem_iperFaceFree {d : ℕ} {f : Set (E d)} {s : Fin d → Bool} {i : Fin d} :
    i ∈ iperFaceFree f s ↔
      ∃ t : Fin d → Bool, vertIper t ∈ f ∧ t i ≠ s i := by
  simp [iperFaceFree]

open Classical in
theorem ipercubo_face_singleFlip (d : ℕ) (hd : 1 ≤ d) {f : Set (E d)}
    (hf : (ipercubo d hd).IsFace f) {s : Fin d → Bool} (hs : vertIper s ∈ f)
    {i : Fin d} (hi : i ∈ iperFaceFree f s) :
    vertIper (boolFlip s i) ∈ f := by
  obtain ⟨t, htF, hti⟩ := mem_iperFaceFree.mp hi
  have hit : t i = !s i := by
    cases hsi : s i <;> cases hti' : t i <;> simp_all
  let m : Fin d → Bool := fun j => decide (j = i)
  have hmix := ipercubo_face_mix d hd hf htF hs m
  convert hmix using 1
  congr 1
  funext j
  by_cases hji : j = i
  · subst j
    simp [boolMix, boolFlip, m, hit]
  · simp [boolMix, boolFlip, m, hji]

/-- Sostituisce in `s` con i valori di `t` le coordinate di `A`. -/
def boolPatch {d : ℕ} (s t : Fin d → Bool) (A : Finset (Fin d)) : Fin d → Bool :=
  fun i => if i ∈ A then t i else s i

@[simp] theorem boolPatch_apply {d : ℕ} (s t : Fin d → Bool)
    (A : Finset (Fin d)) (i : Fin d) :
    boolPatch s t A i = if i ∈ A then t i else s i := rfl

open Classical in
theorem ipercubo_face_patch (d : ℕ) (hd : 1 ≤ d) {f : Set (E d)}
    (hf : (ipercubo d hd).IsFace f) {s : Fin d → Bool} (hs : vertIper s ∈ f)
    (t : Fin d → Bool) {A : Finset (Fin d)} (hA : A ⊆ iperFaceFree f s) :
    vertIper (boolPatch s t A) ∈ f := by
  induction A using Finset.induction_on with
  | empty =>
      have hpatch : boolPatch s t ∅ = s := by
        funext i
        simp [boolPatch]
      rw [hpatch]
      exact hs
  | @insert i A hi ih =>
      have hAsub : A ⊆ iperFaceFree f s :=
        fun j hj => hA (Finset.mem_insert_of_mem hj)
      have hprev := ih hAsub
      by_cases hti : t i = s i
      · convert hprev using 1
        congr 1
        funext j
        by_cases hji : j = i
        · subst j
          simp [boolPatch, hti]
        · simp [boolPatch, hji]
      · have hiFree : i ∈ iperFaceFree f s := hA (by simp)
        have hflip := ipercubo_face_singleFlip d hd hf hs hiFree
        let m : Fin d → Bool := fun j => decide (j = i)
        have hmix := ipercubo_face_mix d hd hf hflip hprev m
        convert hmix using 1
        congr 1
        funext j
        by_cases hji : j = i
        · subst j
          have hnot : (!s i) = t i := by
            cases hsi : s i <;> cases hti' : t i <;> simp_all
          simp [boolMix, boolPatch, boolFlip, m, hnot]
        · simp [boolMix, boolPatch, m, hji]

open Classical in
/-- Classificazione dei vertici di una faccia: fuori dalle coordinate libere
tutti i segni coincidono con quelli del vertice base. -/
theorem vertIper_mem_face_iff (d : ℕ) (hd : 1 ≤ d) {f : Set (E d)}
    (hf : (ipercubo d hd).IsFace f) {s : Fin d → Bool} (hs : vertIper s ∈ f)
    (t : Fin d → Bool) :
    vertIper t ∈ f ↔ ∀ i ∉ iperFaceFree f s, t i = s i := by
  constructor
  · intro ht i hi
    by_contra hne
    exact hi (mem_iperFaceFree.mpr ⟨t, ht, hne⟩)
  · intro ht
    have hp := ipercubo_face_patch d hd hf hs t
      (show iperFaceFree f s ⊆ iperFaceFree f s from fun _ h => h)
    convert hp using 1
    congr 1
    funext i
    by_cases hi : i ∈ iperFaceFree f s
    · simp [boolPatch, hi]
    · simp [boolPatch, hi, ht i hi]

/-- Sottospazio generato dagli assi di un insieme di coordinate. -/
noncomputable def iperCoordSpan {d : ℕ} (A : Finset (Fin d)) : Submodule ℝ (E d) :=
  Submodule.span ℝ
    ((fun i : Fin d => (EuclideanSpace.basisFun (Fin d) ℝ) i) '' (A : Set (Fin d)))

theorem basis_mem_iperCoordSpan {d : ℕ} {A : Finset (Fin d)} {i : Fin d}
    (hi : i ∈ A) :
    (EuclideanSpace.basisFun (Fin d) ℝ) i ∈ iperCoordSpan A := by
  apply Submodule.subset_span
  exact ⟨i, by exact_mod_cast hi, rfl⟩

theorem mem_iperCoordSpan_of_eq_zero {d : ℕ} {A : Finset (Fin d)} {x : E d}
    (hx : ∀ i ∉ A, x i = 0) : x ∈ iperCoordSpan A := by
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ A
  · exact (iperCoordSpan A).smul_mem _ (basis_mem_iperCoordSpan hi)
  · have hrepr : ((EuclideanSpace.basisFun (Fin d) ℝ).repr x) i = 0 := by
      rw [EuclideanSpace.basisFun_repr]
      exact hx i hi
    rw [hrepr, zero_smul]
    exact (iperCoordSpan A).zero_mem

theorem finrank_iperCoordSpan {d : ℕ} (A : Finset (Fin d)) :
    Module.finrank ℝ (iperCoordSpan A) = A.card := by
  let b : {i : Fin d // i ∈ A} → E d :=
    fun i => (EuclideanSpace.basisFun (Fin d) ℝ) i.val
  have hb : LinearIndependent ℝ b := by
    exact (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.comp
      (fun i : {i : Fin d // i ∈ A} => i.val) Subtype.val_injective
  have hrange : Set.range b =
      (fun i : Fin d => (EuclideanSpace.basisFun (Fin d) ℝ) i) ''
        (A : Set (Fin d)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by exact_mod_cast i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by exact_mod_cast hi⟩, rfl⟩
  unfold iperCoordSpan
  rw [← hrange, finrank_span_eq_card hb]
  simp

open Classical in
/-- Il sottospazio direttore di una faccia dell'ipercubo è generato
esattamente dagli assi delle sue coordinate libere. -/
theorem ipercubo_face_vectorSpan (d : ℕ) (hd : 1 ≤ d) {f : Set (E d)}
    (hf : (ipercubo d hd).IsFace f) {s : Fin d → Bool} (hs : vertIper s ∈ f) :
    vectorSpan ℝ f = iperCoordSpan (iperFaceFree f s) := by
  let S : Finset (E d) := (ipercubo d hd).vertices.filter (· ∈ f)
  have hsS : vertIper s ∈ (S : Set (E d)) := by
    exact_mod_cast (Finset.mem_filter.mpr
      ⟨mem_verticiIper.mpr ⟨s, rfl⟩, hs⟩)
  have hFS : f = convexHull ℝ (S : Set (E d)) :=
    face_eq_hull_vertices _ hf
  have hspan : vectorSpan ℝ f = vectorSpan ℝ (S : Set (E d)) := by
    rw [hFS, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  rw [hspan]
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hsS, Submodule.span_le]
    rintro y ⟨x, hxS, rfl⟩
    have hxV : x ∈ (ipercubo d hd).vertices :=
      (Finset.mem_filter.mp (by exact_mod_cast hxS)).1
    have hxF : x ∈ f :=
      (Finset.mem_filter.mp (by exact_mod_cast hxS)).2
    obtain ⟨t, rfl⟩ := mem_verticiIper.mp hxV
    apply mem_iperCoordSpan_of_eq_zero
    intro i hi
    have hit := (vertIper_mem_face_iff d hd hf hs t).mp hxF i hi
    simp [hit]
  · unfold iperCoordSpan
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i ∈ iperFaceFree f s := by exact_mod_cast hi
    have hflipF := ipercubo_face_singleFlip d hd hf hs hi'
    have hflipS : vertIper (boolFlip s i) ∈ (S : Set (E d)) := by
      exact_mod_cast (Finset.mem_filter.mpr
        ⟨mem_verticiIper.mpr ⟨boolFlip s i, rfl⟩, hflipF⟩)
    have hdiff : vertIper s - vertIper (boolFlip s i) ∈
        vectorSpan ℝ (S : Set (E d)) :=
      vsub_mem_vectorSpan ℝ hsS hflipS
    rw [vertIper_sub_flip] at hdiff
    by_cases hsi : s i
    · simp [hsi] at hdiff
      simpa [EuclideanSpace.basisFun_apply] using hdiff
    · simp [hsi] at hdiff
      simpa [EuclideanSpace.basisFun_apply] using hdiff

theorem ipercubo_face_free_card (d : ℕ) (hd : 1 ≤ d) {f : Set (E d)}
    (hf : (ipercubo d hd).IsFace f) {s : Fin d → Bool} (hs : vertIper s ∈ f) :
    (iperFaceFree f s).card = faceDim f := by
  unfold faceDim
  rw [ipercubo_face_vectorSpan d hd hf hs, finrank_iperCoordSpan]

open Classical in
theorem card_signs_agree {d : ℕ} (A : Finset (Fin d)) (s : Fin d → Bool) :
    ((Finset.univ : Finset (Fin d → Bool)).filter
      (fun t => ∀ i, i ∉ A → t i = s i)).card = 2 ^ A.card := by
  calc
    ((Finset.univ : Finset (Fin d → Bool)).filter
        (fun t => ∀ i, i ∉ A → t i = s i)).card =
        (Finset.univ : Finset ({i : Fin d // i ∈ A} → Bool)).card := by
      refine Finset.card_bij'
        (fun t _ i => t i.val)
        (fun u _ i => if hi : i ∈ A then u ⟨i, hi⟩ else s i)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro u _
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro i hi
        simp [hi]
      · intro t ht
        funext i
        by_cases hi : i ∈ A
        · simp [hi]
        · have hit := (Finset.mem_filter.mp ht).2 i hi
          simp [hi, hit]
      · intro u _
        funext i
        simp [i.property]
    _ = 2 ^ A.card := by simp

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
