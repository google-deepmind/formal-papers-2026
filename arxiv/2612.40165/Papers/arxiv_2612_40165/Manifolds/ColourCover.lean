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
-/

public import Papers.arxiv_2612_40165.Manifolds.HomologyManifold

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The two-colouring cover

Write the two colours as elements of `ZMod 2`. A lifted face is the graph
of one of the two proper colourings of an original face. We describe these
graphs by their pairwise parity differences. This avoids choosing a preferred
colour on a cube, and it makes restriction to a subface automatic.
-/

noncomputable section

namespace Cubical.PL.CubeComplex

open Cubical.PL.OrderCohomology

attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V]

namespace ColourCover

/-- A vertex on one of two sheets, indexed by its colour modulo two. -/
abbrev Sheet (V : Type*) := V × ZMod 2

/-- Forget the colour in every vertex of a lifted face. -/
def project (X : Finset (Sheet V)) : Finset V := X.image Prod.fst

theorem mem_project {X : Finset (Sheet V)} {v : V} :
    v ∈ project X ↔ ∃ z ∈ X, z.1 = v := Finset.mem_image

theorem mem_project_of_mem {X : Finset (Sheet V)} {z : Sheet V} (hz : z ∈ X) :
    z.1 ∈ project X := mem_project.mpr ⟨z, hz, rfl⟩

theorem project_mono {X Y : Finset (Sheet V)} (h : X ⊆ Y) :
    project X ⊆ project Y := Finset.image_subset_image h

variable [Fintype V] (K : CubeComplex V)

/-- The colours on the lift agree with the relative parity in every base cell
containing the specified pair. -/
def Compatible (X : Finset (Sheet V)) : Prop :=
  ∀ (F : K.Cell) (x : Sheet V) (_ : x ∈ X) (y : Sheet V) (_ : y ∈ X)
    (hx : x.1 ∈ F.val) (hy : y.1 ∈ F.val),
    x.2 + y.2 = K.localParity F ⟨x.1, hx⟩ + K.localParity F ⟨y.1, hy⟩

/-- A projected cell equipped with compatible parity data. -/
def IsLift (X : Finset (Sheet V)) : Prop :=
  project X ∈ K.faces ∧ Compatible K X

/-- All lifted faces of the double cover. -/
def liftedFaces : Finset (Finset (Sheet V)) := Finset.univ.filter (IsLift K)

theorem mem_liftedFaces {X : Finset (Sheet V)} :
    X ∈ liftedFaces K ↔ IsLift K X := by simp [liftedFaces]

/-- Add a constant colour to the usual cube parity. -/
def liftAt (F : K.Cell) (i : ZMod 2) : Finset (Sheet V) :=
  F.val.attach.image fun v => (v.val, K.localParity F v + i)

theorem mem_liftAt (F : K.Cell) (i : ZMod 2) (z : Sheet V) :
    z ∈ liftAt K F i ↔ ∃ h : z.1 ∈ F.val, z.2 = K.localParity F ⟨z.1, h⟩ + i := by
  constructor
  · intro hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨v.property, rfl⟩
  · rintro ⟨h, e⟩
    exact Finset.mem_image.mpr ⟨⟨z.1, h⟩, Finset.mem_attach _ _, Prod.ext rfl e.symm⟩

@[simp] theorem project_liftAt (F : K.Cell) (i : ZMod 2) :
    project (liftAt K F i) = F.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_project.mp hv
    exact ((mem_liftAt K F i x).mp hx).choose
  · intro hv
    exact mem_project.mpr ⟨(v, K.localParity F ⟨v, hv⟩ + i),
      (mem_liftAt K F i _).mpr ⟨hv, rfl⟩, rfl⟩

theorem isLift_liftAt (F : K.Cell) (i : ZMod 2) : IsLift K (liftAt K F i) := by
  refine ⟨by rw [project_liftAt]; exact F.property, ?_⟩
  intro G x hx y hy hxG hyG
  obtain ⟨hxF, ex⟩ := (mem_liftAt K F i x).mp hx
  obtain ⟨hyF, ey⟩ := (mem_liftAt K F i y).mp hy
  let R : K.Cell := ⟨F.val ∩ G.val, K.inter_mem F.val F.property G.val G.property
    ⟨x.1, Finset.mem_inter.mpr ⟨hxF, hxG⟩⟩⟩
  let u : R.val := ⟨x.1, Finset.mem_inter.mpr ⟨hxF, hxG⟩⟩
  let v : R.val := ⟨y.1, Finset.mem_inter.mpr ⟨hyF, hyG⟩⟩
  have hp := (K.localParity_pair_compatible R F Finset.inter_subset_left u v).symm.trans
    (K.localParity_pair_compatible R G Finset.inter_subset_right u v)
  rw [ex, ey, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  exact hp

variable {K} {X Y : Finset (Sheet V)}

theorem IsLift.nonempty (h : IsLift K X) : X.Nonempty :=
  Finset.image_nonempty.mp (K.nonempty _ h.1)

theorem IsLift.unique (h : IsLift K X) {x y : Sheet V} (hx : x ∈ X) (hy : y ∈ X)
    (e : x.1 = y.1) : x = y := by
  let F : K.Cell := ⟨project X, h.1⟩
  have hxy := h.2 F x hx y hy (mem_project_of_mem hx) (mem_project_of_mem hy)
  have he : (⟨x.1, mem_project_of_mem hx⟩ : F.val) = ⟨y.1, mem_project_of_mem hy⟩ :=
    Subtype.ext e
  rw [he, CharTwo.add_self_eq_zero] at hxy
  exact Prod.ext e (add_right_cancel (hxy.trans (CharTwo.add_self_eq_zero y.2).symm))

theorem IsLift.restrict (h : IsLift K X) (hYX : Y ⊆ X) (hp : project Y ∈ K.faces) :
    IsLift K Y :=
  ⟨hp, fun F x hx y hy => h.2 F x (hYX hx) y (hYX hy)⟩

/-- Two lifts that agree at one vertex agree over their entire overlap. -/
theorem IsLift.agree (hX : IsLift K X) (hY : IsLift K Y)
    {z : Sheet V} (hz : z ∈ X) (hz' : z ∈ Y)
    {x y : Sheet V} (hx : x ∈ X) (hy : y ∈ Y) (e : x.1 = y.1) : x = y := by
  let F : K.Cell := ⟨project X, hX.1⟩
  have hxF : x.1 ∈ F.val := mem_project_of_mem hx
  have hyF : y.1 ∈ F.val := e ▸ hxF
  have hzF : z.1 ∈ F.val := mem_project_of_mem hz
  have h₁ := hX.2 F z hz x hx hzF hxF
  have h₂ := hY.2 F z hz' y hy hzF hyF
  rw [show (⟨x.1, hxF⟩ : F.val) = ⟨y.1, hyF⟩ from Subtype.ext e] at h₁
  exact Prod.ext e (add_left_cancel (h₁.trans h₂.symm))

theorem IsLift.subset (hX : IsLift K X) (hY : IsLift K Y)
    {z : Sheet V} (hz : z ∈ X) (hz' : z ∈ Y) (h : project X ⊆ project Y) :
    X ⊆ Y := by
  intro x hx
  obtain ⟨y, hy, he⟩ := mem_project.mp (h (mem_project_of_mem hx))
  exact (hY.agree hX hz' hz hy hx he) ▸ hy

theorem IsLift.inter (hX : IsLift K X) (hY : IsLift K Y) (h : (X ∩ Y).Nonempty) :
    IsLift K (X ∩ Y) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨hzX, hzY⟩ := Finset.mem_inter.mp hz
  have he : project (X ∩ Y) = project X ∩ project Y := by
    refine Finset.Subset.antisymm (Finset.subset_inter
      (project_mono Finset.inter_subset_left) (project_mono Finset.inter_subset_right)) ?_
    intro v hv
    obtain ⟨hvX, hvY⟩ := Finset.mem_inter.mp hv
    obtain ⟨x, hx, rfl⟩ := mem_project.mp hvX
    obtain ⟨y, hy, ey⟩ := mem_project.mp hvY
    have := hY.agree hX hzY hzX hy hx ey
    exact mem_project.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, this ▸ hy⟩, rfl⟩
  apply hX.restrict Finset.inter_subset_left
  rw [he]
  exact K.inter_mem _ hX.1 _ hY.1 ⟨z.1,
    Finset.mem_inter.mpr ⟨mem_project_of_mem hzX, mem_project_of_mem hzY⟩⟩

/-- Restriction of the first projection to a lifted cube is a bijection. -/
def IsLift.projectEquiv (h : IsLift K X) : X ≃ project X :=
  Equiv.ofBijective (fun z => ⟨z.val.1, mem_project_of_mem z.property⟩)
    ⟨fun a b e => Subtype.ext (h.unique a.property b.property (congrArg Subtype.val e)), by
      intro v
      obtain ⟨z, hz, he⟩ := mem_project.mp v.property
      exact ⟨⟨z, hz⟩, Subtype.ext he⟩⟩

/-- The cube chart lifted from the projected cell. -/
def IsLift.chart (h : IsLift K X) : Cube.Vertex (K.dimension (project X)) ≃ X :=
  (K.chart (project X) h.1).trans h.projectEquiv.symm

theorem IsLift.project_chartFace (h : IsLift K X)
    (s : Cube.Vertex (K.dimension (project X))) (A : Finset (Fin (K.dimension (project X)))) :
    project (chartFace h.chart s A) = chartFace (K.chart _ h.1) s A := by
  have hmap (t : Cube.Vertex (K.dimension (project X))) :
      (h.chart t).val.1 = (K.chart _ h.1 t).val :=
    congrArg Subtype.val (h.projectEquiv.apply_symm_apply (K.chart _ h.1 t))
  unfold project chartFace
  rw [Finset.image_image]
  exact Finset.image_congr (fun t _ => hmap t)

theorem IsLift.injectiveOn (h : IsLift K X) {Y Z : Finset (Sheet V)}
    (hY : Y ⊆ X) (hZ : Z ⊆ X) (e : project Y = project Z) : Y = Z := by
  ext z
  constructor
  · intro hz
    have hp : z.1 ∈ project Z := e ▸ mem_project_of_mem hz
    obtain ⟨x, hx, he⟩ := mem_project.mp hp
    exact (h.unique (hZ hx) (hY hz) he) ▸ hx
  · intro hz
    have hp : z.1 ∈ project Y := e.symm ▸ mem_project_of_mem hz
    obtain ⟨x, hx, he⟩ := mem_project.mp hp
    exact (h.unique (hY hx) (hZ hz) he) ▸ hx

end ColourCover

open ColourCover

variable [Fintype V] (K : CubeComplex V)

/-- The finite common-face complex of the two proper colourings of every cell. -/
def colourCover : CubeComplex (Sheet V) where
  faces := liftedFaces K
  nonempty _ hx := ((mem_liftedFaces K).mp hx).nonempty
  singleton_mem z := by
    refine (mem_liftedFaces K).mpr ⟨by simpa [project] using K.singleton_mem z.1, ?_⟩
    intro F x hx y hy hxF hyF
    obtain rfl := Finset.mem_singleton.mp hx
    obtain rfl := Finset.mem_singleton.mp hy
    rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
  inter_mem _ hX _ hY h := (mem_liftedFaces K).mpr
    (((mem_liftedFaces K).mp hX).inter ((mem_liftedFaces K).mp hY) h)
  dimension X := K.dimension (project X)
  chart _ hx := ((mem_liftedFaces K).mp hx).chart
  chart_faces X hX s A := by
    have h := (mem_liftedFaces K).mp hX
    have hs := K.chart_faces _ h.1 s A
    rw [h.project_chartFace]
    exact ⟨(mem_liftedFaces K).mpr (h.restrict (chartFace_subset _ _ _)
      (by rw [h.project_chartFace]; exact hs.1)), hs.2⟩
  subfaces X hX Y hY hYX := by
    have h := (mem_liftedFaces K).mp hX
    obtain ⟨s, A, he⟩ := K.subfaces _ h.1 _ ((mem_liftedFaces K).mp hY).1 (project_mono hYX)
    exact ⟨s, A, h.injectiveOn hYX (chartFace_subset _ _ _)
      (he.trans (h.project_chartFace s A).symm)⟩

end Cubical.PL.CubeComplex

end

end Papers.arxiv_2612_40165
