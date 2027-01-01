/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.MixedSupportOperator
public import Papers.HeineShephard.VolumePolynomial.SupportTypeCone
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

namespace Papers.HeineShephard

@[expose] public section OpenConeModuleExtension

/-! # Linear extension from an open cone with an arbitrary module as target

The target needs no topology. This permits finite multilinear maps to be
constructed one argument at a time, without analytic or infinite-dimensional
extension theorems.
-/

noncomputable section
open Set

namespace VolumePolynomials.OpenConeModuleExtension

open OpenConeExtension

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup W] [Module ℝ W]
  (C : ConvexCone ℝ V) (hopen : IsOpen (C : Set V)) (hne : (C : Set V).Nonempty)

/-- Additivity of a function for pairs of arguments belonging to C. -/
def AdditiveOn (f : V → W) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, f (a + b) = f a + f b

/-- Homogeneity of the function under strictly positive dilations on C. -/
def PositiveHomogeneousOn (f : V → W) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x ∈ C, f (r • x) = r • f x

/-- Extend by subtracting values at two points of the cone whose difference is x. -/
def extension (f : V → W) (x : V) : W :=
  f (positivePart C hopen hne x) - f (negativePart C hopen hne x)

omit [Module ℝ W] in
theorem extension_sub (f : V → W) (hf : AdditiveOn C f)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
    extension C hopen hne f (a - b) = f a - f b := by
  let p := positivePart C hopen hne (a - b)
  let q := negativePart C hopen hne (a - b)
  have hp : p ∈ C := positivePart_mem C hopen hne _
  have hq : q ∈ C := negativePart_mem C hopen hne _
  have he : p - q = a - b := positivePart_sub_negativePart C hopen hne _
  have hadd : p + b = a + q := sub_eq_sub_iff_add_eq_add.mp he
  have hval := congrArg f hadd
  rw [hf p hp b hb, hf a ha q hq] at hval
  exact sub_eq_sub_iff_add_eq_add.mpr hval

omit [Module ℝ W] in
theorem extension_eq (f : V → W) (hf : AdditiveOn C f) {x : V} (hx : x ∈ C) :
    extension C hopen hne f x = f x := by
  let p : V := Classical.choose hne
  have hp : p ∈ C := Classical.choose_spec hne
  have he := extension_sub C hopen hne f hf (C.add_mem hx hp) hp
  rw [add_sub_cancel_right, hf x hx p hp] at he
  simpa only [add_sub_cancel_right] using he

omit [Module ℝ W] in
theorem extension_zero (f : V → W) (hf : AdditiveOn C f) :
    extension C hopen hne f 0 = 0 := by
  let p : V := Classical.choose hne
  have hp : p ∈ C := Classical.choose_spec hne
  simpa only [sub_self] using extension_sub C hopen hne f hf hp hp

omit [Module ℝ W] in
theorem extension_add (f : V → W) (hf : AdditiveOn C f) (x y : V) :
    extension C hopen hne f (x + y) =
      extension C hopen hne f x + extension C hopen hne f y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
  obtain ⟨c, hc, d, hd, rfl⟩ := exists_difference C hopen hne y
  rw [extension_sub C hopen hne f hf ha hb, extension_sub C hopen hne f hf hc hd,
    show (a - b) + (c - d) = (a + c) - (b + d) by abel,
    extension_sub C hopen hne f hf (C.add_mem ha hc) (C.add_mem hb hd),
    hf a ha c hc, hf b hb d hd]
  abel

theorem extension_smul (f : V → W) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) (r : ℝ) (x : V) :
    extension C hopen hne f (r • x) = r • extension C hopen hne f x := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hpos : 0 < -r := neg_pos.mpr hr
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
    rw [show r • (a - b) = (-r) • b - (-r) • a by
      rw [neg_smul, neg_smul, neg_sub_neg, smul_sub],
      extension_sub C hopen hne f hf (C.smul_mem hpos hb) (C.smul_mem hpos ha),
      hh (-r) hpos b hb, hh (-r) hpos a ha,
      extension_sub C hopen hne f hf ha hb,
      neg_smul, neg_smul, neg_sub_neg, smul_sub]
  · rw [zero_smul, extension_zero C hopen hne f hf, zero_smul]
  · obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
    rw [smul_sub, extension_sub C hopen hne f hf (C.smul_mem hr ha) (C.smul_mem hr hb),
      hh r hr a ha, hh r hr b hb, extension_sub C hopen hne f hf ha hb, smul_sub]

/-- Linear map obtained by extending the additive positively homogeneous function. -/
def linearExtension (f : V → W) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) : V →ₗ[ℝ] W where
  toFun := extension C hopen hne f
  map_add' := extension_add C hopen hne f hf
  map_smul' := extension_smul C hopen hne f hf hh

theorem linearExtension_eq (f : V → W) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) {x : V} (hx : x ∈ C) :
    linearExtension C hopen hne f hf hh x = f x := extension_eq C hopen hne f hf hx

include hopen hne in
theorem linearMap_ext_of_eq_on_cone {F G : V →ₗ[ℝ] W}
    (hFG : ∀ x ∈ C, F x = G x) : F = G := by
  ext x
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
  rw [map_sub, map_sub, hFG a ha, hFG b hb]

include hopen hne in
/-- Agreement on all genuine cone tuples determines a multilinear map on the
entire vector space. -/
theorem multilinearMap_ext_of_eq_on_cone {n : ℕ}
    {F G : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => V) W}
    (hFG : ∀ x : Fin n → V, (∀ i, x i ∈ C) → F x = G x) : F = G := by
  induction n with
  | zero =>
      ext x
      exact hFG x (fun i => Fin.elim0 i)
  | succ n ih =>
      have he : F.curryLeft = G.curryLeft := by
        apply linearMap_ext_of_eq_on_cone C hopen hne
        intro a ha
        apply ih
        intro x hx
        exact hFG (Fin.cons a x) (fun i => Fin.cases ha hx i)
      ext x
      have he' := congrArg
        (fun T : V →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => V) W =>
          T (x 0) (Fin.tail x)) he
      simpa only [MultilinearMap.curryLeft_apply, Fin.cons_self_tail] using he'

end VolumePolynomials.OpenConeModuleExtension

end
end OpenConeModuleExtension

@[expose] public section OpenConeMultilinear

/-! # The unique finite multilinear extension from a genuine open cone

The construction is a finite induction on the arity. At each step, the
remaining arguments form an ordinary vector space of multilinear maps, and
the first argument is extended by actual differences of cone elements.
-/

noncomputable section
open Set

namespace VolumePolynomials.OpenConeModuleExtension

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup W] [Module ℝ W]
  (C : ConvexCone ℝ V) (hopen : IsOpen (C : Set V)) (hne : (C : Set V).Nonempty)

/-- Additivity and positive homogeneity in each argument while all entries lie in the cone. -/
structure IsMultilinearOnCone {n : ℕ} (f : (Fin n → V) → W) : Prop where
  add : ∀ (x : Fin n → V), (∀ j, x j ∈ C) → ∀ i a, a ∈ C → ∀ b, b ∈ C →
    f (Function.update x i (a + b)) = f (Function.update x i a) + f (Function.update x i b)
  smul : ∀ (x : Fin n → V), (∀ j, x j ∈ C) → ∀ i (r : ℝ), 0 < r → ∀ a, a ∈ C →
    f (Function.update x i (r • a)) = r • f (Function.update x i a)

theorem IsMultilinearOnCone.cons {n : ℕ} {f : (Fin (n + 1) → V) → W}
    (hf : IsMultilinearOnCone C f) {a : V} (ha : a ∈ C) :
    IsMultilinearOnCone C (fun x : Fin n → V => f (Fin.cons a x)) where
  add x hx i b hb c hc := by
    simpa only [Fin.cons_update] using
      hf.add (Fin.cons a x) (fun j => Fin.cases ha hx j) i.succ b hb c hc
  smul x hx i r hr b hb := by
    simpa only [Fin.cons_update] using
      hf.smul (Fin.cons a x) (fun j => Fin.cases ha hx j) i.succ r hr b hb

include hopen hne in
theorem exists_multilinearExtension {n : ℕ} (f : (Fin n → V) → W)
    (hf : IsMultilinearOnCone C f) :
    ∃ F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => V) W,
      ∀ x : Fin n → V, (∀ i, x i ∈ C) → F x = f x := by
  classical
  induction n with
  | zero =>
      refine ⟨MultilinearMap.constOfIsEmpty (RingHom.id ℝ) (fun _ : Fin 0 => V)
        (f (fun i : Fin 0 => Fin.elim0 i)), ?_⟩
      intro x _
      have he : x = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
      rw [he]
      rfl
  | succ n ih =>
      let G : V → MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => V) W := fun a =>
        if ha : a ∈ C then
          Classical.choose (ih (fun x => f (Fin.cons a x)) (hf.cons C ha))
        else 0
      have hG (a : V) (ha : a ∈ C) (x : Fin n → V) (hx : ∀ i, x i ∈ C) :
          G a x = f (Fin.cons a x) := by
        dsimp only [G]
        rw [dite_eq_left ha]
        exact Classical.choose_spec (ih (fun x => f (Fin.cons a x)) (hf.cons C ha)) x hx
      have hadd : AdditiveOn C G := by
        intro a ha b hb
        apply multilinearMap_ext_of_eq_on_cone C hopen hne
        intro x hx
        rw [add_apply, hG a ha x hx, hG b hb x hx,
          hG (a + b) (C.add_mem ha hb) x hx]
        simpa only [Fin.update_cons_zero] using
          hf.add (Fin.cons a x) (fun j => Fin.cases ha hx j) 0 a ha b hb
      have hsmul : PositiveHomogeneousOn C G := by
        intro r hr a ha
        apply multilinearMap_ext_of_eq_on_cone C hopen hne
        intro x hx
        rw [smul_apply, hG a ha x hx,
          hG (r • a) (C.smul_mem hr ha) x hx]
        simpa only [Fin.update_cons_zero] using
          hf.smul (Fin.cons a x) (fun j => Fin.cases ha hx j) 0 r hr a ha
      refine ⟨(linearExtension C hopen hne G hadd hsmul).uncurryLeft, ?_⟩
      intro x hx
      rw [LinearMap.uncurryLeft_apply, linearExtension_eq C hopen hne G hadd hsmul (hx 0),
        hG (x 0) (hx 0) (Fin.tail x) (fun j => hx j.succ), Fin.cons_self_tail]

/-- Multilinear map on the ambient space extending the given function on cone tuples. -/
def multilinearExtension {n : ℕ} (f : (Fin n → V) → W)
    (hf : IsMultilinearOnCone C f) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => V) W :=
  Classical.choose (exists_multilinearExtension C hopen hne f hf)

theorem multilinearExtension_eq {n : ℕ} (f : (Fin n → V) → W)
    (hf : IsMultilinearOnCone C f) (x : Fin n → V) (hx : ∀ i, x i ∈ C) :
    multilinearExtension C hopen hne f hf x = f x :=
  Classical.choose_spec (exists_multilinearExtension C hopen hne f hf) x hx

theorem multilinearExtension_unique {n : ℕ} (f : (Fin n → V) → W)
    (hf : IsMultilinearOnCone C f)
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => V) W)
    (hF : ∀ x : Fin n → V, (∀ i, x i ∈ C) → F x = f x) :
    F = multilinearExtension C hopen hne f hf :=
  multilinearMap_ext_of_eq_on_cone C hopen hne (fun x hx =>
    (hF x hx).trans (multilinearExtension_eq C hopen hne f hf x hx).symm)

include hopen in
theorem positive_of_nonnegative_on_cone {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => V) ℝ)
    (hF : ∀ x : Fin n → V, (∀ i, x i ∈ C) → 0 ≤ F x)
    {p : V} (hp : p ∈ C) (hdiag : 0 < F (fun _ => p))
    (H : Fin n → V) (hH : ∀ i, H i ∈ C) : 0 < F H := by
  obtain ⟨ε, hε, hG⟩ := OpenConeExtension.exists_pos_sub_all C hopen H hH p
  let G : Fin n → V := fun i => H i - ε • p
  have hscale : ε • p ∈ C := C.smul_mem hε hp
  have hdecomp : H = (fun _ : Fin n => ε • p) + G := by
    funext i
    change H i = ε • p + (H i - ε • p)
    abel
  have hterm (s : Finset (Fin n)) : 0 ≤ F (s.piecewise (fun _ => ε • p) G) := by
    apply hF
    intro i
    by_cases hi : i ∈ s
    · simpa only [Finset.piecewise, hi, ite_true] using hscale
    · simpa only [Finset.piecewise, hi, ite_false, G] using hG i
  have hle : F (fun _ : Fin n => ε • p) ≤ F H := by
    rw [hdecomp, F.map_add_univ]
    have he := Finset.single_le_sum (s := Finset.univ)
      (f := fun s : Finset (Fin n) => F (s.piecewise (fun _ => ε • p) G))
      (fun s _ => hterm s) (Finset.mem_univ (Finset.univ : Finset (Fin n)))
    simpa only [Finset.piecewise_univ] using he
  have hhom : F (fun _ : Fin n => ε • p) = ε ^ n * F (fun _ => p) := by
    simpa only [RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] using
      F.map_smul_univ (fun _ : Fin n => ε) (fun _ => p)
  rw [hhom] at hle
  exact (mul_pos (pow_pos hε n) hdiag).trans_le hle

end VolumePolynomials.OpenConeModuleExtension

end
end OpenConeMultilinear

@[expose] public section SupportMultilinearVolume

/-! # The actual volume polynomial on unrestricted support directions

The full finite multilinear extension is constructed from actual mixed
volumes of the cone bodies. Its diagonal agrees with their genuine Haar
volume in the ambient dimension. Permutation symmetry is inherited from the
proved coefficient definition, and its first two arguments agree with the
previously constructed symmetric support form.
-/

noncomputable section
open Set MeasureTheory Module LinearMap
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

omit [MeasurableSpace E] [BorelSpace E] in
theorem bodyAtHeight_tuple_update
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (H : Fin n → ι → ℝ) (i : Fin n) (a : ι → ℝ) :
    (fun j => bodyAtHeight l h₀ hp hc (Function.update H i a j)) =
      Function.update (fun j => bodyAtHeight l h₀ hp hc (H j)) i
        (bodyAtHeight l h₀ hp hc a) := by
  funext j
  by_cases hji : j = i <;> simp [hji]

/-- Mixed volume of the bodies specified by the tuple of support heights. -/
def heightVolumeValue
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (H : Fin n → ι → ℝ) : ℝ :=
  mixedVolume μ (fun j => bodyAtHeight l h₀ hp hc (H j))

theorem heightVolumeValue_isMultilinearOnCone
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀)) (n : ℕ) :
    OpenConeModuleExtension.IsMultilinearOnCone (typeCone l h₀ hp hc)
      (heightVolumeValue μ l h₀ hp hc (n := n)) where
  add H hH i a ha b hb := by
    simp only [heightVolumeValue, bodyAtHeight_tuple_update]
    rw [bodyAtHeight_add l h₀ hp hc ha hb, mixedVolume_add]
  smul H hH i r hr a ha := by
    simp only [heightVolumeValue, bodyAtHeight_tuple_update]
    rw [bodyAtHeight_smul l h₀ hp hc ha hr, mixedVolume_smul μ _ _ _ hr.le]
    rfl

/-- Multilinear extension of the mixed volume from the open cone of support heights. -/
def supportMultilinearVolume
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (n : ℕ) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => ι → ℝ) ℝ :=
  OpenConeModuleExtension.multilinearExtension (typeCone l h₀ hp hc)
    (typeCone_isOpen l h₀ hp hc) (typeCone_nonempty l h₀ hg hp hc)
    (heightVolumeValue μ l h₀ hp hc)
    (heightVolumeValue_isMultilinearOnCone μ l h₀ hp hc n)

theorem supportMultilinearVolume_eq
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (H : Fin n → ι → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc) :
    supportMultilinearVolume μ l h₀ hg hp hc n H =
      mixedVolume μ (fun j => bodyAtHeight l h₀ hp hc (H j)) :=
  OpenConeModuleExtension.multilinearExtension_eq _ _ _ _ _ H hH

theorem supportMultilinearVolume_diagonal
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (hdim : finrank ℝ E = n) {h : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) :
    supportMultilinearVolume μ l h₀ hg hp hc n (fun _ => h) = μ.real (body l h) := by
  rw [supportMultilinearVolume_eq μ l h₀ hg hp hc _ (fun _ => hh),
    mixedVolume_diagonal μ hdim, coe_bodyAtHeight l h₀ hp hc hh]

theorem supportMultilinearVolume_reindex
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (H : Fin n → ι → ℝ) (e : Equiv.Perm (Fin n)) :
    supportMultilinearVolume μ l h₀ hg hp hc n (fun j => H (e j)) =
      supportMultilinearVolume μ l h₀ hg hp hc n H := by
  let F := supportMultilinearVolume μ l h₀ hg hp hc n
  have he : F.domDomCongr e = F := by
    apply OpenConeModuleExtension.multilinearMap_ext_of_eq_on_cone
      (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
      (typeCone_nonempty l h₀ hg hp hc)
    intro x hx
    change supportMultilinearVolume μ l h₀ hg hp hc n (fun j => x (e j)) = _
    rw [supportMultilinearVolume_eq μ l h₀ hg hp hc _ (fun j => hx (e j)),
      supportMultilinearVolume_eq μ l h₀ hg hp hc _ hx]
    exact mixedVolume_reindex μ (fun j => bodyAtHeight l h₀ hp hc (x j)) e
  exact congrArg (fun G : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => ι → ℝ) ℝ => G H) he

/-- Fixing all but the first two arguments of a genuine multilinear map gives
its ordinary bilinear form. -/
def firstTwoForm {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 2) => V) ℝ) (H : Fin n → V) :
    LinearMap.BilinForm ℝ V where
  toFun x := {
    toFun := fun y => F (Fin.cons x (Fin.cons y H))
    map_add' := fun y z => (F.curryLeft x).cons_add H y z
    map_smul' := fun r y => (F.curryLeft x).cons_smul H r y
  }
  map_add' x y := by
    ext z
    exact F.cons_add (Fin.cons z H) x y
  map_smul' r x := by
    ext y
    exact F.cons_smul (Fin.cons y H) r x

theorem firstTwoForm_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 2) => V) ℝ) (H : Fin n → V)
    (x y : V) : firstTwoForm (n := n) F H x y =
      F (Fin.cons x (Fin.cons y H) : Fin (n + 2) → V) := rfl

theorem bilinear_ext_of_eq_on_cone
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ConvexCone ℝ V) (ho : IsOpen (C : Set V)) (hn : (C : Set V).Nonempty)
    {F G : LinearMap.BilinForm ℝ V}
    (hFG : ∀ x ∈ C, ∀ y ∈ C, F x y = G x y) : F = G := by
  apply LinearMap.ext
  intro x
  apply OpenConeExtension.linearMap_ext_of_eq_on_cone C ho hn
  intro y hy
  have he : F.flip y = G.flip y :=
    OpenConeExtension.linearMap_ext_of_eq_on_cone C ho hn (fun z hz => hFG z hz y hy)
  exact congrArg (fun f : V →ₗ[ℝ] ℝ => f x) he

theorem supportMultilinearVolume_firstTwoForm
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (H : Fin n → ι → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc) :
    firstTwoForm (n := n) (V := ι → ℝ)
      (supportMultilinearVolume μ l h₀ hg hp hc (n + 2)) H =
      mixedSupportForm μ l h₀ hg hp hc (d := n)
        (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j)) := by
  refine bilinear_ext_of_eq_on_cone (typeCone l h₀ hp hc)
    (typeCone_isOpen l h₀ hp hc) (typeCone_nonempty l h₀ hg hp hc)
    (F := firstTwoForm (n := n) (supportMultilinearVolume μ l h₀ hg hp hc (n + 2)) H)
    (G := mixedSupportForm μ l h₀ hg hp hc
      (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j))) ?_
  intro x hx y hy
  let T : Fin (n + 2) → ι → ℝ := Fin.cons x (Fin.cons y H)
  have hT : ∀ j : Fin (n + 2), T j ∈ typeCone l h₀ hp hc :=
    fun j => Fin.cases hx (fun k => Fin.cases hy hH k) j
  calc
    firstTwoForm (n := n) (supportMultilinearVolume μ l h₀ hg hp hc (n + 2)) H x y =
        supportMultilinearVolume μ l h₀ hg hp hc (n + 2) T :=
      firstTwoForm_apply (n := n) (supportMultilinearVolume μ l h₀ hg hp hc (n + 2)) H x y
    _ = mixedVolume μ (fun j : Fin (n + 2) => bodyAtHeight l h₀ hp hc (T j)) :=
      supportMultilinearVolume_eq μ l h₀ hg hp hc T hT
    _ = mixedSupportValue μ l h₀ hp hc
        (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j)) x y := by
      change mixedVolume μ (fun j : Fin (n + 2) => bodyAtHeight l h₀ hp hc (T j)) =
        mixedVolume μ (Fin.cons (bodyAtHeight l h₀ hp hc x)
          (Fin.cons (bodyAtHeight l h₀ hp hc y)
            (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j))) :
          Fin (n + 2) → ConvexBody E)
      apply congrArg (fun L : Fin (n + 2) → ConvexBody E => mixedVolume μ L)
      funext j
      exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
    _ = mixedSupportForm μ l h₀ hg hp hc
        (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j)) x y :=
      (mixedSupportForm_eq_value μ l h₀ hg hp hc
        (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j)) (x := x) (y := y) hx hy).symm

end VolumePolynomials.PolyhedralSupport

end
end SupportMultilinearVolume

@[expose] public section MultilinearDiagonalDerivatives

/-! # The first two derivatives of a finite symmetric multilinear diagonal

Continuity is proved by an explicit finite coordinate expansion. The
derivative formula then follows from Mathlib's genuine derivative of a
continuous multilinear map. Symmetry identifies every summand, giving the
exact factors `n` and `n (n-1)` without an informal coefficient comparison.
-/

noncomputable section
open Set
open scoped BigOperators

namespace VolumePolynomials.MultilinearDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cons_const {V : Type*} (p : V) (n : ℕ) :
    Fin.cons p (fun _ : Fin n => p) = (fun _ : Fin (n + 1) => p) :=
  Fin.cons_self_tail (fun _ : Fin (n + 1) => p)

theorem coordinate_expansion {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => ι → ℝ) ℝ)
    (x : Fin n → ι → ℝ) :
    F x = ∑ r : Fin n → ι, (∏ i, x i (r i)) * F (fun i => Pi.single (r i) 1) := by
  calc
    F x = F (fun i => ∑ j, x i j • Pi.single j 1) := by
      congr 1
      funext i
      exact pi_eq_sum_univ' (x i)
    _ = ∑ r : Fin n → ι, F (fun i => x i (r i) • Pi.single (r i) 1) :=
      F.map_sum (fun i j => x i j • Pi.single j 1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      exact F.map_smul_univ (fun i => x i (r i)) (fun i => Pi.single (r i) 1)

omit [DecidableEq ι] [Fintype ι] in
theorem continuous [Finite ι] {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => ι → ℝ) ℝ) : Continuous F := by
  let := Fintype.ofFinite ι
  classical
  have he : (F : (Fin n → ι → ℝ) → ℝ) =
      fun x => ∑ r : Fin n → ι, (∏ i, x i (r i)) * F (fun i => Pi.single (r i) 1) :=
    funext (coordinate_expansion F)
  rw [he]
  apply continuous_finsetSum
  intro r _
  apply Continuous.mul _ continuous_const
  exact continuous_finsetProd _ (fun i _ => (continuous_apply (r i)).comp (continuous_apply i))

/-- Bundle the multilinear form together with its continuity. -/
def toContinuous {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => ι → ℝ) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℝ) ℝ :=
  ⟨F, continuous F⟩

/-- The multilinear function is invariant under every permutation of its arguments. -/
def PermutationSymmetric {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => V) ℝ) : Prop :=
  ∀ x : Fin n → V, ∀ e : Equiv.Perm (Fin n), F (fun j => x (e j)) = F x

/-- Extend a permutation of the remaining slots by fixing the first slot. -/
def liftPermutation {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cons 0 (fun i => (e i).succ)
  invFun := Fin.cons 0 (fun i => (e.symm i).succ)
  left_inv i := by
    exact Fin.cases rfl (fun j => by simp only [Fin.cons_succ, Equiv.symm_apply_apply]) i
  right_inv i := by
    exact Fin.cases rfl (fun j => by simp only [Fin.cons_succ, Equiv.apply_symm_apply]) i

theorem PermutationSymmetric.curryLeft
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 1) => V) ℝ}
    (hF : PermutationSymmetric F) (a : V) : PermutationSymmetric (F.curryLeft a) := by
  intro x e
  have he : (fun j : Fin (n + 1) =>
      (Fin.cons a x : Fin (n + 1) → V) (liftPermutation e j)) =
      (Fin.cons a (fun j : Fin n => x (e j)) : Fin (n + 1) → V) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have h := hF (Fin.cons a x) (liftPermutation e)
  rw [he] at h
  exact h

theorem PermutationSymmetric.update_const
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 1) => V) ℝ}
    (hF : PermutationSymmetric F) (p x : V) (i : Fin (n + 1)) :
    F (Function.update (fun _ => p) i x) = F (Fin.cons x (fun _ => p)) := by
  have he := hF (Function.update (fun _ => p) i x) (Equiv.swap 0 i)
  change F ((Function.update (fun _ => p) i x) ∘ Equiv.swap 0 i) = _ at he
  rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right] at he
  have ht : Function.update ((fun _ : Fin (n + 1) => p) ∘ Equiv.swap 0 i) 0 x =
      Fin.cons x (fun _ : Fin n => p) := by
    funext j
    exact Fin.cases (by simp) (fun k => by simp [Function.comp_def]) j
  rw [ht] at he
  exact he.symm

theorem PermutationSymmetric.swap_first_two
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 2) => V) ℝ}
    (hF : PermutationSymmetric F) (x y : V) (H : Fin n → V) :
    F (Fin.cons x (Fin.cons y H)) = F (Fin.cons y (Fin.cons x H)) := by
  have he := hF (Fin.cons x (Fin.cons y H)) (Equiv.swap 0 1)
  change F ((Matrix.vecCons x (Matrix.vecCons y H)) ∘ Equiv.swap 0 1) = _ at he
  rw [Matrix.cons_cons_comp_swap_zero_one] at he
  exact he.symm

theorem PermutationSymmetric.rotate_first_three
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 3) => V) ℝ}
    (hF : PermutationSymmetric F) (x y h : V) (H : Fin n → V) :
    F (Fin.cons x (Fin.cons y (Fin.cons h H))) =
      F (Fin.cons h (Fin.cons x (Fin.cons y H))) := by
  calc
    _ = F (Fin.cons x (Fin.cons h (Fin.cons y H))) :=
      (hF.curryLeft x).swap_first_two y h H
    _ = _ := hF.swap_first_two x h (Fin.cons y H)

omit [DecidableEq ι] [Fintype ι] in
theorem hasDerivAt_diagonal [Finite ι] {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 1) => ι → ℝ) ℝ)
    (hF : PermutationSymmetric F) (p x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (fun _ => p + s • x))
      (((n + 1 : ℕ) : ℝ) * F (Fin.cons x (fun _ => p + t • x))) t := by
  let := Fintype.ofFinite ι
  classical
  have hcurve : HasDerivAt (fun s : ℝ => (fun _ : Fin (n + 1) => p + s • x))
      (fun _ => x) t := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const x).const_add p
  have hd := (toContinuous F).hasFDerivAt (fun _ => p + t • x)
  have he := hd.comp_hasDerivAt t hcurve
  simp only [Function.comp_def, ContinuousMultilinearMap.linearDeriv_apply] at he
  change HasDerivAt (fun s : ℝ => F (fun _ : Fin (n + 1) => p + s • x))
    (∑ i : Fin (n + 1), F (Function.update (fun _ => p + t • x) i x)) t at he
  simpa only [hF.update_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using he

omit [DecidableEq ι] [Fintype ι] in
theorem hasDerivAt_first_diagonal_derivative [Finite ι] {n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 2) => ι → ℝ) ℝ)
    (hF : PermutationSymmetric F) (p x : ι → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => ((n + 2 : ℕ) : ℝ) * F (Fin.cons x (fun _ => p + s • x)))
      (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) *
        F (Fin.cons x (Fin.cons x (fun _ => p + t • x)))) t := by
  let := Fintype.ofFinite ι
  classical
  have hd := HasDerivAt.const_mul (((n + 2 : ℕ) : ℝ))
    (hasDerivAt_diagonal (F.curryLeft x) (hF.curryLeft x) p x t)
  convert hd using 1 <;> simp only [MultilinearMap.curryLeft_apply]
  push_cast
  ring

end VolumePolynomials.MultilinearDiagonal

end
end MultilinearDiagonalDerivatives

@[expose] public section HaarBrunnMinkowski

/-! # Brunn--Minkowski for the specified Haar measure in any finite normed space

An actual continuous linear coordinate equivalence transports the theorem to
Euclidean space. The positive Haar normalization factor is carried through
the dimension root explicitly.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem haar_brunn_minkowski (hdim : finrank ℝ E ≠ 0)
    (A B : ConvexBody E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * μ.real (A : Set E) ^ ((finrank ℝ E : ℝ)⁻¹) +
      b * μ.real (B : Set E) ^ ((finrank ℝ E : ℝ)⁻¹) ≤
      μ.real (a • A + b • B : ConvexBody E) ^ ((finrank ℝ E : ℝ)⁻¹) := by
  let : MeasureSpace E := ⟨μ⟩
  let : Measure.IsAddHaarMeasure (volume : Measure E) :=
    inferInstanceAs (Measure.IsAddHaarMeasure μ)
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let C := mapBody T.toContinuousLinearMap A
  let D := mapBody T.toContinuousLinearMap B
  let c : ℝ := LinearFrame.volumeFactor T
  have hc : 0 ≤ c := NNReal.coe_nonneg _
  have hscale (K : ConvexBody E) :
      μ.real (K : Set E) = c * volume.real (mapBody T.toContinuousLinearMap K :
        Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) := by
    rw [coe_mapBody, ContinuousLinearEquiv.coe_coe]
    exact LinearFrame.realVolume_eq_factor_mul_image T (K : Set E)
  have hfin : volume (a • (C : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) +
    b • (D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))))) ≠ ⊤ := by
    simpa only [ConvexBody.coe_add, ConvexBody.coe_smul] using
      (a • C + b • D).isCompact.measure_ne_top
  have h := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le
    (E := EuclideanSpace ℝ (Fin (finrank ℝ E))) (by simpa using hdim)
    C.nonempty D.nonempty D.isCompact.measurableSet.nullMeasurableSet ha hb hfin
  have h' : a * volume.real (C : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ^
    ((finrank ℝ E : ℝ)⁻¹) +
      b * volume.real (D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ^ ((finrank ℝ E : ℝ)⁻¹) ≤
      volume.real ((a • C + b • D : ConvexBody _) :
        Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ^ ((finrank ℝ E : ℝ)⁻¹) := by
    simpa only [finrank_euclideanSpace_fin, ConvexBody.coe_add, ConvexBody.coe_smul] using h
  rw [hscale A, hscale B, hscale (a • A + b • B), mapBody_add,
    mapBody_smul, mapBody_smul]
  simp only [Real.mul_rpow hc measureReal_nonneg]
  have hmul := mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hc ((finrank ℝ E : ℝ)⁻¹))
  convert hmul using 1; simp only [C, D]; ring

end VolumePolynomials

end
end HaarBrunnMinkowski

@[expose] public section RootConcavitySecondDerivative
noncomputable section

/-!
# The differential consequence of root concavity

This is the scalar calculus step needed to obtain the diagonal mixed-volume
form's reference inequality directly from Brunn--Minkowski. All derivatives
in the hypotheses are actual derivatives of the indicated real functions.
-/

open Set

namespace VolumePolynomials

/-- The logarithmic second-derivative bound implied by positive-power
concavity. The domain is an actual open neighborhood, so no one-sided or
boundary derivative is substituted for the derivative at the reference. -/
theorem root_concave_second_derivative
    {f f' : ℝ → ℝ} {ε q B : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hpos : ∀ x ∈ Ioo (-ε) ε, 0 < f x)
    (hf : ∀ x ∈ Ioo (-ε) ε, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' B 0)
    (hc : ConcaveOn ℝ (Ioo (-ε) ε) (fun x => f x ^ q)) :
    f 0 * B ≤ (1 - q) * (f' 0) ^ 2 := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hf0 : 0 < f 0 := hpos 0 h0
  let g' : ℝ → ℝ := fun x => q * f x ^ (q - 1) * f' x
  have hderiv (x : ℝ) (hx : x ∈ Ioo (-ε) ε) :
      deriv (fun y => f y ^ q) x = g' x := by
    rw [((hf x hx).rpow_const (p := q) (Or.inl (hpos x hx).ne')).deriv]
    dsimp only [g']
    ring
  have hanti : AntitoneOn g' (Ioo (-ε) ε) := by
    have ha := hc.antitoneOn_deriv
      (fun x hx => ((hf x hx).rpow_const (p := q) (Or.inl (hpos x hx).ne')).differentiableAt)
    intro x hx y hy hxy
    rw [← hderiv x hx, ← hderiv y hy]
    exact ha hx hy hxy
  have hp : HasDerivAt (fun x => f x ^ (q - 1))
      (f' 0 * (q - 1) * f 0 ^ (q - 2)) 0 := by
    simpa only [show q - 1 - 1 = q - 2 by ring] using
      (hf 0 h0).rpow_const (p := q - 1) (Or.inl hf0.ne')
  have hgp : HasDerivAt g'
      (q * (q - 1) * f 0 ^ (q - 2) * (f' 0) ^ 2 +
        q * f 0 ^ (q - 1) * B) 0 := by
    convert (hp.const_mul q).mul hf' using 1
    ring
  have hn := hanti.derivWithin_nonpos (x := 0)
  rw [hgp.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt h0)] at hn
  have hexp : f 0 ^ (q - 1) = f 0 ^ (q - 2) * f 0 := by
    calc
      f 0 ^ (q - 1) = f 0 ^ ((q - 2) + 1) := by congr 1; ring
      _ = f 0 ^ (q - 2) * f 0 ^ (1 : ℝ) := Real.rpow_add hf0 _ _
      _ = f 0 ^ (q - 2) * f 0 := by rw [Real.rpow_one]
  rw [hexp] at hn
  have hfactor : 0 < q * f 0 ^ (q - 2) := mul_pos hq (Real.rpow_pos_of_pos hf0 _)
  have hform : q * (q - 1) * f 0 ^ (q - 2) * (f' 0) ^ 2 +
        q * (f 0 ^ (q - 2) * f 0) * B =
      (q * f 0 ^ (q - 2)) * ((q - 1) * (f' 0) ^ 2 + f 0 * B) := by ring
  rw [hform] at hn
  have hinner := nonpos_of_mul_nonpos_right hn hfactor
  linarith

/-- The normalization of first and second volume derivatives gives the
reference reverse Cauchy--Schwarz inequality in every dimension at least
two. The geometric application supplies `f` from actual volume. -/
theorem root_concavity_reference_inequality
    {d : ℕ} (hd : 2 ≤ d) {f f' : ℝ → ℝ} {ε a b c : ℝ} (hε : 0 < ε)
    (hpos : ∀ x ∈ Ioo (-ε) ε, 0 < f x)
    (hf : ∀ x ∈ Ioo (-ε) ε, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' ((d : ℝ) * ((d : ℝ) - 1) * b) 0)
    (hc : ConcaveOn ℝ (Ioo (-ε) ε) (fun x => f x ^ ((d : ℝ)⁻¹)))
    (hvalue : f 0 = c) (hfirst : f' 0 = (d : ℝ) * a) : c * b ≤ a ^ 2 := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : 0 < (d : ℝ) - 1 := by
    have htwo : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h := root_concave_second_derivative hε (inv_pos.mpr hdpos) hpos hf hf' hc
  rw [hvalue, hfirst] at h
  have hleft : c * ((d : ℝ) * ((d : ℝ) - 1) * b) =
      ((d : ℝ) * ((d : ℝ) - 1)) * (c * b) := by ring
  have hright : (1 - (d : ℝ)⁻¹) * ((d : ℝ) * a) ^ 2 =
      ((d : ℝ) * ((d : ℝ) - 1)) * a ^ 2 := by
    field_simp [ne_of_gt hdpos]
  rw [hleft, hright] at h
  exact Iff.mp (mul_le_mul_iff_of_pos_left (mul_pos hdpos hd1)) h

end VolumePolynomials

end
end RootConcavitySecondDerivative

end Papers.HeineShephard
