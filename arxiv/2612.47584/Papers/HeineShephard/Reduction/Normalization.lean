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

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Papers.HeineShephard.Reduction.ReferencePairs
public import Papers.HeineShephard.VolumePolynomial.HigherLiftFrame

namespace Papers.HeineShephard

/-! Direct placement of the planar copies and the reference segments. -/

@[expose] public section Placement
noncomputable section
open VolumePolynomials

namespace Arithmetic

variable {σ τ : Type}

/-- Place the two planar families, reference segments and central segment in three dimensions. -/
def place (B C : σ → K2) (a b : τ → ℝ) : Label σ τ → K3
  | .B i => Bplane (B i)
  | .C i => Cplane (C i)
  | .S u => ref (a u) (b u)
  | .I => central

namespace Diagram

/-- All scaled mixed-volume triples agree with the diagram table. -/
def Fits (D : Diagram σ τ ℝ) (K : Label σ τ → K3) : Prop :=
  ∀ i j k, triple (K i) (K j) (K k) = D.table i j k

/-- One planar state family realizes the heights, mixed areas, breadths and tilted pairings. -/
structure Data (D : Diagram σ τ ℝ) (Z : σ → K2) : Prop where
  h : ∀ i, D.height i = ht (Z i)
  m : ∀ i j, D.mix i j = polar (Z i) (Z j)
  w : ∀ a i, D.breadth a i = Arithmetic.breadth (Z i) (detDir (-D.label a,1-D.q))
  x : ∀ i a j, D.cross i a j = polar (Z i) (mapBody (tilt (D.label a) D.q) (Z j))

theorem placement_nonnegative {D : Diagram σ τ ℝ} {Z : σ → K2} (hq : 0 ≤ D.q)
    (hsign : 1 ≤ D.q ∨ ∀ a b, D.label a = D.label b) (h : D.Data Z) :
    D.Fits (place Z Z D.label (fun _ => D.q)) := by
  have hm : ∀ i j, D.mix i j = D.mix j i := fun i j => by rw [h.m, h.m, polar_comm]
  have hs := symmetric hm
  have hp : |D.q| = D.q := abs_of_nonneg (by linarith)
  have hr (a b : τ) : |D.q - 1| * |D.label a - D.label b| =
      (D.q - 1) * |D.label a - D.label b| := by
    rcases hsign with hq' | he
    · rw [abs_of_nonneg (sub_nonneg.mpr hq')]
    · rw [he a b, sub_self, abs_zero, mul_zero, mul_zero]
  unfold Fits
  apply Label.check_triples
  · intro i j k h'
    rw [triple_swap, hs.swap]
    exact h'
  · intro i j k h'
    rw [triple_flip, hs.flip]
    exact h'
  · exact fun _ _ _ => triple_BBB _ _ _
  · intro i j k
    simp only [place, table, triple_BBC, h.m, h.h]
  · intro i j k
    simp only [place, table, triple_BBr, hp, h.m]
  · intro i j
    simp only [place, table, central, triple_BBr, abs_one, one_mul, h.m]
  · intro i j k
    rw [triple_cycle]
    simp only [place, table, triple_CCB, h.m, h.h]
  · intro i j k
    simp only [place, table, triple_BCr, h.x]
  · intro i j
    simp only [place, table, triple_BCI, h.m]
  · intro i j k
    simp only [place, table, triple_BSS, hp, h.h]
  · intro i j
    simp only [place, table, triple_BSI, h.w]
  · exact fun _ => triple_repeated_ref _ _ _
  · exact fun _ _ _ => triple_CCC _ _ _
  · intro i j k
    simp only [place, table, triple_CCr, h.m]
  · intro i j
    simp only [place, table, central, triple_CCr, h.m]
  · intro i j k
    simp only [place, table, triple_CSS, h.h]
  · intro i j
    simp only [place, table, triple_CSI, h.w]
  · exact fun _ => triple_repeated_ref _ _ _
  · exact fun _ _ _ => triple_SSS _ _ _ _
  · intro i j
    simp only [place, table, triple_SSI, hr]
  · exact fun _ => triple_repeated_ref _ _ _
  · exact triple_repeated_ref _ _ _

theorem placement {D : Diagram σ τ ℝ} {Z : σ → K2} (hq : 1 ≤ D.q) (h : D.Data Z) :
    D.Fits (place Z Z D.label (fun _ => D.q)) := by
  exact placement_nonnegative (zero_le_one.trans hq) (Or.inl hq) h

theorem data_locus {n : ℕ} (u : Fin n ≃ Label σ τ)
    {D : Diagram σ τ ℝ} {Z : σ → K2} (hq : 1 ≤ D.q) (h : D.Data Z) :
    cubic u D.table ∈ VolumeLocus n 3 :=
  cubic_locus dim3 u _ (placement hq h)

end Diagram

end Arithmetic

end
end Placement

/-!
# A common-line frame with one-sided dimension bounds

The stabilisation argument works even if one of the two powers of the
reference variable is absent. Enlarge both hulls to their permitted dimensions.
They then meet in a line, and the same integration formula covers all cases.
-/

@[expose] public section Frame
noncomputable section
open Module

namespace Arithmetic

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem extend_dimension (H : Submodule ℝ E) {n : ℕ}
    (h : finrank ℝ H ≤ n) (hn : n ≤ finrank ℝ E) :
    ∃ H' : Submodule ℝ E, H ≤ H' ∧ finrank ℝ H' = n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨H, le_rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨U, hU, hdim⟩ := ih (by omega)
    obtain ⟨x, hx⟩ := U.exists_of_finrank_lt (by omega)
    have hx' : x ∉ U := by simpa only [one_smul] using hx 1 one_ne_zero
    exact ⟨U ⊔ Submodule.span ℝ {x}, hU.trans le_sup_left,
      (Submodule.finrank_sup_span_singleton hx').trans (congrArg Nat.succ hdim)⟩

theorem straight_line (D : Submodule ℝ E) {n : ℕ} (hE : finrank ℝ E = n + 1)
    (hD : finrank ℝ D = 1) :
    ∃ e : E ≃ₗ[ℝ] ℝ × (Fin n → ℝ), ∀ x ∈ D, (e x).2 = 0 := by
  obtain ⟨B, hB⟩ := Submodule.exists_isCompl D
  have hB' := Submodule.finrank_add_eq_of_isCompl hB
  have hdim : finrank ℝ B = n := by omega
  let a : D ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq D ℝ (by simpa using hD)
  let b : B ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofFinrankEq B _ (by simpa using hdim)
  refine ⟨(D.prodEquivOfIsCompl B hB).symm.trans (a.prodCongr b), ?_⟩
  intro x hx
  change b ((D.prodEquivOfIsCompl B hB).symm ((⟨x, hx⟩ : D) : E)).2 = 0
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  exact map_zero _

end

end Arithmetic

end
end Frame

@[expose] public section CommonFrame
noncomputable section
open Module VolumePolynomials

namespace Arithmetic

/-- Two subspaces of dimensions at most `d+1` and `k+1` spanning an
ambient space of dimension `d+k+1` can be put in the two standard
coordinate planes intersecting in the first coordinate axis. -/
theorem common_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d k : ℕ} (hE : finrank ℝ E = d + 1 + k)
    (W H : Submodule ℝ E) (hW : finrank ℝ W ≤ d + 1) (hH : finrank ℝ H ≤ k + 1)
    (htop : H ⊔ W = ⊤) :
    ∃ T : E ≃L[ℝ] (ℝ × Space d × Space k),
      (∀ x ∈ W, (T x).2.2 = 0) ∧ (∀ x ∈ H, (T x).2.1 = 0) := by
  obtain ⟨V, hWV, hV⟩ := extend_dimension W hW (by omega)
  obtain ⟨G, hHG, hG⟩ := extend_dimension H hH (by omega)
  have hGV : G ⊔ V = ⊤ := top_unique (htop ▸ sup_le_sup hHG hWV : ⊤ ≤ G ⊔ V)
  have hline : finrank ℝ (G ⊓ V : Submodule ℝ E) = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq G V
    rw [hGV, finrank_top] at h
    omega
  obtain ⟨U, hUG, hVU, _⟩ := HigherLift.exists_complement_inside G V hGV
  have hdim : finrank ℝ U = k := by
    have h := Submodule.finrank_add_eq_of_isCompl hVU
    omega
  let D := (G ⊓ V).comap V.subtype
  have hD : finrank ℝ D = 1 :=
    (Submodule.comapSubtypeEquivOfLe (show G ⊓ V ≤ V from inf_le_right)).finrank_eq.trans hline
  obtain ⟨a, ha⟩ := straight_line D hV hD
  let b : U ≃ₗ[ℝ] Space k := LinearEquiv.ofFinrankEq U _ (by simpa [Space] using hdim)
  let q := (V.prodEquivOfIsCompl U hVU).symm
  let T := (q.trans (a.prodCongr b)).trans (LinearEquiv.prodAssoc ℝ ℝ (Space d) (Space k))
  refine ⟨T.toContinuousLinearEquiv, ?_, ?_⟩
  · intro x hx
    change b ((V.prodEquivOfIsCompl U hVU).symm ((⟨x, hWV hx⟩ : V) : E)).2 = 0
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    exact map_zero _
  · intro x hx
    change (a (q x).1).2 = 0
    apply ha
    have heq : ((q x).1 : E) + ((q x).2 : E) = x :=
      (V.prodEquivOfIsCompl U hVU).apply_symm_apply x
    refine ⟨?_, (q x).1.property⟩
    change ((q x).1 : E) ∈ G
    rw [eq_sub_of_add_eq heq]
    exact G.sub_mem (hHG hx) (hUG (q x).2.property)

end Arithmetic

end
end CommonFrame

/-! Zero triples within the two groups and one positive cross triple
force a common-line frame in three dimensions. -/

@[expose] public section GroupFrame
noncomputable section

open Module VolumePolynomials VolumePolynomials.Holonomy MeasureTheory

namespace Arithmetic

/-- Linear identification of the three coordinate factors with real three-space. -/
def unbox : (ℝ × Space 1 × Space 1) ≃ₗ[ℝ] P3 where
  toFun x := ![x.1, x.2.1 0, x.2.2 0]
  invFun y := (y 0, (fun _ => y 1), (fun _ => y 2))
  left_inv x := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv y := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

theorem Bplane_of_range {K : K3} (h : ∀ x ∈ K, x 1 = 0) :
    ∃ B : K2, K = Bplane B := by
  refine ⟨mapBody (along 1 0) K, ?_⟩
  rw [Bplane, mapBody_comp]
  apply ConvexBody.ext
  rw [coe_mapBody]
  symm
  have he (x : P3) (hx : x ∈ K) : embedXZ (along 1 0 x) = x := by
    ext i
    fin_cases i <;> simp [embedXZ, along_y, h x hx]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change embedXZ (along 1 0 x) ∈ K
    rwa [he x hx]
  · exact fun x hx => ⟨x,hx,he x hx⟩

theorem Cplane_of_range {K : K3} (h : ∀ x ∈ K, x 2 = 0) :
    ∃ C : K2, K = Cplane C := by
  refine ⟨mapBody (along 2 0) K, ?_⟩
  rw [Cplane, mapBody_comp]
  apply ConvexBody.ext
  rw [coe_mapBody]
  symm
  have he (x : P3) (hx : x ∈ K) : embedXY (along 2 0 x) = x := by
    ext i
    fin_cases i <;> simp [embedXY, along_z, h x hx]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change embedXY (along 2 0 x) ∈ K
    rwa [he x hx]
  · exact fun x hx => ⟨x,hx,he x hx⟩

variable {σ : Type} [Fintype σ]

theorem group_rank {K : σ → K3} (h₀ : ∀ i, (0 : P3) ∈ K i)
    (h : ∀ i j k, triple (K i) (K j) (K k) = 0) :
    finrank ℝ (linearHull (∑ i, K i)) ≤ 2 := by
  have hv : triple (∑ i, K i) (∑ i, K i) (∑ i, K i) = 0 := by
    simp only [triple_sum₁, triple_sum₂, triple_sum₃, h, Finset.sum_const_zero]
  rw [triple_diag dim3] at hv
  have hz : bodyVolume (∑ i, K i) = 0 := (mul_eq_zero.mp hv).resolve_left (by norm_num)
  have hn := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_sum_body _ h₀)).mp hz
  have hh := Submodule.finrank_lt hn
  rw [dim3] at hh
  exact Nat.le_of_lt_succ hh

theorem sum_full {K L : K3} (h : 0 < triple K K L) :
    0 < bodyVolume (K+L) := by
  have ht : 0 < triple (K+L) (K+L) (K+L) := by
    rw [triple_add₁, triple_add₂ K, triple_add₃ K K]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (triple_nonneg _ _ _) h)
        (triple_nonneg _ _ _)) (triple_nonneg _ _ _)
  rw [triple_diag dim3] at ht
  exact pos_of_mul_pos_right ht (by norm_num)

omit [Fintype σ] in
theorem group_frame [Finite σ] {B C : σ → K3} (hB : ∀ i, (0 : P3) ∈ B i)
    (hC : ∀ i, (0 : P3) ∈ C i)
    (hBB : ∀ i j k, triple (B i) (B j) (B k) = 0)
    (hCC : ∀ i j k, triple (C i) (C j) (C k) = 0)
    {a : σ} (hp : 0 < triple (B a) (B a) (C a)) :
    ∃ T : P3 ≃L[ℝ] P3, (∀ i, ∀ x ∈ B i, T x 1 = 0) ∧
      (∀ i, ∀ x ∈ C i, T x 2 = 0) := by
  let := Fintype.ofFinite σ
  have hfull := (bodyVolume_pos_iff_linearHull_eq_top
    (zero_mem_body_add (hB a) (hC a))).mp (sum_full hp)
  rw [linearHull_add (hB a) (hC a)] at hfull
  have ht : linearHull (∑ i, B i) ⊔ linearHull (∑ i, C i) = ⊤ := by
    apply top_unique
    rw [← hfull]
    exact sup_le_sup (linearHull_mono (body_le_sum_of_zero_mem B hB a))
      (linearHull_mono (body_le_sum_of_zero_mem C hC a))
  obtain ⟨T,hT,hU⟩ := common_frame (d := 1) (k := 1) dim3 _ _
    (group_rank hC hCC) (group_rank hB hBB) ht
  refine ⟨T.trans unbox.toContinuousLinearEquiv, ?_, ?_⟩
  · intro i x hx
    exact congrFun (hU x (mem_linearHull (body_le_sum_of_zero_mem B hB i hx))) 0
  · intro i x hx
    exact congrFun (hT x (mem_linearHull (body_le_sum_of_zero_mem C hC i hx))) 0

end Arithmetic

end
end GroupFrame

/-! Coordinate changes preserving both standard planes. -/

@[expose] public section Adjustment
noncomputable section

open VolumePolynomials VolumePolynomials.Holonomy MeasureTheory

namespace Arithmetic

/-- Linear shear of the first coordinate with independent rescaling of the other two. -/
def adjust (r s t c d : ℝ) : P3 →L[ℝ] P3 where
  toFun x := ![r*x 0 + s*x 1 + t*x 2, c*x 1, d*x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' k x := by ext i; fin_cases i <;> simp <;> ring
  cont := by
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

theorem adjust_apply (r s t c d : ℝ) (x : P3) :
    adjust r s t c d x = ![r*x 0 + s*x 1 + t*x 2, c*x 1, d*x 2] := rfl

theorem adjust_det (r s t c d : ℝ) :
    LinearMap.det (adjust r s t c d).toLinearMap = r*c*d := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, adjust_apply]
  norm_num [Pi.single_apply]

theorem volume_endomorphism (T : P3 →L[ℝ] P3) (K : K3) :
    volume.real (mapBody T K : Set P3) = |LinearMap.det T.toLinearMap| *
      volume.real (K : Set P3) := by
  change volume.real (T.toLinearMap '' (K : Set P3)) = _
  simp only [measureReal_def]
  rw [Measure.addHaar_image_linearMap volume T.toLinearMap _, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

theorem triple_endomorphism (T : P3 →L[ℝ] P3) (K L M : K3) :
    triple (mapBody T K) (mapBody T L) (mapBody T M) =
      |LinearMap.det T.toLinearMap| * triple K L M := by
  rw [triple_difference dim3, triple_difference dim3]
  simp only [← mapBody_add, volume_endomorphism]
  ring

theorem triple_adjust (r s t c d : ℝ) (K L M : K3) :
    triple (mapBody (adjust r s t c d) K) (mapBody (adjust r s t c d) L)
      (mapBody (adjust r s t c d) M) = |r*c*d| * triple K L M := by
  rw [triple_endomorphism, adjust_det]

/-- The x scale absorbs the Haar factor. The y and z scales and one
shear send the transverse reference to (0,-1,1). -/
theorem adjust_central {v : P3} (h₁ : v 1 ≠ 0) (h₂ : v 2 ≠ 0)
    {J : ℝ} (hJ : 0 < J) :
    ∃ T : P3 →L[ℝ] P3, T v = refVec 0 1 ∧
      (∀ x, x 1 = 0 → T x 1 = 0) ∧ (∀ x, x 2 = 0 → T x 2 = 0) ∧
      (∀ K L M, triple (mapBody T K) (mapBody T L) (mapBody T M) = J * triple K L M) := by
  let r := J * v 1 * v 2
  let t := -(r * v 0) / v 2
  let c := -(1 / v 1)
  let d := 1 / v 2
  have he : r*c*d = -J := by
    unfold r c d
    field_simp
  refine ⟨adjust r 0 t c d, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [adjust_apply, refVec,t,c,d] <;> field_simp; ring
  · intro x hx
    simp [adjust_apply,hx]
  · intro x hx
    simp [adjust_apply,hx]
  · intro K L M
    rw [triple_adjust, he, abs_neg, abs_of_pos hJ]

end Arithmetic

end
end Adjustment

/-! The centered cubic realization in the common-line frame, with
the Haar factor kept explicit. -/

@[expose] public section ScaledFrame
noncomputable section

open VolumePolynomials MeasureTheory

namespace Arithmetic

variable {σ τ : Type}

/-- Place the planar families and the specified reference vectors as a labelled body tuple. -/
def layout (B C : σ → K2) (w : τ → P3) (v : P3) : Label σ τ → K3
  | .B i => Bplane (B i)
  | .C i => Cplane (C i)
  | .S a => spoke (w a)
  | .I => spoke v

theorem triple_of_translated {ι : Type*} {K L : ι → K3}
    (h : ∀ i, ∃ v, K i = translateBody v (L i)) (i j k : ι) :
    triple (K i) (K j) (K k) = triple (L i) (L j) (L k) := by
  obtain ⟨u,hu⟩ := h i
  obtain ⟨v,hv⟩ := h j
  obtain ⟨w,hw⟩ := h k
  rw [hu,hv,hw,triple_translations]

namespace Diagram

variable {D : Diagram σ τ ℝ}

theorem scaled_frame [Finite σ] {n : ℕ} (u : Fin n ≃ Label σ τ)
    (hm : ∀ i j, D.mix i j = D.mix j i) {r : σ} (hp : 0 < D.mix r r)
    (hh : 0 < D.height r) (h : cubic u D.table ∈ VolumeLocus n 3) :
    ∃ J : ℝ, 0 < J ∧ ∃ (B C : σ → K2) (w : τ → P3) (v : P3), ∀ i j k,
      J * triple (layout B C w v i) (layout B C w v j) (layout B C w v k) = D.table i j k := by
  let := Fintype.ofFinite σ
  have hv : 0 < D.table (.B r) (.B r) (.C r) := mul_pos hp hh
  obtain ⟨K,h₀,hT,hs⟩ := centered_cubic u (symmetric hm) hv h
  have hB (i j k : σ) : triple (K (.B i)) (K (.B j)) (K (.B k)) = 0 :=
    hT _ _ _
  have hC (i j k : σ) : triple (K (.C i)) (K (.C j)) (K (.C k)) = 0 :=
    hT _ _ _
  have hBC : 0 < triple (K (.B r)) (K (.B r)) (K (.C r)) := by rw [hT]; exact hv
  obtain ⟨T,hTB,hTC⟩ := group_frame (B := fun i => K (.B i)) (C := fun i => K (.C i))
    (fun _ => h₀ _) (fun _ => h₀ _) hB hC hBC
  let L := fun i => mapBody T.toContinuousLinearMap (K i)
  have hb (i : σ) : ∃ B, L (.B i) = Bplane B := by
    apply Bplane_of_range
    rintro _ ⟨x,hx,rfl⟩
    exact hTB _ _ hx
  have hc (i : σ) : ∃ C, L (.C i) = Cplane C := by
    apply Cplane_of_range
    rintro _ ⟨x,hx,rfl⟩
    exact hTC _ _ hx
  have href (i : Label σ τ) (hi : ∀ j, D.table i i j = 0) :
      ∃ v p, L i = translateBody p (spoke v) := by
    obtain ⟨a,b,he⟩ := hs i hi
    refine ⟨T b - T a,T a,?_⟩
    rw [show L i = mapBody T.toContinuousLinearMap (K i) from rfl, he, map_segmentBody]
    exact spoke_origin _ _
  choose B hB' using hb
  choose C hC' using hc
  choose w p hS' using fun a => href (.S a) (D.repeated_S a)
  obtain ⟨v,q,hI'⟩ := href .I D.repeated_I
  have he (i : Label σ τ) : ∃ x, L i = translateBody x (layout B C w v i) := by
    cases i with
    | B i => exact ⟨0, by rw [translateBody_zero]; exact hB' i⟩
    | C i => exact ⟨0, by rw [translateBody_zero]; exact hC' i⟩
    | S a => exact ⟨p a,hS' a⟩
    | I => exact ⟨q,hI'⟩
  refine ⟨LinearFrame.volumeFactor T, ?_, B,C,w,v,?_⟩
  · exact_mod_cast LinearFrame.volumeFactor_pos T
  intro i j k
  rw [← triple_of_translated he]
  exact (triple_frame dim3 T _ _ _).symm.trans (hT i j k)

end Diagram

end Arithmetic

end
end ScaledFrame

/-! Normalizing the transverse segment and the two coordinates of all
remaining reference segments from the repeated planar coefficients. -/

@[expose] public section Normalization
noncomputable section

open VolumePolynomials VolumePolynomials.Holonomy

namespace Arithmetic

variable {σ τ : Type}

theorem layout_map (B C : σ → K2) (w : τ → P3) (v : P3)
    (T : P3 →L[ℝ] P3)
    (h₁ : ∀ x : P3, x 1 = 0 → T x 1 = 0)
    (h₂ : ∀ x : P3, x 2 = 0 → T x 2 = 0) :
    ∃ B' C' : σ → K2, ∀ i,
      mapBody T (layout B C w v i) = layout B' C' (T ∘ w) (T v) i := by
  have hb (i : σ) : ∃ X, mapBody T (Bplane (B i)) = Bplane X := by
    apply Bplane_of_range
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact h₁ _ rfl
  have hc (i : σ) : ∃ X, mapBody T (Cplane (C i)) = Cplane X := by
    apply Cplane_of_range
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact h₂ _ rfl
  choose B' hB' using hb
  choose C' hC' using hc
  refine ⟨B',C',?_⟩
  intro i
  cases i with
  | B i => exact hB' i
  | C i => exact hC' i
  | S a => exact spoke_image _ _
  | I => exact spoke_image _ _

theorem spoke_upward {v : P3} (h : |v 2| = 1) :
    ∃ (a b : ℝ) (p : P3), spoke v = translateBody p (ref a b) ∧ |b| = |v 1| := by
  rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp h with h|h
  · have he : v = refVec (-v 0) (-v 1) := by
      ext i
      fin_cases i <;> simp [refVec,h]
    exact ⟨-v 0,-v 1,0,by rw [translateBody_zero, ref]; exact congrArg spoke he,abs_neg _⟩
  · have he : v = -refVec (v 0) (v 1) := by
      ext i
      fin_cases i <;> simp [refVec,h]
    exact ⟨v 0,v 1,-refVec (v 0) (v 1),(congrArg spoke he).trans (spoke_neg _),rfl⟩

theorem layout_place (B C : σ → K2) (a b : τ → ℝ) :
    layout B C (fun i => refVec (a i) (b i)) (refVec 0 1) = place B C a b := by
  funext i
  cases i <;> rfl

namespace Diagram

variable {D : Diagram σ τ ℝ}

theorem central_frame [Finite σ] {n : ℕ} (u : Fin n ≃ Label σ τ)
    (hm : ∀ i j, D.mix i j = D.mix j i) {r : σ} (hp : 0 < D.mix r r)
    (hh : 0 < D.height r) (h : cubic u D.table ∈ VolumeLocus n 3) :
    ∃ (B C : σ → K2) (w : τ → P3), D.Fits (layout B C w (refVec 0 1)) := by
  let := Fintype.ofFinite σ
  obtain ⟨J,hJ,B,C,w,v,hv⟩ := scaled_frame u hm hp hh h
  have hB : J * triple (Bplane (B r)) (Bplane (B r)) (spoke v) = D.mix r r :=
    hv (.B r) (.B r) .I
  have hC : J * triple (Cplane (C r)) (Cplane (C r)) (spoke v) = D.mix r r :=
    hv (.C r) (.C r) .I
  have h₁ : v 1 ≠ 0 := by
    intro hz
    rw [triple_BBs,hz,abs_zero,zero_mul,mul_zero] at hB
    exact hp.ne hB
  have h₂ : v 2 ≠ 0 := by
    intro hz
    rw [triple_CCs,hz,abs_zero,zero_mul,mul_zero] at hC
    exact hp.ne hC
  obtain ⟨T,hT,hT₁,hT₂,hvol⟩ := adjust_central h₁ h₂ hJ
  obtain ⟨B',C',hx⟩ := layout_map B C w v T hT₁ hT₂
  rw [hT] at hx
  refine ⟨B', C', T ∘ w, ?_⟩
  intro i j k
  rw [← hx, ← hx, ← hx, hvol, hv]

theorem normalized [Finite σ] {n : ℕ} (u : Fin n ≃ Label σ τ)
    (hm : ∀ i j, D.mix i j = D.mix j i) {r : σ} (hp : 0 < D.mix r r)
    (hh : 0 < D.height r) (h : cubic u D.table ∈ VolumeLocus n 3) :
    ∃ (B C : σ → K2) (a b : τ → ℝ), D.Fits (place B C a b) ∧ ∀ l, |b l| = D.q := by
  let := Fintype.ofFinite σ
  obtain ⟨B,C,w,hf⟩ := central_frame u hm hp hh h
  have hB : triple (Bplane (B r)) (Bplane (B r)) (ref 0 1) = D.mix r r :=
    hf (.B r) (.B r) .I
  have hC : triple (Cplane (C r)) (Cplane (C r)) (ref 0 1) = D.mix r r :=
    hf (.C r) (.C r) .I
  rw [triple_BBr,abs_one,one_mul] at hB
  rw [triple_CCr] at hC
  have h₁ (l : τ) : |w l 1| = D.q := by
    have hx : triple (Bplane (B r)) (Bplane (B r)) (spoke (w l)) = D.q * D.mix r r :=
      hf (.B r) (.B r) (.S l)
    rw [triple_BBs, hB] at hx
    exact mul_right_cancel₀ hp.ne' hx
  have h₂ (l : τ) : |w l 2| = 1 := by
    have hx : triple (Cplane (C r)) (Cplane (C r)) (spoke (w l)) = D.mix r r :=
      hf (.C r) (.C r) (.S l)
    rw [triple_CCs, hC] at hx
    exact mul_right_cancel₀ hp.ne' (hx.trans (one_mul _).symm)
  choose a b p h' using fun l => spoke_upward (h₂ l)
  have he (i : Label σ τ) :
      ∃ x, layout B C w (refVec 0 1) i = translateBody x (place B C a b i) := by
    cases i with
    | B i => exact ⟨0,(translateBody_zero _).symm⟩
    | C i => exact ⟨0,(translateBody_zero _).symm⟩
    | S l => exact ⟨p l,(h' l).1⟩
    | I => exact ⟨0,(translateBody_zero _).symm⟩
  exact ⟨B,C,a,b,fun i j k => (triple_of_translated he i j k).symm.trans (hf i j k),
    fun l => (h' l).2.trans (h₁ l)⟩

end Diagram

end Arithmetic

end
end Normalization

end Papers.HeineShephard
