/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalBulkExterior
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic

/-! # The two diagonal block traces of the sample bulk resolvent above one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Set Filter
open scoped Topology MatrixOrder

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

/-- The sample bulk pencil tB₀−C₀, with both penalties and the Gram divisor fixed. -/
noncomputable def bulkShiftedPencil (n : ℕ) (Z : Matrix (Fin r) I ℝ)
    (x y t : ℝ) : M :=
  let S := bulkGram n Z
  t • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y - ridgeCrossMatrix S

/-- The normalized trace on the coordinates f of the inverse bulk pencil tB₀−C₀.
The choices Sum.inl and Sum.inr give the two traces in the bulk Dyson equations. -/
noncomputable def bulkResolventTrace (n : ℕ) (Z : Matrix (Fin r) I ℝ)
    (x y : ℝ) {m : ℕ} (f : Fin m → I) (t : ℝ) : ℝ :=
  (((bulkShiftedPencil n Z x y t)⁻¹).submatrix f f).trace / n

/-- Both marginal block traces, with the original divisor n also for contrast rows. -/
noncomputable def bulkResolventTraces (n : ℕ) (Z : Matrix (Fin r) I ℝ)
    (x y t : ℝ) : ℝ × ℝ :=
  (bulkResolventTrace n Z x y Sum.inl t, bulkResolventTrace n Z x y Sum.inr t)

-- Taking the two Schur complements of the same block matrix reverses the inverse order.
private theorem inverse_antitone {A B : M} (ha : A.PosDef) (hb : B.PosDef) (h : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  let _ := hb.isUnit.invertible
  let _ := ha.inv.isUnit.invertible
  have hblock := (PosDef.fromBlocks₂₂ B (1 : M) ha.inv).2 (by
    simpa only [conjTranspose_one, one_mul, mul_one,
      nonsing_inv_nonsing_inv A (A.isUnit_iff_isUnit_det.mp ha.isUnit)] using (Matrix.le_iff.mp h))
  simpa only [conjTranspose_one, one_mul, mul_one, Matrix.le_iff] using
    (PosDef.fromBlocks₁₁ (1 : M) A⁻¹ hb).1 hblock

private theorem inverse_smul {A : M} {a : ℝ} (hA : A.PosDef) (ha : 0 < a) :
    (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
  let _ := invertibleOfNonzero ha.ne'
  rw [Matrix.inv_smul A a (A.isUnit_iff_isUnit_det.mp hA.isUnit), invOf_eq_inv]

private theorem scaled_inverse_order {A B : M} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a • A ≤ b • B) :
    a • B⁻¹ ≤ b • A⁻¹ := by
  have hi := inverse_antitone (hA.smul ha) (hB.smul hb) h
  rw [inverse_smul hA ha, inverse_smul hB hb] at hi
  have hs := smul_le_smul_of_nonneg_left hi (mul_pos ha hb).le
  simpa only [smul_smul, show a*b*b⁻¹ = a by field_simp,
    show a*b*a⁻¹ = b by field_simp] using hs

private noncomputable def meanDiag {m : ℕ} (n : ℕ) (f : Fin m → I) (A : M) : ℝ :=
  (A.submatrix f f).trace / n

private theorem meanDiag_mono {m : ℕ} (n : ℕ) (f : Fin m → I) {A B : M} (h : A ≤ B) :
    meanDiag n f A ≤ meanDiag n f B := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Finset.sum_le_sum
  intro i _
  have hd := (Matrix.le_iff.mp h).diag_nonneg (i := f i)
  exact sub_nonneg.mp hd

private theorem meanDiag_smul {m : ℕ} (n : ℕ) (f : Fin m → I) (a : ℝ) (A : M) :
    meanDiag n f (a • A) = a * meanDiag n f A := by
  change (∑ i, a * A (f i) (f i)) / (n : ℝ) = a * ((∑ i, A (f i) (f i)) / n)
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem meanDiag_one {m : ℕ} (n : ℕ) (f : Fin m → I) :
    meanDiag n f 1 = (m : ℝ) / n := by simp [meanDiag, trace, Matrix.diag, Matrix.submatrix]

/-- Uniform size and one-sided Lipschitz bounds for either block trace on t ≥ 1+δ.
The trace decreases in t. Only m/n, the lower penalty bound ℓ, and δ enter the bounds. -/
theorem bulkResolventTrace_bounds (n : ℕ) (Z : Matrix (Fin r) I ℝ) {m : ℕ} (f : Fin m → I)
    {x y ℓ δ : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hδ : 0 < δ) :
    let u := bulkResolventTrace n Z x y f
    let U := ((m : ℝ)/n) / (ℓ*δ)
    (∀ t ≥ 1+δ, 0 ≤ u t ∧ u t ≤ U) ∧
      ∀ s ≥ 1+δ, ∀ t ≥ s, 0 ≤ u s-u t ∧ u s-u t ≤ (U/δ)*(t-s) := by
  intro u U
  let S := bulkGram n Z
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let C := ridgeCrossMatrix S
  let H (t : ℝ) := t • B - C
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self Z).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  have hB : ℓ • 1 ≤ B := ridgeMatrix_lower_bound _ _ (hS.submatrix Sum.inl) (hS.submatrix Sum.inr) hx hy
  have hB₀ : 0 ≤ B := (smul_nonneg hℓ.le (zero_le_one : (0 : M) ≤ 1)).trans hB
  have hBC : 0 ≤ B-C := (ridgeMatrix_add_sub_cross_posDef S hS
    (hℓ.trans_le hx) (hℓ.trans_le hy)).2.posSemidef.nonneg
  have floorB {t : ℝ} (ht : 1+δ ≤ t) : δ • B ≤ H t := by
    apply sub_nonneg.mp
    have hsplit : H t - δ • B = (t-1-δ) • B + (B-C) := by dsimp [H]; module
    rw [hsplit]
    exact add_nonneg (smul_nonneg (by linarith only [ht]) hB₀) hBC
  have low {t : ℝ} (ht : 1+δ ≤ t) : (ℓ*δ) • (1 : M) ≤ H t := by
    have h := smul_le_smul_of_nonneg_left hB hδ.le
    rw [smul_smul, mul_comm δ ℓ] at h
    exact h.trans (floorB ht)
  have hpos {t : ℝ} (ht : 1+δ ≤ t) : (H t).PosDef :=
    (posDef_and_inverse_norm_of_lower_bound _ (mul_pos hℓ hδ) (low ht)).1
  have size (t : ℝ) (ht : 1+δ ≤ t) : 0 ≤ u t ∧ u t ≤ U := by
    change 0 ≤ meanDiag n f (H t)⁻¹ ∧ meanDiag n f (H t)⁻¹ ≤ U
    have hi := inverse_antitone (PosDef.one.smul (mul_pos hℓ hδ)) (hpos ht) (low ht)
    rw [inverse_smul PosDef.one (mul_pos hℓ hδ), inv_one] at hi
    refine ⟨div_nonneg (((hpos ht).inv.posSemidef.submatrix f).trace_nonneg) (Nat.cast_nonneg n), ?_⟩
    have ht' := meanDiag_mono n f hi
    rw [meanDiag_smul, meanDiag_one] at ht'
    exact ht'.trans_eq (by dsimp [U]; ring)
  refine ⟨size, ?_⟩
  intro s hs t hst
  have ht := hs.trans hst
  have hd := sub_nonneg.mpr hst
  have diff : H t - H s = (t-s) • B := by dsimp [H]; module
  have hmono : H s ≤ H t := by
    apply sub_nonneg.mp
    rw [diff]
    exact smul_nonneg hd hB₀
  have ratio : δ • H t ≤ (δ+(t-s)) • H s := by
    have h := smul_le_smul_of_nonneg_left (floorB hs) hd
    apply sub_nonneg.mp
    have eq' : (δ+(t-s)) • H s - δ • H t = (t-s) • H s - (t-s) • (δ • B) := by
      dsimp [H]; module
    rw [eq']
    exact sub_nonneg.mpr h
  have invRatio := scaled_inverse_order (hpos ht) (hpos hs) hδ (add_pos_of_pos_of_nonneg hδ hd) ratio
  have hr := meanDiag_mono n f invRatio
  rw [meanDiag_smul, meanDiag_smul] at hr
  change δ*u s ≤ (δ+(t-s))*u t at hr
  refine ⟨sub_nonneg.mpr (meanDiag_mono n f (inverse_antitone (hpos hs) (hpos ht) hmono)), ?_⟩
  have hr' : u s-u t ≤ ((t-s)*U)/δ := (le_div_iff₀ hδ).2 (by
    nlinarith only [hr, mul_le_mul_of_nonneg_left (size t ht).2 hd])
  exact hr'.trans_eq (by ring)

-- Use the supremum metric on pairs, so the same subsequence works for both views.
private theorem compact_pair_family {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (F : ℕ → X → ℝ × ℝ) {U L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ i z, F i z ∈ Icc (0,0) (U,U))
    (hl : ∀ s t i, dist (F i s) (F i t) ≤ L * dist s t) :
    UniformEquicontinuous F ∧ ∃ (φ : ℕ → ℕ) (f : X → ℝ × ℝ),
      StrictMono φ ∧ Continuous f ∧ TendstoUniformly (fun i ↦ F (φ i)) f atTop := by
  have hzero : Tendsto (fun d : ℝ ↦ L*d) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun d : ℝ ↦ L*d) := by fun_prop
    simpa only [mul_zero] using hc.tendsto 0
  have he := Metric.uniformEquicontinuous_of_continuity_modulus _ hzero F hl
  let G (i : ℕ) : BoundedContinuousFunction X (ℝ × ℝ) := BoundedContinuousFunction.mkOfCompact
    ⟨F i, (show LipschitzWith ⟨L,hL⟩ (F i) from
      LipschitzWith.of_dist_le_mul fun s t ↦ hl s t i).continuous⟩
  have he' : Equicontinuous ((↑) : range G → X → ℝ × ℝ) := by
    apply (Metric.uniformEquicontinuous_of_continuity_modulus _ hzero _ ?_).equicontinuous
    rintro s t ⟨_,i,rfl⟩
    exact hl s t i
  have hcompact := BoundedContinuousFunction.arzela_ascoli (Icc (0,0) (U,U)) isCompact_Icc
    (range G) (by rintro _ z ⟨i,rfl⟩; exact hb i z) he'
  obtain ⟨f, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun i ↦ subset_closure (mem_range_self (f := G) i))
  exact ⟨he, φ, f, hφ, f.continuous, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim⟩

/-- On a fixed compact interval [a,b] above one, uniformly bounded view-to-sample
ratios give uniform equicontinuity and simultaneous uniform subsequential convergence
of the two block traces, for arbitrary data and any number of contrast rows. -/
theorem bulkResolventTraces_compact_interval {p q r n : ℕ → ℕ}
    (Z : ∀ k, Matrix (Fin (r k)) (Fin (p k) ⊕ Fin (q k)) ℝ)
    {x y ℓ a b D : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ha : 1 < a)
    (hp : ∀ k, (p k : ℝ)/n k ≤ D) (hq : ∀ k, (q k : ℝ)/n k ≤ D) :
    let F := fun k (t : Icc a b) ↦ bulkResolventTraces (n k) (Z k) x y t
    UniformEquicontinuous F ∧ ∃ (φ : ℕ → ℕ) (f : Icc a b → ℝ × ℝ),
      StrictMono φ ∧ Continuous f ∧ TendstoUniformly (fun i ↦ F (φ i)) f atTop := by
  intro F
  let δ := a-1
  have hδ : 0 < δ := sub_pos.mpr ha
  let U := D/(ℓ*δ)
  have hD : 0 ≤ D := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hp 0)
  have hU : 0 ≤ U := div_nonneg hD (mul_pos hℓ hδ).le
  have onI (t : Icc a b) : 1+δ ≤ (t : ℝ) := by dsimp [δ]; linarith only [t.property.1]
  have block (k : ℕ) {m : ℕ} (j : Fin m → Fin (p k) ⊕ Fin (q k)) (hm : (m : ℝ)/n k ≤ D) :
      let u := bulkResolventTrace (n k) (Z k) x y j
      (∀ t : Icc a b, 0 ≤ u t ∧ u t ≤ U) ∧
      ∀ s t : Icc a b, dist (u s) (u t) ≤ (U/δ)*dist s t := by
    intro u
    obtain ⟨hsize, hstep⟩ := bulkResolventTrace_bounds (n k) (Z k) j hℓ hx hy hδ
    have hub := div_le_div_of_nonneg_right hm (mul_pos hℓ hδ).le
    have step (s t : Icc a b) (hst : (s : ℝ) ≤ t) :
        dist (u s) (u t) ≤ (U/δ)*dist s t := by
      obtain ⟨hm', hl⟩ := hstep s (onI s) t hst
      change |u s-u t| ≤ (U/δ)*|(s : ℝ)-t|
      rw [abs_of_nonneg hm', abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      exact hl.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hub hδ.le)
        (sub_nonneg.mpr hst))
    refine ⟨fun t ↦ ⟨(hsize t (onI t)).1, ((hsize t (onI t)).2).trans hub⟩, ?_⟩
    intro s t
    rcases le_total (s : ℝ) t with h | h
    · exact step s t h
    · simpa only [dist_comm (u t) (u s), dist_comm t s] using step t s h
  apply compact_pair_family F (U := U) (L := U/δ) (div_nonneg hU hδ.le)
  · intro k t
    obtain ⟨hx₀,hx₁⟩ := (block k Sum.inl (hp k)).1 t
    obtain ⟨hy₀,hy₁⟩ := (block k Sum.inr (hq k)).1 t
    exact ⟨⟨hx₀,hy₀⟩,hx₁,hy₁⟩
  · intro s t k
    exact max_le ((block k Sum.inl (hp k)).2 s t) ((block k Sum.inr (hq k)).2 s t)

/-- Restoring row i adds a matrix that factors through its two view scores.
The retained data matrix is formed by deleting the row with Fin.succAbove. -/
theorem bulkShiftedPencil_restore_row (n : ℕ) (Z : Matrix (Fin (r+1)) I ℝ)
    (i : Fin (r+1)) (x y t : ℝ) :
    let Z' := Z.submatrix i.succAbove id
    let U := (scoreMap (Z i ∘ Sum.inl) (Z i ∘ Sum.inr))ᵀ
    bulkShiftedPencil n Z x y t = bulkShiftedPencil n Z' x y t +
      U * ((n : ℝ)⁻¹ • deletionScoreMatrix t) * Uᵀ := by
  intro Z' U
  have hg (a b : I) : bulkGram n Z a b = bulkGram n Z' a b + (n : ℝ)⁻¹*(Z i a*Z i b) := by
    change (n : ℝ)⁻¹*(∑ j, Z j a*Z j b) =
      (n : ℝ)⁻¹*(∑ j, Z (i.succAbove j) a*Z (i.succAbove j) b) + _
    rw [Fin.sum_univ_succAbove (fun j ↦ Z j a*Z j b) i]
    ring
  have ux (a : Fin p) : U (.inl a) 0 = Z i (.inl a) := rfl
  have ux' (a : Fin p) : U (.inl a) 1 = 0 := rfl
  have uy (b : Fin q) : U (.inr b) 1 = Z i (.inr b) := rfl
  have uy' (b : Fin q) : U (.inr b) 0 = 0 := rfl
  ext (a|a) (b|b) <;>
    simp [bulkShiftedPencil, ridgeMatrix, ridgeCrossMatrix, deletionScoreMatrix, scoreExchange,
      Matrix.mul_apply, Fin.sum_univ_two, toBlocks₁₁, toBlocks₂₂, toBlocks₁₂, toBlocks₂₁,
      hg, Matrix.transpose_apply, ux, ux', uy, uy', smul_eq_mul] <;> ring

private theorem restore_nonneg (n : ℕ) (Z : Matrix (Fin (r+1)) I ℝ)
    (i : Fin (r+1)) (x y : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    bulkShiftedPencil n (Z.submatrix i.succAbove id) x y t ≤ bulkShiftedPencil n Z x y t := by
  let U := (scoreMap (Z i ∘ Sum.inl) (Z i ∘ Sum.inr))ᵀ
  have hE : (deletionScoreMatrix t).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply IsHermitian.ext
      intro j k
      fin_cases j <;> fin_cases k <;> simp [deletionScoreMatrix, scoreExchange]
    · intro v
      simp [deletionScoreMatrix, scoreExchange, dotProduct, mulVec, Fin.sum_univ_two, smul_eq_mul]
      nlinarith only [sq_nonneg (v 0-v 1), mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (v 0)),
        mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (v 1))]
  have h := (hE.smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)).mul_mul_conjTranspose_same U
  rw [bulkShiftedPencil_restore_row n Z i x y t]
  exact le_add_of_nonneg_right (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.nonneg)

/-- For t≥1 the penalty alone gives the lower bound tℓI on the bulk pencil.
Each restored paired row contributes a positive semidefinite matrix. -/
theorem bulkShiftedPencil_lower_bound (n : ℕ) (Z : Matrix (Fin r) I ℝ) {x y ℓ t : ℝ}
    (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 ≤ t) :
    (t*ℓ) • (1 : M) ≤ bulkShiftedPencil n Z x y t := by
  induction r with
  | zero =>
    have hz : bulkGram n Z = 0 := by ext a b; simp [bulkGram]
    have hcross : ridgeCrossMatrix (0 : M) = 0 := by ext (a|a) (b|b) <;> rfl
    have hP := ridgeMatrix_lower_bound (p := p) (q := q) 0 0 .zero .zero hx hy
    have h := smul_le_smul_of_nonneg_left hP (zero_le_one.trans ht)
    simp only [bulkShiftedPencil, hz, hcross, sub_zero]
    change (t*ℓ) • (1 : M) ≤ t • ridgeMatrix 0 0 x y
    simpa only [smul_smul] using h
  | succ r ih =>
    exact (ih (Z.submatrix (0 : Fin (r+1)).succAbove id)).trans (restore_nonneg n Z 0 x y ht)

open scoped Matrix.Norms.L2Operator in
private theorem trace_le_rank_mul {A : M} (hA : A.PosSemidef) {c : ℝ} (hu : A ≤ c • 1) :
    A.trace ≤ (A.rank : ℝ)*c := by
  classical
  let e := hA.isHermitian.eigenvalues
  let s := Finset.univ.filter (fun i ↦ e i ≠ 0)
  have hcard : s.card = A.rank := by
    rw [hA.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hbound (i : I) : e i ≤ c := by
    rw [← Algebra.algebraMap_eq_smul_one] at hu
    apply (le_algebraMap_iff_spectrum_le (R := ℝ) (a := A)
      (Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian)).mp hu
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨i,rfl⟩
  calc
    A.trace = ∑ i ∈ s, e i := by
      rw [hA.isHermitian.trace_eq_sum_eigenvalues]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hs
      exact not_not.mp (fun hne ↦ hs (Finset.mem_filter.mpr ⟨hi,hne⟩))
    _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum fun i _ ↦ hbound i
    _ = _ := by simp [hcard]

/-- Removing any one paired row increases each diagonal block trace. The sum of
the two increases is at most 2/(n t ℓ), also at t=1. The divisor remains n. -/
theorem bulkResolventTraces_deleteRow_sum (n : ℕ) (hn : 0 < n)
    (Z : Matrix (Fin (r+1)) I ℝ) (i : Fin (r+1)) {x y ℓ t : ℝ}
    (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 ≤ t) :
    let d := bulkResolventTraces n (Z.submatrix i.succAbove id) x y t - bulkResolventTraces n Z x y t
    0 ≤ d ∧ d.1+d.2 ≤ 2/((n : ℝ)*t*ℓ) := by
  intro d
  let Z' := Z.submatrix i.succAbove id
  let H := bulkShiftedPencil n Z x y t
  let G := bulkShiftedPencil n Z' x y t
  let D := G⁻¹-H⁻¹
  let c := (t*ℓ)⁻¹
  have htℓ := mul_pos (zero_lt_one.trans_le ht) hℓ
  have hg := bulkShiftedPencil_lower_bound n Z' hx hy ht
  have hG : G.PosDef := (posDef_and_inverse_norm_of_lower_bound G htℓ hg).1
  have hH : H.PosDef := (posDef_and_inverse_norm_of_lower_bound H htℓ
    (bulkShiftedPencil_lower_bound n Z hx hy ht)).1
  have hD : D.PosSemidef := Matrix.le_iff.mp (inverse_antitone hG hH (restore_nonneg n Z i x y ht))
  have hu : D ≤ c • 1 := by
    have h := inverse_antitone (PosDef.one.smul htℓ) hG hg
    rw [inverse_smul PosDef.one htℓ, inv_one] at h
    exact (sub_le_self _ hH.inv.posSemidef.nonneg).trans h
  have hr : D.rank ≤ 2 := by
    let U := (scoreMap (Z i ∘ Sum.inl) (Z i ∘ Sum.inr))ᵀ
    have diff : H-G = U*((n : ℝ)⁻¹ • deletionScoreMatrix t)*Uᵀ := by
      exact sub_eq_iff_eq_add.mpr ((bulkShiftedPencil_restore_row n Z i x y t).trans (add_comm _ _))
    change (G⁻¹-H⁻¹).rank ≤ 2
    rw [Matrix.inv_sub_inv (iff_of_true hG.isUnit hH.isUnit)]
    calc
      _ ≤ (H-G).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      _ ≤ 2 := by
        rw [diff]
        exact (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans
          (by simpa using U.rank_le_card_width))
  have htrace := (trace_le_rank_mul hD hu).trans (mul_le_mul_of_nonneg_right
    (show (D.rank : ℝ) ≤ 2 by exact_mod_cast hr) (inv_nonneg.mpr htℓ.le))
  have diagonal {m : ℕ} (f : Fin m → I) :
      bulkResolventTrace n Z' x y f t - bulkResolventTrace n Z x y f t = meanDiag n f D := by
    change ((G⁻¹).submatrix f f).trace / n - ((H⁻¹).submatrix f f).trace / n =
      ((G⁻¹-H⁻¹).submatrix f f).trace / n
    rw [← sub_div, ← trace_sub]
    rfl
  have hleft : d.1 = meanDiag n Sum.inl D := diagonal _
  have hright : d.2 = meanDiag n Sum.inr D := diagonal _
  have nonneg {m : ℕ} (f : Fin m → I) : 0 ≤ meanDiag n f D :=
    div_nonneg (hD.submatrix f).trace_nonneg (Nat.cast_nonneg n)
  refine ⟨⟨hleft ▸ nonneg _, hright ▸ nonneg _⟩, ?_⟩
  rw [hleft, hright]
  have split : meanDiag n Sum.inl D + meanDiag n Sum.inr D = D.trace / n := by
    simp [meanDiag, trace, Matrix.diag, Matrix.submatrix, Fintype.sum_sum_type, add_div]
  rw [split]
  exact (div_le_div_of_nonneg_right htrace (Nat.cast_nonneg n)).trans_eq (by
    dsimp [c]
    field_simp [(Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne', (zero_lt_one.trans_le ht).ne', hℓ.ne'])

/-- In particular, for t>1 the change in either normalized block trace lies in
[0, 2/(n ℓ (t−1))], uniformly in the row that is removed. -/
theorem bulkResolventTraces_deleteRow (n : ℕ) (hn : 0 < n)
    (Z : Matrix (Fin (r+1)) I ℝ) (i : Fin (r+1)) {x y ℓ t : ℝ}
    (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 < t) :
    let d := bulkResolventTraces n (Z.submatrix i.succAbove id) x y t - bulkResolventTraces n Z x y t
    let C := 2/((n : ℝ)*ℓ*(t-1))
    0 ≤ d ∧ d ≤ (C,C) := by
  intro d C
  obtain ⟨hd, hs⟩ := bulkResolventTraces_deleteRow_sum n hn Z i hℓ hx hy ht.le
  change 0 ≤ d at hd
  change d.1+d.2 ≤ _ at hs
  have hc : 2/((n : ℝ)*t*ℓ) ≤ C := by
    dsimp [C]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [mul_pos (Nat.cast_pos.mpr hn : 0 < (n:ℝ)) hℓ]
  exact ⟨hd, (le_add_of_nonneg_right hd.2).trans (hs.trans hc),
    (le_add_of_nonneg_left hd.1).trans (hs.trans hc)⟩

end Papers.arxiv_2612_50207.SphericalDesign
