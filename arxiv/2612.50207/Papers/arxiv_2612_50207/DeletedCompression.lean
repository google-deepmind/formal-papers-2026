/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianDeletedDirection
import Mathlib.Tactic

/-! # The compression of the deleted pencil at the full leading root

The columns of the compression are the nonleading, full-sample eigenvectors.
The deleted metric is used only to expand the quadratic form. -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp Real MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "J" => Fin (Fintype.card d)

omit [DecidableEq d] in
private theorem form_mono {A B : Matrix d d ℝ} (h : A ≤ B) (v : d → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
    (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v

private theorem scalar_form (a : ℝ) (v : d → ℝ) :
    v ⬝ᵥ ((a • (1 : Matrix d d ℝ)) *ᵥ v) = a * ‖toLp 2 v‖^2 := by
  simp [smul_mulVec, dotProduct_smul, dot_self_eq_normSq]

omit [DecidableEq d] in
private theorem spectral_tail {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B)
    (k : J) (z : d → ℝ) {s ε g : ℝ} (he : F.root k - s ≤ ε)
    (ht : ∀ j ≠ k, F.root j - s ≤ -g) :
    let a := F.basis.repr z k
    let u := z - a • F.basis k
    a^2 ≤ z ⬝ᵥ (B *ᵥ z) ∧
      z ⬝ᵥ ((C-s • B) *ᵥ z) ≤ ε*a^2 - g*(u ⬝ᵥ (B *ᵥ u)) := by
  classical
  let b := F.basis.repr z
  let T := Finset.univ.erase k
  have expand : z = ∑ j, b j • F.basis j := (F.basis.sum_repr z).symm
  have tail : z - b k • F.basis k = ∑ j ∈ T, b j • F.basis j := by
    apply sub_eq_iff_eq_add.mpr
    exact expand.trans (Finset.sum_erase_add _ _ (Finset.mem_univ k)).symm
  have energy (t : Finset J) :
      let v := ∑ j ∈ t, b j • F.basis j
      v ⬝ᵥ (B *ᵥ v) = ∑ j ∈ t, (b j)^2 := by
    simp [mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, F.orth, mul_ite, sq]
  have hB := energy Finset.univ
  rw [← expand] at hB
  have hc : z ⬝ᵥ (C *ᵥ z) = ∑ j, F.root j * (b j)^2 := by
    conv_lhs => rw [expand]
    simp [mulVec_sum, mulVec_smul, F.eigen, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, F.orth, sq, mul_comm, mul_left_comm]
  change (b k)^2 ≤ _ ∧ _ ≤ ε*(b k)^2 - g*(_ ⬝ᵥ _)
  rw [tail, energy, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hc, hB, ← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ (fun j ↦ F.root j * (b j)^2) (Finset.mem_univ k)]
  constructor
  · exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have htail : ∑ j ∈ T, F.root j * (b j)^2 ≤ (s-g) * ∑ j ∈ T, (b j)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
        (by linarith only [ht j (Finset.ne_of_mem_erase hj)]) (sq_nonneg _)
    dsimp only [T] at htail ⊢
    linarith only [htail, mul_le_mul_of_nonneg_right he (sq_nonneg (b k))]

/-- Columns of the selected basis other than the vector indexed by k. -/
def nonleadingColumns {ι : Type*} (w : J → ι → ℝ) (k : J) :
    Matrix ι {j : J // j ≠ k} ℝ := fun i j ↦ w j.val i

omit [DecidableEq d] in
private theorem nonleading_forms {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B)
    (k : J) (v : {j : J // j ≠ k} → ℝ) (a : ℝ) :
    let z := nonleadingColumns (d := d) F.basis k *ᵥ v
    z ⬝ᵥ (B *ᵥ z) = ‖toLp 2 v‖^2 ∧
      ‖toLp 2 v‖^2 ≤ (z-a • F.basis k) ⬝ᵥ (B *ᵥ (z-a • F.basis k)) := by
  classical
  intro z
  have hz : z = ∑ j, v j • F.basis j.val := by
    ext t
    simp [z, nonleadingColumns, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have ho (j l : {j : J // j ≠ k}) :
      F.basis j.val ⬝ᵥ (B *ᵥ F.basis l.val) = if j = l then 1 else 0 := by
    simp [F.orth, Subtype.ext_iff]
  have hE : z ⬝ᵥ (B *ᵥ z) = ‖toLp 2 v‖^2 := by
    rw [hz, ← dot_self_eq_normSq]
    change _ = ∑ j, v j * v j
    simp [mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, ho, mul_ite]
  refine ⟨hE, ?_⟩
  have h₁ : z ⬝ᵥ (B *ᵥ F.basis k) = 0 := by
    rw [hz, sum_dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    simp [smul_dotProduct, F.orth, j.property]
  have h₂ : F.basis k ⬝ᵥ (B *ᵥ z) = 0 := by
    rw [hz, mulVec_sum, dotProduct_sum]
    apply Finset.sum_eq_zero
    intro j _
    simp [mulVec_smul, dotProduct_smul, F.orth, j.property.symm]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
    dotProduct_smul, F.orth, eq_self, ite_true, hE, h₁, h₂, smul_eq_mul]
  nlinarith only [sq_nonneg a]

omit [DecidableEq d] in
/-- The full nonleading columns preserve Euclidean coefficient length in the ridge metric. -/
theorem OrderedPencilBasis.nonleading_energy {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B)
    (k : J) (v : {j : J // j ≠ k} → ℝ) :
    let z := nonleadingColumns (d := d) F.basis k *ᵥ v
    z ⬝ᵥ (B *ᵥ z) = ‖toLp 2 v‖^2 := (nonleading_forms F k v 0).1

/-- The full nonleading subspace retains a fixed amount of energy off the deleted
leading vector. The same quadratic form bound holds for every coefficient vector. -/
theorem OrderedPencilBasis.compression_quadratic_le {C B H A : Matrix d d ℝ}
    (F : OrderedPencilBasis C B) (D : OrderedPencilBasis H A) (k : J)
    {ℓ M g ε δ : ℝ} (hℓ : 0 < ℓ) (hM : 0 < M) (hg : 0 < g) (hε : 0 ≤ ε)
    (hB : B ≤ M • 1) (hA : ℓ • 1 ≤ A)
    (hle : ∀ z, z ⬝ᵥ (A *ᵥ z) ≤ z ⬝ᵥ (B *ᵥ z))
    (hroot : D.root k - F.root k ≤ ε) (htail : ∀ j ≠ k, D.root j - F.root k ≤ -(g/2))
    (hdir : min ‖toLp 2 (D.basis k - F.basis k)‖ ‖toLp 2 (D.basis k + F.basis k)‖ ≤ δ)
    (hsmall : 4*M*δ^2 ≤ 1) (hmove : ε ≤ g*ℓ/(16*M))
    (v : {j : J // j ≠ k} → ℝ) :
    let W := nonleadingColumns (d := d) F.basis k
    let z := W *ᵥ v
    z ⬝ᵥ ((H-F.root k • A) *ᵥ z) ≤ -(g*ℓ/(16*M)) * ‖toLp 2 v‖^2 := by
  intro W z
  let a := D.basis.repr z k
  let u := z - a • D.basis k
  obtain ⟨ha, hq⟩ := spectral_tail D k z hroot htail
  change a^2 ≤ _ at ha
  change _ ≤ ε*a^2 - (g/2)*(u ⬝ᵥ (A *ᵥ u)) at hq
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ‖toLp 2 (D.basis k - s • F.basis k)‖ ≤ δ := by
    rcases min_le_iff.mp hdir with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  let e := D.basis k - s • F.basis k
  have hz := nonleading_forms F k v (a*s)
  change z ⬝ᵥ (B *ᵥ z) = _ ∧ _ ≤ _ at hz
  have ha' := ha.trans ((hle _).trans_eq hz.1)
  have hid : z - (a*s) • F.basis k = u + a • e := by
    dsimp [u, e]
    rw [smul_sub, smul_smul]
    abel
  have hh := (hz.2.trans (form_mono hB _))
  rw [scalar_form, hid] at hh
  have hn : ‖toLp 2 (u+a • e)‖ ≤ ‖toLp 2 u‖ + |a| * δ := by
    change ‖toLp 2 u + a • toLp 2 e‖ ≤ _
    exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; gcongr)
  have hgeom : ‖toLp 2 v‖^2 ≤ 2*M*‖toLp 2 u‖^2 + 2*M*(a^2*δ^2) := by
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hM.le).trans
    have h := sq_nonneg (‖toLp 2 u‖ - |a| * δ)
    have hh' : (‖toLp 2 u‖ + |a| * δ)^2 ≤ 2*‖toLp 2 u‖^2 + 2*(a^2*δ^2) := by
      nlinarith only [h, show (|a| * δ)^2 = a^2*δ^2 by rw [mul_pow, sq_abs]]
    linarith only [mul_le_mul_of_nonneg_left hh' hM.le]
  have hsmall' : 2*M*(a^2*δ^2) ≤ ‖toLp 2 v‖^2/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg a), ha']
  have he := form_mono hA u
  rw [scalar_form] at he
  have hoff : ℓ*‖toLp 2 v‖^2/(4*M) ≤ u ⬝ᵥ (A *ᵥ u) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh' : ‖toLp 2 v‖^2 ≤ 4*M*‖toLp 2 u‖^2 := by linarith only [hgeom, hsmall']
    nlinarith only [mul_le_mul_of_nonneg_left hh' hℓ.le,
      mul_le_mul_of_nonneg_left he (show 0 ≤ 4*M by positivity)]
  have h := hq.trans (sub_le_sub (mul_le_mul_of_nonneg_left ha' hε)
    (mul_le_mul_of_nonneg_left hoff (by positivity)))
  apply h.trans
  calc
    _ ≤ (g*ℓ/(16*M))*‖toLp 2 v‖^2 - (g/2)*(ℓ*‖toLp 2 v‖^2/(4*M)) := by gcongr
    _ = _ := by ring

/-- A strictly negative upper bound guarantees an ordinary inverse with reciprocal norm bound. -/
theorem inverse_norm_of_negative_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) (h : L ≤ -(c • 1)) :
    IsUnit L ∧ ‖L⁻¹‖ ≤ 1/c := by
  have hneg : c • 1 ≤ -L := by simpa using neg_le_neg h
  obtain ⟨hp, hn⟩ := posDef_and_inverse_norm_of_lower_bound (-L) hc hneg
  have hprod := mul_nonsing_inv (-L) ((-L).isUnit_iff_isUnit_det.mp hp.isUnit)
  have hi : L⁻¹ = -(-L)⁻¹ := inv_eq_right_inv (by simpa only [neg_mul, mul_neg] using hprod)
  exact ⟨by simpa using hp.isUnit, by simpa only [hi, norm_neg] using hn⟩

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "design" r => viewData (observationColumns r) id

/-- The full nonleading basis compresses the deleted pencil at the full leading root. -/
noncomputable def deletedCompression (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) :=
  let k := (0 : Fin 2).castLE dim
  let S := empiricalGram Z
  let T := leaveOneOutGram Z i
  let W := nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) k
  Wᵀ * (ridgeCrossMatrix T - selectedRidgeRoot x y k S •
    ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y) * W

/-- The same negative margin and inverse norm bound hold for every omitted row. -/
def allDeletedCompressionBounds (dim : 2 ≤ N) (x y c : ℝ)
    (r : Fin n → EuclideanSpace ℝ I) : Prop :=
  ∀ i, let L := deletedCompression dim x y (design r) i
       L ≤ -(c • 1) ∧ IsUnit L ∧ ‖L⁻¹‖ ≤ 1/c

/-- The success event is Borel. For a positive margin, the matrix order inequality
already implies both inverse conditions. -/
theorem measurableSet_allDeletedCompressionBounds (dim : 2 ≤ N) (x y : ℝ) {c : ℝ}
    (hc : 0 < c) :
    MeasurableSet {r : Fin n → EuclideanSpace ℝ I | allDeletedCompressionBounds dim x y c r} := by
  have hfull : Measurable (fun r : Fin n → EuclideanSpace ℝ I ↦ empiricalGram (design r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns
    fun_prop
  let k := (0 : Fin 2).castLE dim
  have hW : Measurable (fun r : Fin n → EuclideanSpace ℝ I ↦ nonleadingColumns (d := I)
      (fun j ↦ selectedRidgeDirection x y j (empiricalGram (design r))) k) := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply a).comp ((measurable_selectedRidgeDirection x y j.val).comp hfull)
  have hroot := (measurable_selectedRidgeRoot x y k).comp hfull
  have hmat (i : Fin n) : Measurable (fun r ↦ deletedCompression dim x y (design r) i) := by
    have ht := measurable_leaveOneOutGram_rows (p := p) (q := q) i
    have hentry (a b : I) := (measurable_pi_apply b).comp ((measurable_pi_apply a).comp ht)
    let H := fun r : Fin n → EuclideanSpace ℝ I ↦
      let T := leaveOneOutGram (design r) i
      ridgeCrossMatrix T - selectedRidgeRoot x y k (empiricalGram (design r)) •
        ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y
    have hH : Measurable H := by
      apply Measurable.of_eval
      intro a
      apply Measurable.of_eval
      intro b
      cases a <;> cases b <;> simp [H, ridgeMatrix, ridgeCrossMatrix,
        toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂] <;> fun_prop
    let W := fun r : Fin n → EuclideanSpace ℝ I ↦ nonleadingColumns (d := I)
      (fun j ↦ selectedRidgeDirection x y j (empiricalGram (design r))) k
    have hwe (a : I) (j : {j : Fin N // j ≠ k}) : Measurable (fun r ↦ W r a j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply a).comp hW)
    have hhe (a b : I) := (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hH)
    change Measurable (fun r ↦ (W r)ᵀ * H r * W r)
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    simp only [Matrix.mul_apply, transpose_apply]
    fun_prop
  have heq : {r : Fin n → EuclideanSpace ℝ I | allDeletedCompressionBounds dim x y c r} =
      ⋂ i, {r | deletedCompression dim x y (design r) i ≤ -(c • 1)} := by
    ext r
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, inverse_norm_of_negative_upper_bound _ hc (h i)⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (hmat i) measurable_const

/-- Deterministic transfer from the full metric bound, the full gap, and the two
deletion comparisons. Both Gram matrices use the original divisor n. -/
theorem allDeletedCompressionBounds_of_gap (dim : 2 ≤ N)
    (r : Fin n → EuclideanSpace ℝ I) {x y ℓ M g ε δ : ℝ}
    (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hM : 0 < M) (hg : 0 < g) (hε : 0 ≤ ε)
    (hB : let S := empiricalGram (design r)
          ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y ≤ M • 1)
    (hgap : g ≤ leadingRidgeGap dim x y (empiricalGram (design r)))
    (hr : ¬ topTwoRootChangeExceeds dim x y ε r)
    (hd : ∀ i, leaveOneOutDirectionDistance dim x y r i ≤ δ)
    (he : ε ≤ g/2) (hsmall : 4*M*δ^2 ≤ 1) (hmove : ε ≤ g*ℓ/(16*M)) :
    allDeletedCompressionBounds dim x y (g*ℓ/(16*M)) r := by
  intro i
  let Z := design r
  let S := empiricalGram Z
  let T := leaveOneOutGram Z i
  let k := (0 : Fin 2).castLE dim
  let k' := (1 : Fin 2).castLE dim
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let A := ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y
  have hT : T.PosSemidef := retainedGram_posSemidef _ (fun j ↦ Z j.val) id
  obtain ⟨F, hFr, hFw⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef Z)
    (hℓ.trans_le hx) (hℓ.trans_le hy)
  obtain ⟨D, hDr, hDw⟩ := selectedRidgeBasis_spec T hT (hℓ.trans_le hx) (hℓ.trans_le hy)
  have e (j : Fin 2) : D.root (j.castLE dim) - F.root (j.castLE dim) ≤ ε := by
    rw [hDr, hFr]
    exact (le_abs_self _).trans (le_of_not_gt fun h ↦ hr ⟨i,j,h⟩)
  have htail (j : Fin N) (hj : j ≠ k) : D.root j - F.root k ≤ -(g/2) := by
    have hkj : k' ≤ j := by
      change 1 ≤ j.val
      by_contra! hz
      exact hj (Fin.ext (by change j.val = 0; omega))
    have hgap' : g ≤ F.root k - F.root k' := by
      rw [hFr, hFr]
      exact hgap
    linarith only [D.decreasing hkj, e 1, hgap', he]
  let W := nonleadingColumns (d := I) F.basis k
  let H := ridgeCrossMatrix T - F.root k • A
  let L := Wᵀ * H * W
  have hL : deletedCompression dim x y Z i = L := by
    have hw : (fun j ↦ selectedRidgeDirection x y j S) = ⇑F.basis :=
      funext fun j ↦ (hFw j).symm
    change (nonleadingColumns (d := I) _ k)ᵀ *
      (ridgeCrossMatrix T - selectedRidgeRoot x y k S • A) * nonleadingColumns _ k = _
    rw [hw, ← hFr k]
  have hH : (ridgeCrossMatrix T).IsHermitian := by
    apply IsHermitian.ext
    intro a b
    cases a <;> cases b <;> first | exact hT.isHermitian.apply _ _ | simp [ridgeCrossMatrix]
  have hHerm : L.IsHermitian := by
    simpa only [L, conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul W (hH.sub (D.metric_pos.isHermitian.smul
        (show IsSelfAdjoint (F.root k) from star_trivial _)))
  have hA : ℓ • 1 ≤ A :=
    ridgeMatrix_lower_bound _ _ (hT.submatrix Sum.inl) (hT.submatrix Sum.inr) hx hy
  have hle (z : I → ℝ) : z ⬝ᵥ (A *ᵥ z) ≤ z ⬝ᵥ (B *ᵥ z) := by
    exact (leaveOneOut_denominator_eq_sub_score Z i (x := x) (y := y) z).trans_le
      (sub_le_self _ (sq_nonneg _))
  have hdir : min ‖toLp 2 (D.basis k-F.basis k)‖ ‖toLp 2 (D.basis k+F.basis k)‖ ≤ δ := by
    rw [hDw, hFw]
    exact hd i
  let c := g*ℓ/(16*M)
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : L ≤ -(c • 1) := by
    apply Matrix.le_iff.mpr
    have hI := (PosSemidef.one (n := {j : Fin N // j ≠ k}) (R := ℝ)).smul hc.le
    apply PosSemidef.of_dotProduct_mulVec_nonneg (hI.isHermitian.neg.sub hHerm)
    intro v
    simp only [star_trivial, sub_mulVec, neg_mulVec, dotProduct_sub, dotProduct_neg,
      scalar_form, sub_nonneg]
    have h := F.compression_quadratic_le D k hℓ hM hg hε hB hA hle (e 0) htail
      hdir hsmall hmove v
    change v ⬝ᵥ ((Wᵀ * H * W) *ᵥ v) ≤ _
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
    exact h.trans_eq (by dsimp [c]; ring)
  change deletedCompression dim x y Z i ≤ _ ∧ _
  rw [hL]
  exact ⟨hb, inverse_norm_of_negative_upper_bound L hc hb⟩

/-- The row correction uses the inverse of the compressed pencil. This form of
Woodbury requires invertibility of D and L only, including when E is singular. -/
theorem rowCorrection_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D L : Matrix ι ι ℝ) (Z : Matrix ι (Fin 2) ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ)
    (hD : IsUnit D) (hL : IsUnit L) (hupdate : L = D + Z * E * Zᵀ) :
    let Q := 1 + Zᵀ * D⁻¹ * Z * E
    IsUnit Q ∧ Q⁻¹ = 1 - Zᵀ * L⁻¹ * Z * E := by
  intro Q
  have h : D⁻¹ * L * L⁻¹ = D⁻¹ := by
    rw [Matrix.mul_assoc, mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL), mul_one]
  rw [hupdate, Matrix.mul_add, nonsing_inv_mul D (D.isUnit_iff_isUnit_det.mp hD)] at h
  rw [← hupdate] at h
  have hm := congrArg (fun X ↦ Zᵀ * X * Z * E) h
  simp only [Matrix.add_mul, Matrix.mul_add, one_mul, Matrix.mul_assoc] at hm
  have hi : Q * (1 - Zᵀ * L⁻¹ * Z * E) = 1 := by
    dsimp [Q]
    simp only [Matrix.add_mul, Matrix.mul_sub, one_mul, mul_one, Matrix.mul_assoc]
    rw [← hm]
    abel
  exact ⟨IsUnit.of_mul_eq_one _ hi, inv_eq_right_inv hi⟩

omit [DecidableEq d] in
/-- In the full eigenbasis the compression before deletion is exactly D₋. -/
theorem OrderedPencilBasis.nonleading_shift_eq_diagonal {C B : Matrix d d ℝ}
    (F : OrderedPencilBasis C B) (k : J) :
    let W := nonleadingColumns (d := d) F.basis k
    Wᵀ * (C - F.root k • B) * W =
      diagonal (fun j : {j : J // j ≠ k} ↦ F.root j.val - F.root k) := by
  intro W
  ext a b
  rw [Matrix.mul_assoc]
  change F.basis a.val ⬝ᵥ ((C - F.root k • B) *ᵥ F.basis b.val) = _
  rw [sub_mulVec, smul_mulVec, F.eigen, dotProduct_sub, dotProduct_smul, dotProduct_smul, F.orth]
  by_cases h : a = b
  · subst b
    simp
  · have h' : a.val ≠ b.val := fun e ↦ h (Subtype.ext e)
    simp [h, h']

/-- The two by two factor on the left of the manuscript's row inverse identity. -/
noncomputable def rowCorrectionMatrix (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) : Matrix (Fin 2) (Fin 2) ℝ :=
  let k := (0 : Fin 2).castLE dim
  let S := empiricalGram Z
  let t := fun j ↦ selectedRidgeRoot x y j S
  let D := diagonal (fun j : {j : Fin N // j ≠ k} ↦ t j.val - t k)
  let W := nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) k
  let V := Wᵀ * rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
  1 + Vᵀ * D⁻¹ * V * deletionScoreMatrix (t k)

/-- The projected row matrix Zᵢ in Appendix B.1. -/
noncomputable def projectedDeletion (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) :=
  let S := empiricalGram Z
  let W := nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S)
    ((0 : Fin 2).castLE dim)
  Wᵀ * rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i

/-- The projected two-column deletion matrix is a contraction in the full eigenbasis. -/
theorem projectedDeletion_opNorm_le_one (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) : ‖projectedDeletion dim x y Z i‖ ≤ 1 := by
  let S := empiricalGram Z
  let T := leaveOneOutGram Z i
  let k := (0 : Fin 2).castLE dim
  obtain ⟨F,_,hw⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef Z) hx hy
  let W := nonleadingColumns (d := I) F.basis k
  let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
  have heq : projectedDeletion dim x y Z i = Wᵀ * U := by
    change (nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) k)ᵀ * U = _
    rw [show (fun j ↦ selectedRidgeDirection x y j S) = ⇑F.basis from funext fun j ↦ (hw j).symm]
  have h : ‖(Wᵀ * U)ᵀ‖ ≤ 1 := by
    rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    let z := W *ᵥ ofLp v
    have he := F.nonleading_energy k (ofLp v)
    have hd := leaveOneOut_denominator_eq_sub_score Z i (x := x) (y := y) z
    have hT : T.PosSemidef := retainedGram_posSemidef _ (fun j ↦ Z j.val) id
    have hn := (orderedRidgeBasis T hT hx hy).metric_pos.posSemidef.dotProduct_mulVec_nonneg z
    simp only [star_trivial] at hn
    change z ⬝ᵥ (_ *ᵥ z) = z ⬝ᵥ (_ *ᵥ z) - ‖toLp 2 (Uᵀ *ᵥ z)‖^2 at hd
    change z ⬝ᵥ (_ *ᵥ z) = ‖v‖^2 at he
    change ‖toLp 2 ((Wᵀ * U)ᵀ *ᵥ ofLp v)‖ ≤ ‖v‖
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖toLp 2 (Uᵀ *ᵥ z)‖^2 ≤ _
    linarith only [hd,he,hn]
  rw [heq]
  simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using h

/-- Appendix B.1, eq:row-inverse, with one norm bound for every omitted row. -/
theorem rowCorrectionMatrix_inverse_eq_and_bound (dim : 2 ≤ N) {x y c : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hc : 0 < c) (r : Fin n → EuclideanSpace ℝ I)
    (hgap : 0 < leadingRidgeGap dim x y (empiricalGram (design r)))
    (hb : allDeletedCompressionBounds dim x y c r) (i : Fin n) :
    let Q := rowCorrectionMatrix dim x y (design r) i
    let V := projectedDeletion dim x y (design r) i
    let s := selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram (design r))
    let L := deletedCompression dim x y (design r) i
    IsUnit Q ∧ Q⁻¹ = 1 - Vᵀ * L⁻¹ * V * deletionScoreMatrix s ∧ ‖Q⁻¹‖ ≤ 1 + 2/c := by
  intro Q
  dsimp only
  let Z := design r
  let S := empiricalGram Z
  let T := leaveOneOutGram Z i
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let A := ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y
  let k := (0 : Fin 2).castLE dim
  let j₂ := (1 : Fin 2).castLE dim
  obtain ⟨F, hr, hw⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef Z) hx hy
  let s := F.root k
  let W := nonleadingColumns (d := I) F.basis k
  let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
  let V := Wᵀ * U
  let D := diagonal (fun j : {j : Fin N // j ≠ k} ↦ F.root j.val - s)
  let E := deletionScoreMatrix s
  let L := deletedCompression dim x y Z i
  have hw' : (fun j ↦ selectedRidgeDirection x y j S) = ⇑F.basis := funext fun j ↦ (hw j).symm
  have hL : L = Wᵀ * (ridgeCrossMatrix T - s • A) * W := by
    change (nonleadingColumns (d := I) _ k)ᵀ * (_ - selectedRidgeRoot x y k S • A) *
      nonleadingColumns _ k = _
    rw [hw', ← hr k]
  have hQ : Q = 1 + Vᵀ * D⁻¹ * V * E := by
    let Qof (w : Fin N → I → ℝ) (t : Fin N → ℝ) :=
      let V' := (nonleadingColumns (d := I) w k)ᵀ * U
      1 + V'ᵀ * (diagonal (fun j : {j : Fin N // j ≠ k} ↦ t j.val - t k))⁻¹ *
        V' * deletionScoreMatrix (t k)
    change Qof (fun j ↦ selectedRidgeDirection x y j S) (fun j ↦ selectedRidgeRoot x y j S) =
      Qof (⇑F.basis) F.root
    rw [hw', funext fun j ↦ (hr j).symm]
  have hD : IsUnit D := by
    apply D.isUnit_iff_isUnit_det.mpr
    rw [show D.det = ∏ j : {j : Fin N // j ≠ k}, (F.root j.val - s) from det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hj : j₂ ≤ j.val := by
      change 1 ≤ j.val.val
      by_contra! h
      exact j.property (Fin.ext (by change j.val.val = 0; omega))
    have hgap' : F.root j₂ < F.root k := by
      rw [hr, hr]
      exact sub_pos.mp hgap
    exact sub_ne_zero.mpr ((F.decreasing hj).trans_lt hgap').ne
  have hupdate : L = D + V * E * Vᵀ := by
    obtain ⟨hC, hB⟩ := leaveOneOut_pencil_eq_sub Z i x y
    change ridgeCrossMatrix T = ridgeCrossMatrix S - U * scoreExchange * Uᵀ at hC
    change A = B - U * Uᵀ at hB
    have hshift : ridgeCrossMatrix T - s • A =
        (ridgeCrossMatrix S - s • B) + U * E * Uᵀ := by
      rw [hC, hB, smul_sub]
      simp only [E, deletionScoreMatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul]
      abel
    rw [hL, hshift, Matrix.mul_add, Matrix.add_mul, F.nonleading_shift_eq_diagonal]
    simp only [D, s, V, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  obtain ⟨_, hLu, hLi⟩ := hb i
  have hwood := rowCorrection_inverse D L V E hD hLu hupdate
  rw [hQ]
  have hVeq : projectedDeletion dim x y Z i = V := by
    change (nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) k)ᵀ * U = _
    rw [hw']
  refine ⟨hwood.1, ?_, ?_⟩
  · change _ = 1 - (projectedDeletion dim x y Z i)ᵀ * L⁻¹ *
      projectedDeletion dim x y Z i * deletionScoreMatrix (selectedRidgeRoot x y k S)
    rw [hVeq, ← hr k]
    exact hwood.2
  rw [hwood.2]
  have hV' : ‖V‖ ≤ 1 := by
    rw [← hVeq]
    exact projectedDeletion_opNorm_le_one dim hx hy Z i
  have hV : ‖Vᵀ‖ ≤ 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using hV'
  have hroot : IsRidgeRoot S x y s :=
    (isRidgeRoot_iff_exists_ordered_root S F).2 ⟨k,rfl⟩
  have hs := abs_le.mpr (ridgeRoot_mem_Icc S (empiricalGram_posSemidef Z) hx hy hroot)
  have hE : ‖E‖ ≤ 2 := by rw [show E = deletionScoreMatrix s from rfl, deletionScoreMatrix_opNorm]; linarith
  have hv₁ := (l2_opNorm_mul Vᵀ L⁻¹).trans (mul_le_mul hV hLi (norm_nonneg _) zero_le_one)
  have hv₂ := (l2_opNorm_mul (Vᵀ * L⁻¹) V).trans
    (mul_le_mul hv₁ hV' (norm_nonneg _) (by positivity))
  have hv₃ := (l2_opNorm_mul (Vᵀ * L⁻¹ * V) E).trans
    (mul_le_mul hv₂ hE (norm_nonneg _) (by positivity))
  calc
    _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖Vᵀ * L⁻¹ * V * E‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_one]
      exact add_le_add le_rfl (hv₃.trans_eq (show 1 * (1/c) * 1 * 2 = 2/c by ring))

/-- The joint event in Appendix B.1 includes both the compressed and the two by two inverses. -/
def allDeletedInverseBounds (dim : 2 ≤ N) (x y g c : ℝ)
    (r : Fin n → EuclideanSpace ℝ I) : Prop :=
  g ≤ leadingRidgeGap dim x y (empiricalGram (design r)) ∧
    allDeletedCompressionBounds dim x y c r ∧
    ∀ i, let Q := rowCorrectionMatrix dim x y (design r) i
         IsUnit Q ∧ ‖Q⁻¹‖ ≤ 1 + 2/c

theorem measurableSet_allDeletedInverseBounds (dim : 2 ≤ N) {x y g c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (hc : 0 < c) :
    MeasurableSet {r : Fin n → EuclideanSpace ℝ I | allDeletedInverseBounds dim x y g c r} := by
  have hfull : Measurable (fun r : Fin n → EuclideanSpace ℝ I ↦ empiricalGram (design r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns
    fun_prop
  have heq : {r : Fin n → EuclideanSpace ℝ I | allDeletedInverseBounds dim x y g c r} =
      {r | g ≤ leadingRidgeGap dim x y (empiricalGram (design r))} ∩
      {r | allDeletedCompressionBounds dim x y c r} := by
    ext r
    exact ⟨fun h ↦ ⟨h.1,h.2.1⟩, fun ⟨h,b⟩ ↦
      ⟨h,b,fun i ↦
        let t := rowCorrectionMatrix_inverse_eq_and_bound dim hx hy hc r (hg.trans_le h) b i
        ⟨t.1,t.2.2⟩⟩⟩
  rw [heq]
  exact (measurableSet_le measurable_const ((measurable_leadingRidgeGap dim x y).comp hfull)).inter
    (measurableSet_allDeletedCompressionBounds dim x y hc)

section Limit
variable {pDim qDim : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Idx" n => (Fin (pDim n) ⊕ Fin (qDim n))

/-- For Gaussian observations with known means, every row deletion has the same
strictly negative margin. On the same event both inverse norm bounds hold. -/
theorem gaussian_allDeletedInverseBounds_tendsto_one
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ n, x n ∈ Icc ℓ L) (hy : ∀ n, y n ∈ Icc ℓ L) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    let M := (gaussianDesignBound D (σ^2))^2 + L
    let c := g*ℓ/(16*M)
    0 < c ∧ Tendsto (fun n ↦ (P n).real {ω |
      allDeletedInverseBounds (dim n) (x n) (y n) g c (fun i ↦ R n i ω)}) atTop (𝓝 1) := by
  intro M c
  have hL := hℓ.trans_le ((hx 0).1.trans (hx 0).2)
  have hpos : 0 < M := add_pos_of_nonneg_of_pos (sq_nonneg _) hL
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨hc, ?_⟩
  obtain ⟨K, _, hdir⟩ := gaussian_leaveOneOutDirectionDistance_tendsto_zero
    P R S hS hi hlaw dim x y (fun n ↦ (hx n).1) (fun n ↦ (hy n).1) hℓ hσ hM hg hD hd hgap
  let a := max 4 (2*σ/√ℓ)
  let ε (n : ℕ) := 8*a^2*(log n/n)
  let δ (n : ℕ) := K*√(log n/n)
  have hroot := gaussian_topTwoRootDeletion_tendsto_zero P R S hS hi hlaw dim x y
    (fun n ↦ (hx n).1) (fun n ↦ (hy n).1) hℓ hσ hM
  have hu : Tendsto (fun n : ℕ ↦ log n/n) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ log t/t) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  have hε : Tendsto ε atTop (𝓝 0) := by simpa [ε] using hu.const_mul (8*a^2)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, Function.comp_def] using ((Real.continuous_sqrt.tendsto 0).comp hu).const_mul K
  have hsmall : Tendsto (fun n ↦ 4*M*(δ n)^2) atTop (𝓝 0) := by
    simpa using (hδ.pow 2).const_mul (4*M)
  have hlower := ((hgap.sub hroot).sub hdir).sub
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  simp only [sub_zero] at hlower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hd, hε.eventually_lt_const hc,
      hε.eventually_lt_const (half_pos hg), hsmall.eventually_lt_const zero_lt_one]
      with n hn hdim hmove he hs
    let r (ω : Ω n) (i : Fin n) := R n i ω
    let gram (ω : Ω n) := empiricalGram (rowData (R n) ω)
    let Gap := {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n) (gram ω)}
    let Roots := {ω | topTwoRootChangeExceeds (dim n) (x n) (y n) (ε n) (r ω)}
    let Dirs := {ω | ∃ i, δ n < leaveOneOutDirectionDistance (dim n) (x n) (y n) (r ω) i}
    let Large := {ω | (gaussianDesignBound D (σ^2))^2 < ‖gram ω‖}
    let Good := {ω | allDeletedInverseBounds (dim n) (x n) (y n) g c (r ω)}
    have hlarge : (P n).real Large ≤ exp (-(n:ℝ)) :=
      (measureReal_mono (fun _ h ↦ Or.inl h)).trans
        (gaussian_sampleCovariance_tail (hS n) hn (R n) (hi n) (hlaw n) hD hdim (hM n))
    have hsub : Gap ⊆ ((Good ∪ Roots) ∪ Dirs) ∪ Large := by
      intro ω hG
      by_cases hZ : ω ∈ Large
      · exact Or.inr hZ
      by_cases hV : ω ∈ Dirs
      · exact Or.inl (Or.inr hV)
      by_cases hR : ω ∈ Roots
      · exact Or.inl (Or.inl (Or.inr hR))
      apply Or.inl ∘ Or.inl ∘ Or.inl
      let f : Fin (pDim n) ↪ Idx n := ⟨Sum.inl, Sum.inl_injective⟩
      let h : Fin (qDim n) ↪ Idx n := ⟨Sum.inr, Sum.inr_injective⟩
      have hcov : maxMarginalNorm f h (gram ω) ≤ (gaussianDesignBound D (σ^2))^2 :=
        (max_le (marginal_opNorm_le _ f) (marginal_opNorm_le _ h)).trans (le_of_not_gt hZ)
      have hB := (empirical_ridgeMatrix_uniform_bounds _ f h hℓ hcov
        (x n) (hx n) (y n) (hy n)).2.1
      have hεn : 0 ≤ ε n := mul_nonneg (by positivity) (div_nonneg
        (Real.log_nonneg (by exact_mod_cast hn)) (by positivity))
      have hb := allDeletedCompressionBounds_of_gap (dim n) (r ω) hℓ (hx n).1 (hy n).1
        hpos hg hεn hB hG hR (fun i ↦ le_of_not_gt fun e ↦ hV ⟨i,e⟩) he.le hs.le hmove.le
      refine ⟨hG,hb,fun i ↦ ?_⟩
      have t := rowCorrectionMatrix_inverse_eq_and_bound (dim n) (hℓ.trans_le (hx n).1)
        (hℓ.trans_le (hy n).1) hc (r ω) (hg.trans_le hG) hb i
      exact ⟨t.1,t.2.2⟩
    have hp := (measureReal_mono (μ := P n) hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) hlarge))
    change (P n).real Gap - (P n).real Roots - (P n).real Dirs - exp (-(n:ℝ)) ≤ (P n).real Good
    linarith only [hp]
  · exact .of_forall fun _ ↦ measureReal_le_one

end Limit

end Papers.arxiv_2612_50207
