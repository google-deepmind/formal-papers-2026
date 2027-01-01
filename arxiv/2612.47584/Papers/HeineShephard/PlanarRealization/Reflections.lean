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

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.HeineShephard.PlanarRealization.Reduction
public import Papers.HeineShephard.PlanarRealization.Width

namespace Papers.HeineShephard

/-! # Refinement to the six directions of the first pair

On any adjacent sector of the first two triples both their support
functions are linear. The remaining support function is sublinear.
Splitting edges on that sector therefore preserves failure.
-/

@[expose] public section Refinement
noncomputable section
open Finset
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar.Plucker

variable {A B C D : PlanarBody} {e f g z : Three}

theorem Interlace.split_score (h : Interlace e f) (ha : Represents A e) (hb : Represents B f)
    (D : PlanarBody) (p : Point) :
    ∃ u v : Point, p = u+v ∧ score D A B p ≤ score D A B u + score D A B v ∧
      (u ≠ 0 → InDirections e f u) ∧ (v ≠ 0 → InDirections e f v) := by
  obtain ⟨i,k,hd,⟨r,s,hr,hs,rfl⟩,hn⟩ := h.refine p
  refine ⟨r • e i, s • f k, rfl, ?_, ?_, ?_⟩
  · have h1 := support_linear ha hd
      (fun j => hn _ (Or.inl ⟨j, Along.refl _⟩)) hr hs
    have h2 := support_linear hb hd
      (fun j => hn _ (Or.inr ⟨j, Along.refl _⟩)) hr hs
    have h3 := support_combo_le D (e i) (f k) hr hs
    simp only [score, h1, h2, edgeSupport_smul _ _ hr, edgeSupport_smul _ _ hs]
    linarith only [mul_le_mul_of_nonneg_right h3 (M_nonneg A B)]
  · intro hne
    exact Or.inl ⟨i, r, hr.lt_of_ne (by rintro h0; rw [← h0, zero_smul] at hne; contradiction), rfl⟩
  · intro hne
    exact Or.inr ⟨k, s, hs.lt_of_ne (by rintro h0; rw [← h0, zero_smul] at hne; contradiction), rfl⟩

theorem Interlace.restrict (h : Interlace e f) (ha : Represents A e) (hb : Represents B f)
    (hc : Polygon C) (hbad : Bad C D A B) :
    ∃ P : PlanarBody, ∃ g : Three, Represents P g ∧ Bad P D A B ∧
      ∀ i, InDirections e f (g i) := by
  obtain ⟨n,d,hd⟩ := hc
  choose u v hu hv hdu hdv using fun i => h.split_score ha hb D (d i)
  let y : Fin n ⊕ Fin n → Point := Sum.elim u v
  have hy : ∑ i, y i = 0 := by
    rw [Fintype.sum_sum_type]
    change (∑ i, u i) + (∑ i, v i) = 0
    rw [← sum_add_distrib]
    simp_rw [← hu]
    exact rep_balance hd
  have hp : 0 < ∑ i, score D A B (y i) := by
    rw [Fintype.sum_sum_type]
    change 0 < (∑ i, score D A B (u i)) + (∑ i, score D A B (v i))
    rw [← sum_add_distrib]
    exact lt_of_lt_of_le ((bad_iff hd).mp hbad) (sum_le_sum fun i _ => hv i)
  have ha' := Polygon.of_rep ha
  have hb' := Polygon.of_rep hb
  obtain ⟨P,g,hg,hbad',hdir⟩ := realize_score y hy hp ha' hb'
  refine ⟨P,g,hg,hbad',fun i => ?_⟩
  have ht := hbad'.triple hg ha' hb'
  obtain ⟨j,hj⟩ := hdir i
  have hne : y j ≠ 0 := by
    intro hz
    obtain ⟨r,_,hr⟩ := hj
    have hi : i ≠ (if i = 0 then 1 else 0) := by split <;> omega
    exact ht.indep _ _ hi (by simp [hr, hz, determinant])
  have hmem : InDirections e f (y j) := by
    cases j with
    | inl j => exact hdu j hne
    | inr j => exact hdv j hne
  exact hmem.scale hj

theorem Bad.reduced (h : Bad A B C D) (ha : Polygon A) (hb : Polygon B)
    (hc : Polygon C) (hd : Polygon D) :
    ∃ A' B' C' D' : PlanarBody, ∃ e f g z : Three,
      Represents A' e ∧ Represents B' f ∧ Represents C' g ∧ Represents D' z ∧
        Bad A' B' C' D' ∧ Interlace e f ∧ Interlace g z ∧
        (∀ i, InDirections e f (g i)) ∧ (∀ i, InDirections e f (z i)) := by
  obtain ⟨A',e,he,h'⟩ := h.sparsify ha hc hd
  obtain ⟨B',f,hf,h''⟩ := h'.swap.sparsify hb hc hd
  have hi := h''.swap.interlace he hf hc hd
  obtain ⟨C',g,hg,h₁,hg'⟩ := hi.restrict he hf hc h''.swap.flip
  obtain ⟨D',z,hz,h₂,hz'⟩ := hi.restrict he hf hd h₁.swap
  exact ⟨A', B', C', D', e, f, g, z, he, hf, hg, hz, h₂.swap.flip, hi,
    h₂.swap.interlace hg hz (Polygon.of_rep he) (Polygon.of_rep hf), hg', hz'⟩

end Planar.Plucker

end
end Refinement

/-! # The Plücker inequalities for four planar bodies

This proves the necessary inequalities of Averkov and Soprunov, *Plücker-type
inequalities for mixed areas and intersection numbers of curve arrangements*,
arXiv:2112.13128, reference [5] of the paper. After the segment case, the
proof uses a simultaneous reduction to the first six directions and the
interlacing of both pairs of triples. This avoids a classification of the
possible arrangements of the normals.
-/

@[expose] public section Plucker
noncomputable section
open Finset
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar

namespace Plucker

variable {A B C D : PlanarBody} {e f g z : Three}

theorem det_smul_left (u v : Point) (r : ℝ) :
    determinant (r • u) v = r * determinant u v := by
  rw [det_swap v _, det_smul, det_swap u v]
  ring

theorem Triple.reindex (h : Triple e) (f : Equiv.Perm (Fin 3)) :
    Triple (e ∘ f) :=
  ⟨(Equiv.sum_comp f e).trans h.balanced, fun _ _ hne => h.indep _ _ (f.injective.ne hne)⟩

theorem Triple.unique_weights (he : Triple e) (hg : Triple g)
    (r : Fin 3 → ℝ) (hp : ∀ i, 0 < r i) (hr : ∀ i, g i = r i • e i)
    (i j : Fin 3) : r i = r j := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨k, hki, hkj⟩ := Plucker.third hij
  have hd := hg.det_third hki (Ne.symm hkj) (Ne.symm hij)
  rw [hr k, hr j, hr i, det_smul_left, det_smul_left, det_smul, det_smul,
    he.det_third hki (Ne.symm hkj) (Ne.symm hij)] at hd
  apply mul_left_cancel₀ (hp k).ne'
  apply mul_right_cancel₀ (he.indep _ _ hki)
  linarith only [hd]

theorem proportional (ha : Represents A e) (hc : Represents C g)
    (he : Triple e) (hg : Triple g) (h : ∀ i, ∃ j, Along (e j) (g i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ T, M T C = r * M T A := by
  choose j hj using h
  have hj' : Function.Injective j := by
    intro a b hab
    apply of_not_not
    intro hne
    apply hg.distinct hne
    exact (hj a).symm.trans (by rw [hab]; exact hj b)
  let f := Equiv.ofBijective j ⟨hj', Finite.surjective_of_injective hj'⟩
  unfold Along at hj
  choose r hp hr using hj
  have eqn := (he.reindex f).unique_weights hg r hp hr
  refine ⟨r 0,hp 0,fun T => ?_⟩
  rw [M_rep hc, M_rep ha, ← Equiv.sum_comp f (fun i => edgeSupport T (e i)), mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hr, edgeSupport_smul T _ (hp i).le, eqn i 0]
  rfl

theorem Bad.not_proportional (h : Bad A B C D) (r : ℝ) (he : ∀ T, M T C = r * M T A) :
    False := by
  unfold Bad at h
  rw [he B, M_comm B A, M_comm C D, he D, M_comm D A] at h
  linarith only [h, mul_nonneg (M_nonneg A C) (M_nonneg B D)]

theorem polygon_inequality (ha : Polygon A) (hb : Polygon B) (hc : Polygon C) (hd : Polygon D) :
    M A B * M C D ≤ M A C * M B D + M A D * M B C := by
  apply le_of_not_gt
  intro h
  obtain ⟨A',B',C',D',e,f,g,z,he,hf,hg,hz,h',hi,hj,hg',hz'⟩ :=
    Bad.reduced h ha hb hc hd
  rcases hi.pure hj hg' hz' with hu | hu
  · obtain ⟨r, _, heq⟩ := proportional he hg hi.left hj.left hu
    exact h'.not_proportional r heq
  · obtain ⟨r, _, heq⟩ := proportional hf hg hi.right hj.left hu
    exact h'.swap.not_proportional r heq

end Plucker

variable {n : ℕ} {B : Mat n}

/-- The indices are allowed to coincide. -/
theorem OrderedGram.plucker (h : OrderedGram B) (i j k l : Fin n) :
    B i j * B k l ≤ B i k * B j l + B i l * B j k := by
  obtain ⟨_, _, _, ⟨P⟩⟩ := h.boundary
  obtain ⟨K, hK, rfl⟩ := P.realize
  have hp (i : Fin n) := Plucker.Polygon.of_rep (hK i)
  have he := Plucker.polygon_inequality (hp i) (hp j) (hp k) (hp l)
  simp only [Plucker.M, mixedMatrix_apply] at he ⊢
  linarith only [he]

theorem Realized.plucker (h : Realized B) (i j k l : Fin n) :
    B i j * B k l ≤ B i k * B j l + B i l * B j k := by
  obtain ⟨K, rfl⟩ := h
  exact (mixedMatrix_gram K (lt_of_le_of_lt (Nat.zero_le _) i.isLt)).plucker i j k l

/-- Product of the entries on the opposite pairs 01 and 23. -/
def X (A : Mat 4) := A 0 1 * A 2 3
/-- Product of the entries on the opposite pairs 02 and 13. -/
def Y (A : Mat 4) := A 0 2 * A 1 3
/-- Product of the entries on the opposite pairs 03 and 12. -/
def Z (A : Mat 4) := A 0 3 * A 1 2

/-- The three opposite-pair products satisfy all triangle inequalities. -/
def Triangle (A : Mat 4) : Prop :=
  X A ≤ Y A + Z A ∧ Y A ≤ X A + Z A ∧ Z A ≤ X A + Y A

/-- At least one triangle inequality on opposite-pair products is an equality. -/
def TriangleEquality (A : Mat 4) : Prop :=
  X A = Y A + Z A ∨ Y A = X A + Z A ∨ Z A = X A + Y A

theorem Realized.triangle {A : Mat 4} (h : Realized A) : Triangle A := by
  refine ⟨h.plucker 0 1 2 3, ?_, ?_⟩
  · simpa only [X,Y,Z,symm_entry h.symm 2 1] using h.plucker 0 2 1 3
  · simpa only [X,Y,Z,symm_entry h.symm 3 2,symm_entry h.symm 3 1] using h.plucker 0 3 1 2

end Planar

end
end Plucker

/-! # Heine's theorem for at most three bodies

We reduce the timelike columns one at a time by subtracting a multiple
of another column until the first null ray. Reversing the operation is
a nonnegative combination of bodies. With at most three columns the
remaining null pairing is realized by explicit segments.
-/

@[expose] public section Heine
noncomputable section
open Matrix Finset
namespace Planar

variable {n : ℕ} {B : Mat n}

theorem Nonnegative.positive_entry (h : Nonnegative B) (hne : B ≠ 0) :
    ∃ i j, 0 < B i j := by
  by_contra! he
  exact hne (Matrix.ext fun i j => le_antisymm (he i j) (h i j))

theorem hollow_small (hb : B.IsSymm) (hn : Nonnegative B) (hz : ∀ i, B i i = 0)
    (hs : n ≤ 3) : Realized B := by
  by_cases h0 : B = 0
  · rw [h0]
    exact realized_zero _
  obtain ⟨i, j, hp⟩ := hn.positive_entry h0
  have hij : i ≠ j := by rintro rfl; rw [hz] at hp; exact lt_irrefl _ hp
  apply Realized.determinants hb hn hz i j hp
  intro k l hki hkj hli hlj hkl
  omega

theorem isolated (h : IndexOne B) (hb : B.IsSymm) (hn : Nonnegative B)
    (i : Fin n) (hi : 0 < B i i) (hz : ∀ j, j ≠ i → B i j = 0) : Realized B := by
  have he (k l : Fin n) (hk : k ≠ i) : B k l = 0 := by
    have hp : 0 < B.toBilin'Aux (unitVec i) (unitVec i) := by rwa [pairing_unitVec]
    have hor : B.toBilin'Aux (unitVec i) (unitVec k) = 0 := by
      rw [pairing_unitVec, hz k hk]
    simpa only [pairing_unitVec] using h.radical hb hp (hn.units i k).1 hor (unitVec l)
  apply Realized.product (fun k => B i k) (fun k => if k = i then 1/2 else 0) (hn i)
  · intro k
    split <;> norm_num
  · intro k l
    by_cases hk : k = i <;> by_cases hl : l = i
    · rw [hk, hl]
      simp
      ring
    · simp [hk, hl, hz l hl]
    · simp [hk, he k l hk, hz k hk]
    · simp [hk, hl, he k l hk]

/-- Indices with a strictly positive diagonal entry. -/
def positiveDiag (B : Mat n) : Finset (Fin n) := univ.filter fun i => 0 < B i i

theorem unitVec_nonneg (i j : Fin n) : 0 ≤ unitVec i j := by
  by_cases h : j = i <;> simp [unitVec, h]

/-- A single reduction, valid in any dimension. -/
theorem reduce_diagonal (h : IndexOne B) (hb : B.IsSymm) (hn : Nonnegative B)
    (i j : Fin n) (hji : j ≠ i) (hi : 0 < B i i) (hij : 0 < B i j) :
    ∃ C : Mat n, IndexOne C ∧ C.IsSymm ∧ Nonnegative C ∧
      positiveDiag C ⊂ positiveDiag B ∧ (Realized C → Realized B) := by
  obtain ⟨a, ha, hz, hpos⟩ := h.null_step hb hn i j hi hij
  let r (k : Fin n) := if k = i then a else 0
  let V (k : Fin n) := unitVec k - r k • unitVec j
  let C := gram B V
  have hc : C.IsSymm := gram_symm hb _
  have he (k l) (hk : k ≠ i) (hl : l ≠ i) : C k l = B k l := by
    simp only [C, gram_apply, V, r, ite_eq_right hk, ite_eq_right hl, zero_smul, sub_zero,
      pairing_unitVec]
  have hci : C i i = 0 := by simpa only [C, gram_apply, V, r, ↓reduceIte] using hz
  have hic (k : Fin n) : 0 ≤ C i k := by
    by_cases hk : k = i
    · rw [hk, hci]
    · simpa only [C, gram_apply, V, r, ↓reduceIte, ite_eq_right hk, zero_smul, sub_zero]
        using hpos k
  refine ⟨C, h.pullback _, hc, ?_, ?_, ?_⟩
  · intro k l
    by_cases hk : k = i
    · rw [hk]
      exact hic _
    by_cases hl : l = i
    · rw [hl, symm_entry hc]
      exact hic _
    rw [he k l hk hl]
    exact hn _ _
  · constructor
    · intro k hk
      have hp := (mem_filter.mp hk).2
      have hki : k ≠ i := by rintro rfl; rw [hci] at hp; exact lt_irrefl _ hp
      exact mem_filter.mpr ⟨mem_univ _, he k k hki hki ▸ hp⟩
    · intro hs
      have hp := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i, hi⟩))).2
      exact (lt_irrefl _) (hci ▸ hp)
  · intro hr
    apply hr.of_gram (fun k => unitVec k + r k • unitVec j)
    · intro k l
      exact add_nonneg (unitVec_nonneg _ _) (mul_nonneg
        (show 0 ≤ r k by unfold r; split <;> first | exact ha.le | exact le_rfl)
          (unitVec_nonneg _ _))
    · intro k l
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        pairing_unitVec, C, gram_apply, V, show r j = 0 by simp [r, hji], zero_smul, sub_zero,
        map_sub, LinearMap.sub_apply]
      ring

theorem heine_realize (hs : n ≤ 3) (hb : B.IsSymm) (hn : Nonnegative B)
    (h : IndexOne B) : Realized B := by
  classical
  generalize hd : (positiveDiag B).card = d
  induction d using Nat.strong_induction_on generalizing B with
  | ind d ih =>
    by_cases hz : ∀ i, B i i = 0
    · exact hollow_small hb hn hz hs
    obtain ⟨i, hi⟩ := not_forall.mp hz
    have hip := lt_of_le_of_ne (hn i i) (Ne.symm hi)
    by_cases he : ∃ j, j ≠ i ∧ 0 < B i j
    · obtain ⟨j, hji, hij⟩ := he
      obtain ⟨C, hc, hcs, hcn, hlt, hr⟩ := reduce_diagonal h hb hn i j hji hip hij
      exact hr (ih _ ((card_lt_card hlt).trans_eq hd) hcs hcn hc rfl)
    · exact isolated h hb hn i hip fun j hj =>
        le_antisymm (not_lt.mp fun hij => he ⟨j, hj, hij⟩) (hn i j)

/-- Corollary 3.4, first equivalence. -/
theorem heine (hs : n ≤ 3) (hb : B.IsSymm) (hn : Nonnegative B) :
    IsMixedArea B ↔ AtMostOnePositive B := by
  constructor
  · intro h
    by_cases hpos : 0 < n
    · exact h.one_positive hb hpos
    · have hz : n = 0 := by omega
      subst n
      exact ⟨isHermitian_iff_isSymm.mpr hb, by simp⟩
  · intro h
    exact (heine_realize hs hb hn ((indexOne_iff hb).mpr h)).isMixed

end Planar

end
end Heine

/-! # The three-body determinant and pairwise inequalities -/

@[expose] public section HeineDeterminant
noncomputable section
open Matrix Finset
namespace Planar

variable {n : ℕ} {B : Mat n}

theorem eigen_sum (h : B.IsHermitian) : (∑ i, h.eigenvalues i) = ∑ i, B i i := by
  simpa [trace] using h.trace_eq_sum_eigenvalues.symm

theorem eigen_prod (h : B.IsHermitian) : (∏ i, h.eigenvalues i) = B.det := by
  simpa using h.det_eq_prod_eigenvalues.symm

theorem eigen_sum_nonneg (h : B.IsHermitian) (hn : Nonnegative B) :
    0 ≤ ∑ i, h.eigenvalues i := by
  rw [eigen_sum]
  exact sum_nonneg fun i _ => hn _ _

theorem AtMostOnePositive.others (h : AtMostOnePositive B) (hb : B.IsHermitian)
    {i j : Fin n} (hi : 0 < hb.eigenvalues i) (hij : i ≠ j) :
    hb.eigenvalues j ≤ 0 := by
  obtain ⟨_, he⟩ := h
  exact le_of_not_gt fun hj => hij (card_le_one.mp he i (mem_filter.mpr ⟨mem_univ _, hi⟩)
    j (mem_filter.mpr ⟨mem_univ _, hj⟩))

variable {A : Mat 3}

theorem AtMostOnePositive.det3 (h : AtMostOnePositive A) (hn : Nonnegative A) :
    0 ≤ A.det := by
  have hb := h.choose
  have ht := eigen_sum_nonneg hb hn
  rw [← eigen_prod hb, Fin.prod_univ_three]
  rw [Fin.sum_univ_three] at ht
  rcases le_or_gt (hb.eigenvalues 0) 0 with h0 | h0
  · rcases le_or_gt (hb.eigenvalues 1) 0 with h1 | h1
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h0 h1) (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 h1.le)
        (h.others hb h1 (by decide))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos h0.le (h.others hb h0 (by decide)))
      (h.others hb h0 (by decide))

theorem eigen_pairs3 (hb : A.IsSymm) (h : A.IsHermitian) :
    h.eigenvalues 0 * h.eigenvalues 1 + h.eigenvalues 0 * h.eigenvalues 2 +
      h.eigenvalues 1 * h.eigenvalues 2 =
      (A 0 0 * A 1 1 - A 0 1 ^ 2) + (A 0 0 * A 2 2 - A 0 2 ^ 2) +
        (A 1 1 * A 2 2 - A 1 2 ^ 2) := by
  have ht := eigen_sum h
  have hd := eigen_prod h
  have he := Matrix.eval_charpoly A 1
  rw [h.charpoly_eq, Fin.prod_univ_three] at he
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at ht
  rw [Fin.prod_univ_three, Matrix.det_fin_three] at hd
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    RCLike.ofReal_real_eq_id, id_eq, map_one, Matrix.det_fin_three,
    Matrix.sub_apply, Matrix.one_apply] at he
  norm_num [symm_entry hb 1 0, symm_entry hb 2 0, symm_entry hb 2 1] at he hd
  linarith only [he, hd, ht]

private theorem pair_not_both_positive {a b c : ℝ} (hp : 0 ≤ a * b * c)
    (hs : a * b + a * c + b * c ≤ 0) (ha : 0 < a) (hb : 0 < b) : False := by
  have hc := nonneg_of_mul_nonneg_right hp (mul_pos ha hb)
  linarith [mul_pos ha hb, mul_nonneg ha.le hc, mul_nonneg hb.le hc]

theorem signature_three (hb : A.IsSymm) (hn : Nonnegative A) :
    AtMostOnePositive A ↔ (∀ i j, i < j → A i i * A j j ≤ A i j ^ 2) ∧ 0 ≤ A.det := by
  constructor
  · intro h
    exact ⟨fun i j _ => ((indexOne_iff hb).mpr h).minor hb hn i j, h.det3 hn⟩
  · rintro ⟨hminor, hd⟩
    let h := Matrix.isHermitian_iff_isSymm.mpr hb
    have hsum := eigen_pairs3 hb h
    have hs : h.eigenvalues 0 * h.eigenvalues 1 + h.eigenvalues 0 * h.eigenvalues 2 +
        h.eigenvalues 1 * h.eigenvalues 2 ≤ 0 := by
      rw [hsum]
      linarith [hminor 0 1 (by decide), hminor 1 2 (by decide), hminor 0 2 (by decide)]
    rw [← eigen_prod h, Fin.prod_univ_three] at hd
    have h01 := pair_not_both_positive hd hs
    have h02 : 0 < h.eigenvalues 0 → 0 < h.eigenvalues 2 → False :=
      pair_not_both_positive (c := h.eigenvalues 1) (by linarith) (by linarith)
    have h12 : 0 < h.eigenvalues 1 → 0 < h.eigenvalues 2 → False :=
      pair_not_both_positive (c := h.eigenvalues 0) (by linarith) (by linarith)
    refine ⟨h, card_le_one.mpr ?_⟩
    intro i hi j hj
    have hp := (mem_filter.mp hi).2
    have hq := (mem_filter.mp hj).2
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h01 hp hq).elim
    · exact (h02 hp hq).elim
    · exact (h01 hq hp).elim
    · rfl
    · exact (h12 hp hq).elim
    · exact (h02 hq hp).elim
    · exact (h12 hq hp).elim
    · rfl

/-- The second characterization of Corollary 3.4, including vanishing
diagonals and singular matrices. -/
theorem heine_three (hb : A.IsSymm) (hn : Nonnegative A) :
    IsMixedArea A ↔ (∀ i j, i < j → A i i * A j j ≤ A i j ^ 2) ∧ 0 ≤ A.det :=
  (heine le_rfl hb hn).trans (signature_three hb hn)

end Planar

end
end HeineDeterminant

/-! # Permutations of the four labels and the three products -/

@[expose] public section Products
noncomputable section
open Matrix Finset
namespace Planar

variable {n m : ℕ} {A : Mat n} {B : Mat 4}

theorem IndexOne.reindex (h : IndexOne A) (φ : Fin m → Fin n) :
    IndexOne (A.submatrix φ φ) := by
  have he : A.submatrix φ φ = gram A (unitVec ∘ φ) := by
    ext i j
    rw [Matrix.submatrix_apply, gram_apply, Function.comp_apply, Function.comp_apply,
      pairing_unitVec]
  rw [he]
  exact h.pullback _

theorem Nonnegative.reindex (h : Nonnegative A) (φ : Fin m → Fin n) :
    Nonnegative (A.submatrix φ φ) := fun _ _ => h _ _

theorem Realized.of_reindex (φ : Equiv.Perm (Fin n)) (h : Realized (A.submatrix φ φ)) :
    Realized A := by
  simpa [Matrix.submatrix_submatrix] using h.reindex φ.symm

theorem symm_reindex (hb : A.IsSymm) (φ : Fin m → Fin n) :
    (A.submatrix φ φ).IsSymm :=
  Matrix.ext fun _ _ => symm_entry hb _ _

theorem Triangle.distinct (h : Triangle B) (hb : B.IsSymm) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    B i j * B k l ≤ B i k * B j l + B i l * B j k := by
  have hzero (a b c : Fin 4) (ha : a ≠ 0) (hb' : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
      (hac : a ≠ c) (hbc : b ≠ c) :
      B 0 a * B b c ≤ B 0 b * B a c + B 0 c * B a b := by
    have hs : (a=1 ∧ b=2 ∧ c=3) ∨ (a=1 ∧ b=3 ∧ c=2) ∨
        (a=2 ∧ b=1 ∧ c=3) ∨ (a=2 ∧ b=3 ∧ c=1) ∨
        (a=3 ∧ b=1 ∧ c=2) ∨ (a=3 ∧ b=2 ∧ c=1) := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> first | contradiction | decide
    obtain ⟨h₁,h₂,h₃⟩ := h
    unfold X Y Z at h₁ h₂ h₃
    rcases hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
        (try simp only [symm_entry hb 2 1, symm_entry hb 3 1,
          symm_entry hb 3 2]) <;> linarith only [h₁,h₂,h₃]
  by_cases hi : i = 0
  · subst i
    exact hzero j k l (Ne.symm hij) (Ne.symm hik) (Ne.symm hil) hjk hjl hkl
  by_cases hj : j = 0
  · subst j
    rw [symm_entry hb i 0]
    linarith only [hzero i k l hi (Ne.symm hjk) (Ne.symm hjl) hik hil hkl]
  by_cases hk : k = 0
  · subst k
    rw [symm_entry hb i 0, symm_entry hb j 0, symm_entry hb i l, symm_entry hb j l]
    linarith only [hzero l i j (Ne.symm hkl) hi hj (Ne.symm hil) (Ne.symm hjl) hij]
  have hl : l = 0 := by omega
  subst l
  rw [symm_entry hb i 0, symm_entry hb j 0, symm_entry hb k 0, symm_entry hb i k,
    symm_entry hb j k]
  linarith only [hzero k i j hk hi hj (Ne.symm hik) (Ne.symm hjk) hij]

theorem equality_relabel (hb : B.IsSymm) (he : TriangleEquality B) :
    ∃ φ : Equiv.Perm (Fin 4), Y (B.submatrix φ φ) = X (B.submatrix φ φ) + Z (B.submatrix φ φ) := by
  rcases he with h | h | h
  · refine ⟨Equiv.swap 1 2, ?_⟩
    norm_num [X,Y,Z,Equiv.swap_apply_def,symm_entry hb 2 1] at h ⊢
    exact h
  · exact ⟨Equiv.refl _, h⟩
  · refine ⟨Equiv.swap 2 3, ?_⟩
    norm_num [X,Y,Z,Equiv.swap_apply_def,symm_entry hb 3 2] at h ⊢
    exact h

theorem hollow_equality (hb : B.IsSymm) (hn : Nonnegative B)
    (hz : ∀ i, B i i = 0) (hp : 0 < B 0 1) (he : Y B = X B + Z B) : Realized B := by
  apply Realized.determinants hb hn hz 0 1 hp
  intro k l hk0 hk1 hl0 hl1 hkl
  unfold X Y Z at he
  rcases (show (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 2) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [show B 1 2 * B 0 3 - B 0 2 * B 1 3 = -(B 0 1 * B 2 3) by linarith,
      abs_neg, abs_of_nonneg (mul_nonneg hp.le (hn _ _))]
  · rw [symm_entry hb 3 2,
      show B 1 3 * B 0 2 - B 0 3 * B 1 2 = B 0 1 * B 2 3 by linarith,
      abs_of_nonneg (mul_nonneg hp.le (hn _ _))]

end Planar

end
end Products

/-! # A real null eigenray of four Lorentz reflections

The coordinate update matrix interpolates between an upper triangular
matrix with positive determinant and twice the given matrix, with negative
determinant. A zero in the open interval produces a positive multiplier
strictly below one. No classification of Lorentz isometries is needed.
-/

@[expose] public section ReflectionParameter
noncomputable section
open Matrix Finset
namespace Planar

variable {B : Mat 4}

theorem AtMostOnePositive.det4 (h : AtMostOnePositive B) (hn : Nonnegative B) :
    B.det ≤ 0 := by
  have hb := h.choose
  have ht := eigen_sum_nonneg hb hn
  rw [← eigen_prod hb, Fin.prod_univ_four]
  rw [Fin.sum_univ_four] at ht
  rcases le_or_gt (hb.eigenvalues 0) 0 with h0 | h0
  · rcases le_or_gt (hb.eigenvalues 1) 0 with h1 | h1
    · rcases le_or_gt (hb.eigenvalues 2) 0 with h2 | h2
      · exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h0 h1) h2)
          (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h0 h1) h2.le)
          (h.others hb h2 (by decide))
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg h0 h1.le) (h.others hb h1 (by decide)))
        (h.others hb h1 (by decide))
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos h0.le (h.others hb h0 (by decide)))
      (h.others hb h0 (by decide))) (h.others hb h0 (by decide))

namespace Reflections

/-- After updates 0 through i−1 the earlier coordinates have been
multiplied by t. This matrix gives the equations for the next updates. -/
def system (B : Mat 4) (t : ℝ) : Mat 4 :=
  Matrix.of fun i j => if j < i then 2*t*B i j else
    if j = i then (1+t)*B i j else 2*B i j

theorem system_apply (B : Mat 4) (t : ℝ) (i j : Fin 4) :
    system B t i j = if j < i then 2*t*B i j else
      if j = i then (1+t)*B i j else 2*B i j := rfl

theorem system_continuous (B : Mat 4) : Continuous (system B) := by
  apply continuous_matrix
  intro i j
  simp only [system_apply]
  split_ifs <;> fun_prop

theorem system_zero (B : Mat 4) : (system B 0).det = ∏ i, B i i := by
  have ht : (system B 0).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [system_apply, h]
  simp [det_of_isUpperTriangular ht, system_apply]

theorem system_one (B : Mat 4) : system B 1 = (2:ℝ) • B := by
  ext i j
  rw [system_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem parameter (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hne : B.det ≠ 0) (hp : ∀ i, 0 < B i i) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ x : Vec 4, x ≠ 0 ∧ system B t *ᵥ x = 0 := by
  have h0 : 0 < (system B 0).det := by
    rw [system_zero]
    exact prod_pos fun i _ => hp i
  have h1 : (system B 1).det < 0 := by
    rw [system_one, det_smul]
    exact mul_neg_of_pos_of_neg (by positivity)
      ((((indexOne_iff hb).mp hi).det4 hn).lt_of_ne hne)
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' (zero_le_one' ℝ)
    (system_continuous B).matrix_det.continuousOn ⟨h1,h0⟩
  exact ⟨t,ht.1,ht.2,Matrix.exists_mulVec_eq_zero_iff.mpr he⟩

end Reflections
end Planar

end
end ReflectionParameter

/-! # The four reflection steps and their cyclic null vectors -/

@[expose] public section Reflections
noncomputable section
open Matrix Finset
namespace Planar.Reflections

variable {B : Mat 4} {t : ℝ} {x : Vec 4}

/-- Scale the first k coordinates by t, leaving the other coordinates unchanged. -/
def updated (t : ℝ) (x : Vec 4) (k : ℕ) : Vec 4 :=
  fun j => if j.val < k then t * x j else x j

theorem updated_step (t : ℝ) (x : Vec 4) (i : Fin 4) :
    updated t x i.val - updated t x (i.val + 1) = ((1-t)*x i) • unitVec i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [updated, unitVec]
    ring
  · have hc : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [updated, hc, unitVec, h]

theorem pairing_unitVec_left (B : Mat 4) (i : Fin 4) (x : Vec 4) :
    B.toBilin'Aux (unitVec i) x = ∑ j, B i j * x j := by
  rw [pairing_dot, unitVec, single_dotProduct, one_mul]
  rfl

theorem updated_pairing (hx : system B t *ᵥ x = 0) (i : Fin 4) :
    2 * B.toBilin'Aux (unitVec i) (updated t x i.val) = (1-t)*x i * B i i := by
  have he : ∑ j, system B t i j * x j = 0 := congrFun hx i
  rw [pairing_unitVec_left, mul_sum]
  have hs (j : Fin 4) :
      2 * (B i j * updated t x i.val j) =
        system B t i j * x j + if j = i then (1-t)*x i*B i i else 0 := by
    by_cases h : j = i
    · subst j
      simp [updated, system_apply]
      ring
    · simp only [system_apply, updated, ite_eq_right h, add_zero, Fin.lt_def]
      split <;> ring
  simp_rw [hs, sum_add_distrib, he, zero_add, sum_ite_eq', mem_univ, ite_true]

/-- Four successive reflection steps returning a strict contraction of the initial vector. -/
structure Cycle (B : Mat 4) where
  /-- Contraction factor strictly between zero and one. -/
  t : ℝ
  pos : 0 < t
  lt : t < 1
  /-- Sequence of vectors whose fourth step closes the scaled cycle. -/
  w : ℕ → Vec 4
  /-- Coefficients of the coordinate vectors in the four successive pair sums. -/
  c : Vec 4
  ne : w 0 ≠ 0
  last : w 4 = t • w 0
  step : ∀ i : Fin 4, w i.val + w (i.val+1) = c i • unitVec i
  height : ∀ i : Fin 4, 2 * B.toBilin'Aux (unitVec i) (w i.val) = c i * B i i

theorem cycle_exists (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hne : B.det ≠ 0) (hp : ∀ i, 0 < B i i) : Nonempty (Cycle B) := by
  obtain ⟨t,ht,ht',x,hx,he⟩ := parameter hb hn hi hne hp
  let w (k : ℕ) := ((-1:ℝ)^k) • updated t x k
  let c (i : Fin 4) := (-1:ℝ)^i.val * ((1-t)*x i)
  have hw : w 0 = x := by funext j; simp [w, updated]
  refine ⟨⟨t,ht,ht',w,c,hw ▸ hx,?_,?_,?_⟩⟩
  · rw [hw]
    funext j
    norm_num [w, updated, j.isLt]
  · intro i
    simp only [w, pow_succ, mul_neg_one, neg_smul, ← sub_eq_add_neg,
      ← smul_sub, updated_step, smul_smul, c]
  · intro i
    rw [show w i.val = ((-1:ℝ)^i.val) • updated t x i.val from rfl,
      map_smul, smul_eq_mul, mul_left_comm, updated_pairing he]
    unfold c
    ring

namespace Cycle

variable (P : Cycle B)

/-- Reflection cycle with all vectors and coordinate coefficients negated. -/
def neg : Cycle B where
  t := P.t
  pos := P.pos
  lt := P.lt
  w i := -P.w i
  c i := -P.c i
  ne := neg_ne_zero.mpr P.ne
  last := by rw [P.last, smul_neg]
  step i := by rw [← neg_add, P.step, neg_smul]
  height i := by rw [map_neg, mul_neg, P.height, neg_mul]

theorem square_step (hb : B.IsSymm) (i : Fin 4) :
    B.toBilin'Aux (P.w (i.val+1)) (P.w (i.val+1)) =
      B.toBilin'Aux (P.w i.val) (P.w i.val) := by
  have hw : P.w (i.val+1) = P.c i • unitVec i - P.w i.val :=
    eq_sub_of_add_eq' (P.step i)
  rw [hw]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    pairing_symm hb (P.w i.val) (unitVec i), pairing_unitVec]
  linarith only [congrArg (fun a : ℝ => P.c i * a) (P.height i)]

theorem null (hb : B.IsSymm) (k : ℕ) (hk : k ≤ 4) :
    B.toBilin'Aux (P.w k) (P.w k) = 0 := by
  have he (j : ℕ) (hj : j ≤ 4) :
      B.toBilin'Aux (P.w j) (P.w j) = B.toBilin'Aux (P.w 0) (P.w 0) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (P.square_step hb ⟨j,hj⟩).trans (ih (by omega))
  have ht := he 4 le_rfl
  rw [P.last] at ht
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at ht
  rw [he k hk]
  apply eq_zero_of_ne_zero_of_mul_left_eq_zero (x := 1 - P.t^2)
  · nlinarith only [P.pos, P.lt, mul_pos P.pos (sub_pos.mpr P.lt)]
  · linarith only [ht]

include P in
theorem orient (hb : B.IsSymm) (hi : IndexOne B) (hne : B.det ≠ 0)
    (hp : ∀ i, 0 < B i i) :
    ∃ Q : Cycle B, 0 < B.toBilin'Aux (unitVec 0) (Q.w 0) := by
  have h0 : 0 < B.toBilin'Aux (unitVec 0) (unitVec 0) := by rw [pairing_unitVec]; exact hp _
  have hz : B.toBilin'Aux (unitVec 0) (P.w 0) ≠ 0 := by
    intro ho
    have hr := hi.radical hb h0 (P.null hb 0 (by decide)).ge ho
    apply hne
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨P.w 0, P.ne, funext fun i => ?_⟩
    exact ((pairing_unitVec_left B i (P.w 0)).symm.trans
      ((pairing_symm hb _ _).trans (hr _)))
  rcases lt_or_gt_of_ne hz with h | h
  · exact ⟨P.neg, by change 0 < B.toBilin'Aux _ (-P.w 0); rw [map_neg]; exact neg_pos.mpr h⟩
  · exact ⟨P,h⟩

end Cycle
end Planar.Reflections

end
end Reflections

end Papers.HeineShephard
