/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.AncillaTraceDistance
public import Papers.arxiv_2611_30220.CalibratedCurve
public import Papers.arxiv_2611_30220.OptimalContinuity

/-! # The sharp unit coefficient and the one-label case of Theorem 14 -/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.ConditionalContinuity

open Matrix Set Filter ClassicalCurve Measurement Pinching Quadratic Representations
open MixedQubit SpectralContinuity Continuity Ancilla
open scoped BigOperators MatrixOrder ComplexOrder Kronecker Topology

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

omit [Fintype X] [Fintype D] [DecidableEq D] in
/-- With identical quantum signals the joint matrix is a product with the prior. -/
theorem joint_identical (p : X → ℝ) (P : Matrix D D ℂ) :
    jointState (fun x ↦ p x • P) = (diagonal fun i ↦ (p i : ℂ)) ⊗ₖ P := by
  ext ⟨x,i⟩ ⟨y,j⟩
  change (if x = y then (p x • P) i j else 0) = (diagonal fun z ↦ (p z : ℂ)) x y * P i j
  by_cases h : x = y
  · subst y
    simp [Matrix.smul_apply, Complex.real_smul]
  · simp [h]

/-- On a one-label ensemble the joint and marginal are the same up to reindexing. -/
theorem conditional_one_label (A : X → Matrix D D ℂ) (hn : Fintype.card X = 1) :
    conditionalQ A = 0 := by
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hn
  let f : X × D ≃ D := Equiv.uniqueProd D X
  have hj : jointState A = (A default).submatrix f f := by
    ext ⟨x,i⟩ ⟨y,j⟩
    rw [Subsingleton.elim x default, Subsingleton.elim y default]
    simp [jointState, f]
  rw [conditionalQ, hj, reindex_subentropy, Fintype.sum_unique, sub_self]

/-- Every smaller coefficient fails arbitrarily close to zero for each label and signal
dimension in Theorem 14. The examples have identical pure signals. -/
theorem cq_lipschitz_sharp_near_zero (hx : 2 ≤ Fintype.card X) (hd : 1 ≤ Fintype.card D)
    {c ε : ℝ} (hc : c < 1) (hε : 0 < ε) :
    ∃ A B : X → Matrix D D ℂ, (∀ x, (A x).PosSemidef) ∧ (∑ x, A x).trace = 1 ∧
      (∀ x, (B x).PosSemidef) ∧ (∑ x, B x).trace = 1 ∧
      let d := traceDistance (jointState A) (jointState B)
      d ∈ Ioo 0 ε ∧ c * d < |conditionalQ A - conditionalQ B| := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card X = m + 2 := ⟨_, (Nat.sub_add_cancel hx).symm⟩
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) (min ε (uniformError m)) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_rfl, lt_min hε (uniform_endpoint_pos m)⟩
  obtain ⟨δ, hδ, hratio⟩ := (hevent.and ((modulus_div_radius_tendsto_one m).eventually
    (Ioi_mem_nhds hc))).exists
  obtain ⟨p, q, hp, hq, hdδ, hv⟩ := classical_modulus_attained m hm hδ.1.le
  rw [min_eq_left (hδ.2.le.trans (min_le_right ..))] at hdδ
  obtain ⟨j⟩ : Nonempty D := Fintype.card_pos_iff.mp hd
  let v (i : D) : ℂ := if i = j then 1 else 0
  have hvv : amplitude v v = 1 := by simp [amplitude, dotProduct, v]
  obtain ⟨hP, ht⟩ := projector_density v hvv
  obtain ⟨ha, hta⟩ := blocks_density p hp (fun _ ↦ projector v) (fun _ ↦ ⟨hP, ht⟩)
  obtain ⟨hb, htb⟩ := blocks_density q hq (fun _ ↦ projector v) (fun _ ↦ ⟨hP, ht⟩)
  refine ⟨_, _, ha, hta, hb, htb, ?_⟩
  let A := fun x ↦ p x • projector v
  let B := fun x ↦ q x • projector v
  change traceDistance (jointState A) (jointState B) ∈ Ioo 0 ε ∧
    c * traceDistance (jointState A) (jointState B) < |conditionalQ A - conditionalQ B|
  have hdist : traceDistance (jointState A) (jointState B) = δ := by
    rw [show jointState A = _ from joint_identical p _, show jointState B =
      _ from joint_identical q _,
      traceDistance_product_right _ _ _ hP ht, diagonal_traceDistance, hdδ]
  rw [hdist,
    show conditionalQ A = _ from conditional_identical p (mem_simplexWeights.mp hp).2 v hvv,
    show conditionalQ B = _ from conditional_identical q (mem_simplexWeights.mp hq).2 v hvv, hv]
  exact ⟨⟨hδ.1, hδ.2.trans_le (min_le_left ..)⟩, (lt_div_iff₀ hδ.1).mp hratio⟩

end Papers.arxiv_2611_30220.ConditionalContinuity
