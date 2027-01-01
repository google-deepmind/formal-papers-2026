/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Closure
public import Mathlib.Topology.Order.Compact

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Uniform Slope Gap for Four-Write Polynomial Circuits

Using the certified degree-33 optimizer, compactness of the node cube `[0, 1]^17`,
continuity of Lagrange-interpolant evaluations and of the top-six-coefficient
obstruction `H`, and uniqueness of the optimizer, we establish a uniform positive
slope gap separating all admissible four-write outputs from the optimal slope.
-/

namespace Paper46Gap

open Polynomial Paper46Rows Paper46Factor Paper46Composition Paper46Closure

noncomputable section

private def node (j : Fin 17) : ℝ := ((j.val : ℝ) + 1) / 17

private def nodeSq (j : Fin 17) : ℝ := node j ^ 2

private theorem node_pos (j : Fin 17) : 0 < node j := by
  unfold node
  exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j.val) zero_lt_one) (by norm_num)

private theorem node_mem_Icc (j : Fin 17) : node j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(node_pos j).le, ?_⟩
  unfold node
  rw [div_le_one (by norm_num : (0 : ℝ) < 17)]
  have hj : ((j.val + 1 : ℕ) : ℝ) ≤ ((17 : ℕ) : ℝ) := Nat.cast_le.mpr j.isLt
  simpa using hj

private theorem nodeSq_injective : Function.Injective nodeSq := by
  intro i j hij
  have hprod : (node i - node j) * (node i + node j) = 0 := by
    have hsq : node i ^ 2 = node j ^ 2 := hij
    calc
      (node i - node j) * (node i + node j) = node i ^ 2 - node j ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hpos : 0 < node i + node j := add_pos (node_pos i) (node_pos j)
  have hnode : node i = node j :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')
  have hcast : (i.val : ℝ) = (j.val : ℝ) := by
    have hmul : node i * 17 = node j * 17 := congrArg (· * 17) hnode
    unfold node at hmul
    have h17 : (17 : ℝ) ≠ 0 := by norm_num
    rw [div_mul_cancel₀ _ h17, div_mul_cancel₀ _ h17] at hmul
    exact add_right_cancel hmul
  exact Fin.ext (Nat.cast_injective hcast)

private def lagrangeBasis (j : Fin 17) : ℝ[X] :=
  ∏ m ∈ Finset.univ.erase j, (C ((nodeSq j - nodeSq m)⁻¹) * (X - C (nodeSq m)))

private theorem eval_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, eval_add, ih]

private theorem eval_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.prod_cons, eval_mul, ih]

private theorem coeff_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, coeff_add, ih]

private theorem natDegree_mul_le' (p q : ℝ[X]) :
    (p * q).natDegree ≤ p.natDegree + q.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · by_cases hq : q = 0
    · simp [hq]
    · rw [natDegree_mul hp hq]

private theorem natDegree_prod_le_card {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    have h1 : (f a).natDegree ≤ 1 := hf a (Finset.mem_cons.mpr (Or.inl rfl))
    have h2 : (∏ i ∈ s, f i).natDegree ≤ s.card :=
      ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
    have hmul := natDegree_mul_le' (f a) (∏ i ∈ s, f i)
    omega

private theorem natDegree_sum_le' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) {n : ℕ}
    (hf : ∀ i ∈ s, (f i).natDegree ≤ n) :
    (∑ i ∈ s, f i).natDegree ≤ n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact natDegree_add_le_of_degree_le
      (hf a (Finset.mem_cons.mpr (Or.inl rfl)))
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem lagrangeBasis_natDegree (j : Fin 17) : (lagrangeBasis j).natDegree ≤ 16 := by
  unfold lagrangeBasis
  have hcard : (Finset.univ.erase j).card = 16 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine natDegree_prod_le_card _ _ fun m _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_sub_le _ _).trans
    (max_le natDegree_X_le (by rw [natDegree_C]; exact Nat.zero_le _))

private theorem lagrangeBasis_eval_self (j : Fin 17) :
    (lagrangeBasis j).eval (nodeSq j) = 1 := by
  unfold lagrangeBasis
  rw [eval_prod']
  refine Finset.prod_eq_one fun m hm => ?_
  have hne : nodeSq j - nodeSq m ≠ 0 :=
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hm).1 (nodeSq_injective h.symm)
  rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, inv_mul_cancel₀ hne]

private theorem lagrangeBasis_eval_ne {j k : Fin 17} (hjk : k ≠ j) :
    (lagrangeBasis j).eval (nodeSq k) = 0 := by
  unfold lagrangeBasis
  rw [eval_prod']
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩) ?_
  rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, sub_self, mul_zero]

private theorem eq_zero_of_eval_eq_zero_fin :
    ∀ {n : ℕ} {f : Fin n → ℝ}, Function.Injective f →
      ∀ {q : ℝ[X]}, q.natDegree < n → (∀ i : Fin n, q.eval (f i) = 0) → q = 0
  | 0, _, _, _, hdeg, _ => by omega
  | n + 1, f, hfinj, q, hdeg, hq => by
    by_contra hq0
    obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (hq 0)
    have hX1 : (X - C (f 0)).coeff 1 = 1 := by simp
    have hXne : X - C (f 0) ≠ 0 := by
      intro h
      have h0 : (X - C (f 0)).coeff 1 = 0 := by rw [h, coeff_zero]
      rw [hX1] at h0
      norm_num at h0
    have hrne : r ≠ 0 := by
      intro hr0
      rw [hr0, mul_zero] at hr
      exact hq0 hr
    have hXdeg : (X - C (f 0)).natDegree = 1 := by
      apply le_antisymm
      · exact (natDegree_sub_le _ _).trans
          (max_le natDegree_X_le (by rw [natDegree_C]; exact Nat.zero_le _))
      · exact le_natDegree_of_ne_zero (by rw [hX1]; exact one_ne_zero)
    have hrdeg : r.natDegree < n := by
      have hmul := congrArg natDegree hr
      rw [natDegree_mul hXne hrne, hXdeg] at hmul
      omega
    have hreq : ∀ i : Fin n, r.eval (f i.succ) = 0 := by
      intro i
      have hev := hq i.succ
      rw [hr, eval_mul, eval_sub, eval_X, eval_C] at hev
      have hne : f i.succ - f 0 ≠ 0 :=
        sub_ne_zero.mpr fun h => Fin.succ_ne_zero i (hfinj h)
      exact (mul_eq_zero.mp hev).resolve_left hne
    exact hrne (eq_zero_of_eval_eq_zero_fin (hfinj.comp (Fin.succ_injective n)) hrdeg hreq)

private theorem continuous_sum' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α => (0 : ℝ)))
  | cons a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons.mpr (Or.inl rfl))
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
    have hfun : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      rw [Finset.sum_cons]
    rw [hfun]
    exact h1.add h2

/-- Degree-`≤ 16` polynomial whose odd extension takes value `y j` at `node j`. -/
private def interpPoly (y : Fin 17 → ℝ) : ℝ[X] :=
  ∑ j : Fin 17, C ((node j)⁻¹ * y j) * lagrangeBasis j

private theorem interpPoly_zero : interpPoly 0 = 0 := by
  unfold interpPoly
  refine Finset.sum_eq_zero fun j _ => ?_
  simp

private theorem interpPoly_natDegree (y : Fin 17 → ℝ) : (interpPoly y).natDegree ≤ 16 := by
  unfold interpPoly
  refine natDegree_sum_le' _ _ fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans (lagrangeBasis_natDegree j)

private theorem interpPoly_eval (y : Fin 17 → ℝ) (x : ℝ) :
    (interpPoly y).eval x = ∑ j : Fin 17, ((node j)⁻¹ * (lagrangeBasis j).eval x) * y j := by
  unfold interpPoly
  rw [eval_sum']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C]
  ring

private theorem interpPoly_coeff (y : Fin 17 → ℝ) (k : ℕ) :
    (interpPoly y).coeff k = ∑ j : Fin 17, ((node j)⁻¹ * (lagrangeBasis j).coeff k) * y j := by
  unfold interpPoly
  rw [coeff_sum']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul]
  ring

private theorem interpPoly_eq_self {p : ℝ[X]} (hp : p.natDegree ≤ 16) :
    interpPoly (fun j => (oddPoly p).eval (node j)) = p := by
  let y : Fin 17 → ℝ := fun j => (oddPoly p).eval (node j)
  have hdiff_deg : (interpPoly y - p).natDegree < 17 := by
    have hle : (interpPoly y - p).natDegree ≤ 16 :=
      (natDegree_sub_le _ _).trans (max_le (interpPoly_natDegree y) hp)
    omega
  have hdiff_eval : ∀ m : Fin 17, (interpPoly y - p).eval (nodeSq m) = 0 := by
    intro m
    rw [eval_sub]
    have hi : (interpPoly y).eval (nodeSq m) = p.eval (nodeSq m) := by
      unfold interpPoly
      rw [eval_sum', Finset.sum_eq_single m]
      · rw [eval_mul, eval_C, lagrangeBasis_eval_self, mul_one]
        dsimp only [y]
        rw [oddPoly_eval]
        unfold nodeSq
        rw [← mul_assoc, inv_mul_cancel₀ (node_pos m).ne', one_mul]
      · intro j _ hjm
        rw [eval_mul, eval_C, lagrangeBasis_eval_ne (Ne.symm hjm), mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    rw [hi, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_eval_eq_zero_fin nodeSq_injective hdiff_deg hdiff_eval)

private theorem continuous_interpPoly_eval (x : ℝ) :
    Continuous (fun y : Fin 17 → ℝ => (interpPoly y).eval x) := by
  have hfun : (fun y : Fin 17 → ℝ => (interpPoly y).eval x) =
      fun y => ∑ j : Fin 17, ((node j)⁻¹ * (lagrangeBasis j).eval x) * y j := by
    funext y
    exact interpPoly_eval y x
  rw [hfun]
  exact continuous_sum' Finset.univ
    (fun j (y : Fin 17 → ℝ) => ((node j)⁻¹ * (lagrangeBasis j).eval x) * y j)
    fun j _ => continuous_const.mul (continuous_apply j)

private theorem continuous_oddPoly_interpPoly_eval (x : ℝ) :
    Continuous (fun y : Fin 17 → ℝ => (oddPoly (interpPoly y)).eval x) := by
  have hfun : (fun y : Fin 17 → ℝ => (oddPoly (interpPoly y)).eval x) =
      fun y => x * (interpPoly y).eval (x ^ 2) := by
    funext y
    exact oddPoly_eval (interpPoly y) x
  rw [hfun]
  exact continuous_const.mul (continuous_interpPoly_eval (x ^ 2))

private theorem continuous_interpPoly_coeffVec :
    Continuous (fun y : Fin 17 → ℝ => coeffVec (interpPoly y)) := by
  refine continuous_pi fun i => ?_
  have hfun : (fun y : Fin 17 → ℝ => coeffVec (interpPoly y) i) =
      fun y => ∑ j : Fin 17, ((node j)⁻¹ * (lagrangeBasis j).coeff i.val) * y j := by
    funext y
    exact interpPoly_coeff y i.val
  rw [hfun]
  exact continuous_sum' Finset.univ
    (fun j (y : Fin 17 → ℝ) => ((node j)⁻¹ * (lagrangeBasis j).coeff i.val) * y j)
    fun j _ => continuous_const.mul (continuous_apply j)

private theorem continuous_interpPoly_obstruction :
    Continuous (fun y : Fin 17 → ℝ => obstruction (interpPoly y)) := by
  have hfun : (fun y : Fin 17 → ℝ => obstruction (interpPoly y)) =
      obstructionVec ∘ fun y => coeffVec (interpPoly y) := by
    funext y
    exact (obstructionVec_coeffVec (interpPoly y)).symm
  rw [hfun]
  exact continuous_obstructionVec.comp continuous_interpPoly_coeffVec

private def nodeCube : Set (Fin 17 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 17 => Set.Icc (0 : ℝ) 1

private def feasibleSet : Set (Fin 17 → ℝ) :=
  nodeCube ∩
    (⋂ x ∈ Set.Icc (0 : ℝ) 1,
      {y : Fin 17 → ℝ | (oddPoly (interpPoly y)).eval x ∈ Set.Icc (0 : ℝ) 1}) ∩
    {y : Fin 17 → ℝ | obstruction (interpPoly y) = 0}

private theorem isCompact_feasibleSet : IsCompact feasibleSet := by
  have hcube : IsCompact nodeCube := isCompact_univ_pi fun _ => isCompact_Icc
  have hadmClosed :
      IsClosed (⋂ x ∈ Set.Icc (0 : ℝ) 1,
        {y : Fin 17 → ℝ | (oddPoly (interpPoly y)).eval x ∈ Set.Icc (0 : ℝ) 1}) :=
    isClosed_biInter fun x _ => isClosed_Icc.preimage (continuous_oddPoly_interpPoly_eval x)
  have hobsClosed : IsClosed {y : Fin 17 → ℝ | obstruction (interpPoly y) = 0} :=
    isClosed_eq continuous_interpPoly_obstruction continuous_const
  exact (hcube.inter_right hadmClosed).inter_right hobsClosed

private theorem nonempty_feasibleSet : feasibleSet.Nonempty := by
  refine ⟨0, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro j _
    exact ⟨le_refl _, zero_le_one⟩
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro x _
    rw [interpPoly_zero, oddPoly_eval, eval_zero, mul_zero]
    exact ⟨le_refl 0, zero_le_one⟩
  · change obstruction (interpPoly 0) = 0
    rw [interpPoly_zero]
    unfold obstruction obstructionPoly
    simp only [coeff_zero]
    norm_num

/-- Uniform slope gap separating all admissible four-write outputs from the
unique degree-33 slope maximizer. -/
theorem uniform_slope_gap :
    ∃ (h : ℝ[X]) (ε : ℝ),
      admissible h ∧
      0 < ε ∧
      (∀ p : ℝ[X], admissible p →
        (derivative (oddPoly p)).eval 0 ≤ (derivative (oddPoly h)).eval 0) ∧
      ∀ g : ℝ[X], admissible g → FourWrites ExtendedWrite g →
        (derivative (oddPoly g)).eval 0 + ε ≤ (derivative (oddPoly h)).eval 0 := by
  obtain ⟨z, h, c, _hz, _hF, _he, ha, _hd, hc, hf, hQ, hQd, hΔ, hopt⟩ :=
    optimality_with_obstruction
  have hobs_h : 0 < obstruction h := by
    rw [hf, obstruction_monic_square hQ hQd c]
    exact mul_pos (mul_pos (by norm_num) (pow_pos hc 5)) hΔ
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    isCompact_feasibleSet.exists_isMaxOn nonempty_feasibleSet
      (continuous_interpPoly_eval 0).continuousOn
  let g₀ : ℝ[X] := interpPoly y₀
  have hg₀_adm : admissible g₀ := by
    refine ⟨interpPoly_natDegree y₀, fun x hx => ?_⟩
    have hmem := hy₀_mem.1.2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hmem
    exact hmem x hx
  have hg₀_obs : obstruction g₀ = 0 := hy₀_mem.2
  obtain ⟨hg₀_le, hg₀_eq⟩ := hopt g₀ hg₀_adm
  have hg₀_lt : (derivative (oddPoly g₀)).eval 0 < (derivative (oddPoly h)).eval 0 := by
    refine lt_of_le_of_ne hg₀_le fun heq => ?_
    have hgh : g₀ = h := hg₀_eq heq
    rw [hgh] at hg₀_obs
    exact hobs_h.ne' hg₀_obs
  refine ⟨h, (derivative (oddPoly h)).eval 0 - (derivative (oddPoly g₀)).eval 0,
    ha, sub_pos.mpr hg₀_lt, fun p hp => (hopt p hp).1, ?_⟩
  intro g hg hfw
  let y : Fin 17 → ℝ := fun j => (oddPoly g).eval (node j)
  have hy_interp : interpPoly y = g := interpPoly_eq_self hg.1
  have hy_mem : y ∈ feasibleSet := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j _
      exact hg.2 (node j) (node_mem_Icc j)
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro x hx
      rw [hy_interp]
      exact hg.2 x hx
    · change obstruction (interpPoly y) = 0
      rw [hy_interp]
      have hv : coeffVec g ∈ closure (FourWriteCoeffs ExtendedWrite) :=
        subset_closure ⟨g, hfw, rfl⟩
      exact (obstructionVec_coeffVec g).symm.trans (obstructionVec_vanishes_on_closure hv)
  have hle_eval : g.eval 0 ≤ g₀.eval 0 := by
    have hmax : (interpPoly y).eval 0 ≤ (interpPoly y₀).eval 0 := hy₀_max hy_mem
    rwa [hy_interp] at hmax
  have hle_deriv : (derivative (oddPoly g)).eval 0 ≤ (derivative (oddPoly g₀)).eval 0 := by
    rw [slope_eq, slope_eq]
    exact hle_eval
  calc
    (derivative (oddPoly g)).eval 0 +
        ((derivative (oddPoly h)).eval 0 - (derivative (oddPoly g₀)).eval 0)
      ≤ (derivative (oddPoly g₀)).eval 0 +
        ((derivative (oddPoly h)).eval 0 - (derivative (oddPoly g₀)).eval 0) :=
        add_le_add hle_deriv (le_refl _)
    _ = (derivative (oddPoly h)).eval 0 := by ring

end

end Paper46Gap

end

end Papers.other_five_squarings
