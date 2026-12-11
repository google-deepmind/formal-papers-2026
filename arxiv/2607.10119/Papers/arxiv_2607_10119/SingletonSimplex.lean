module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2607_10119.SingletonComplementCurve

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-!
# Minimizing a sum over a probability simplex

A one-coordinate perturbation on each side of a cut in the curvature controls
the form of the minimizers needed for the singleton entropy bound.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators Topology
open Set Filter

variable {ι : Type*} [Fintype ι]

private def probabilitySimplex : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem probabilitySimplex_le_one {p : ι → ℝ} (hp : p ∈ probabilitySimplex) (i : ι) :
    p i ≤ 1 := by
  classical
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)

private theorem isCompact_probabilitySimplex : IsCompact (probabilitySimplex : Set (ι → ℝ)) := by
  have hc : IsClosed (probabilitySimplex : Set (ι → ℝ)) := by
    rw [show (probabilitySimplex : Set (ι → ℝ)) =
      (⋂ i : ι, {p : ι → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} by
        ext p
        simp [probabilitySimplex]]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ (fun i _ ↦ continuous_apply i)) continuous_const)
  have hbox : IsCompact (Icc (0 : ι → ℝ) 1) := isCompact_Icc
  refine hbox.of_isClosed_subset hc ?_
  exact fun p hp ↦ ⟨hp.1, probabilitySimplex_le_one hp⟩

private theorem sum_two_replacements [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (p : ι → ℝ) (x y : ℝ) (φ : ℝ → ℝ) :
    ∑ k, φ (Function.update (Function.update p i x) j y k) =
      (∑ k, φ (p k)) - φ (p i) - φ (p j) + φ x + φ y := by
  have hg (f : ι → ℝ) (i : ι) (a : ℝ) :
      φ ∘ Function.update f i a = Function.update (φ ∘ f) i (φ a) := by
    funext k
    by_cases he : k = i <;> simp [he, Function.comp_def]
  change ∑ k, (φ ∘ Function.update (Function.update p i x) j y) k = _
  rw [hg, hg, Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
    Finset.sum_update_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
    Finset.sdiff_singleton_eq_erase]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
  simp only [Function.comp_apply]
  ring

private theorem minimizing_pair {φ : ℝ → ℝ} {p : ι → ℝ}
    (hp : p ∈ probabilitySimplex) (hmin : IsMinOn (fun p ↦ ∑ i, φ (p i)) (probabilitySimplex) p)
    {i j : ι} (hij : i ≠ j) (t : ℝ) (hi : 0 ≤ p i + t) (hj : 0 ≤ p j - t) :
    φ (p i) + φ (p j) ≤ φ (p i + t) + φ (p j - t) := by
  classical
  let w := Function.update (Function.update p i (p i + t)) j (p j - t)
  have hw : w ∈ probabilitySimplex := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · by_cases hkj : k = j
      · subst k
        simpa only [w, Function.update_self] using hj
      · by_cases hki : k = i
        · subst k
          simpa only [w, Function.update_of_ne hkj, Function.update_self] using hi
        · simpa only [w, Function.update_of_ne hkj, Function.update_of_ne hki] using hp.1 k
    · change ∑ k, id (w k) = 1
      rw [sum_two_replacements hij]
      dsimp only [id]
      linarith [hp.2]
  have hle := hmin hw
  change ∑ k, φ (p k) ≤ ∑ k, φ (w k) at hle
  rw [sum_two_replacements hij] at hle
  linarith

private theorem deriv_eq_at_minimizing_pair {φ : ℝ → ℝ} {p : ι → ℝ}
    (hp : p ∈ probabilitySimplex) (hmin : IsMinOn (fun p ↦ ∑ i, φ (p i)) (probabilitySimplex) p)
    {i j : ι} (hij : i ≠ j) (hi : 0 < p i) (hj : 0 < p j)
    (hφi : DifferentiableAt ℝ φ (p i)) (hφj : DifferentiableAt ℝ φ (p j)) :
    deriv φ (p i) = deriv φ (p j) := by
  let f (t : ℝ) := φ (p i + t) + φ (p j - t)
  have hminf : IsMinOn f (Icc (-(p i)) (p j)) 0 := by
    intro t ht
    change φ (p i + 0) + φ (p j - 0) ≤ f t
    rw [add_zero, sub_zero]
    exact minimizing_pair hp hmin hij t (by linarith [ht.1]) (by linarith [ht.2])
  have hn : Icc (-(p i)) (p j) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hj
  have hzero := (hminf.isLocalMin hn).deriv_eq_zero
  have hplus : HasDerivAt (fun t : ℝ ↦ p i + t) 1 0 := by
    exact (hasDerivAt_id (0 : ℝ)).const_add (p i)
  have hminus : HasDerivAt (fun t : ℝ ↦ p j - t) (-1) 0 := by
    exact (hasDerivAt_id (0 : ℝ)).const_sub (p j)
  have hd₁ := (show DifferentiableAt ℝ φ (p i + 0) by simpa using hφi).hasDerivAt.comp 0 hplus
  have hd₂ := (show DifferentiableAt ℝ φ (p j - 0) by simpa using hφj).hasDerivAt.comp 0 hminus
  have hd : HasDerivAt f (deriv φ (p i) - deriv φ (p j)) 0 := by
    have hd := hd₁.add hd₂
    change HasDerivAt f (deriv φ (p i + 0) * 1 + deriv φ (p j - 0) * (-1)) 0 at hd
    rw [add_zero, sub_zero, mul_one, mul_neg, mul_one, ← sub_eq_add_neg] at hd
    exact hd
  exact sub_eq_zero.mp (hd.deriv.symm.trans hzero)

private theorem pair_not_both_above {φ : ℝ → ℝ} {p : ι → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hφ : StrictConcaveOn ℝ (Ioo a 1) φ)
    (hp : p ∈ probabilitySimplex) (hmin : IsMinOn (fun p ↦ ∑ i, φ (p i)) (probabilitySimplex) p)
    {i j : ι} (hij : i ≠ j) (hi : p i ∈ Ioo a 1) (hj : p j ∈ Ioo a 1) : False := by
  let ε := min (min (p i - a) (1 - p i)) (min (p j - a) (1 - p j)) / 2
  have hε : 0 < ε := by dsimp only [ε]; exact half_pos (lt_min (lt_min (by linarith [hi.1])
    (by linarith [hi.2])) (lt_min (by linarith [hj.1]) (by linarith [hj.2])))
  have hsmall : ∀ b : ℝ, min (min (p i - a) (1 - p i)) (min (p j - a) (1 - p j)) ≤ b → ε < b :=
    fun b hb ↦ by dsimp only [ε] at hε ⊢; linarith
  have hi₁ : p i - ε ∈ Ioo a 1 := by
    refine ⟨?_, by linarith [hi.2]⟩
    linarith [hsmall _ ((min_le_left _ _).trans (min_le_left _ _))]
  have hi₂ : p i + ε ∈ Ioo a 1 := by
    refine ⟨by linarith [hi.1], ?_⟩
    linarith [hsmall _ ((min_le_left _ _).trans (min_le_right _ _))]
  have hj₁ : p j - ε ∈ Ioo a 1 := by
    refine ⟨?_, by linarith [hj.2]⟩
    linarith [hsmall _ ((min_le_right _ _).trans (min_le_left _ _))]
  have hj₂ : p j + ε ∈ Ioo a 1 := by
    refine ⟨by linarith [hj.1], ?_⟩
    linarith [hsmall _ ((min_le_right _ _).trans (min_le_right _ _))]
  have hmid (x : ℝ) (hx₁ : x - ε ∈ Ioo a 1) (hx₂ : x + ε ∈ Ioo a 1) :
      φ (x - ε) / 2 + φ (x + ε) / 2 < φ x := by
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    have h := hφ.2 hx₁ hx₂ (by intro he; linarith) hpos hpos (by norm_num)
    have hx : (1 / 2 : ℝ) • (x - ε) + (1 / 2 : ℝ) • (x + ε) = x := by
      simp only [smul_eq_mul]
      ring
    rw [hx] at h
    change (1 / 2 : ℝ) * φ (x - ε) + (1 / 2 : ℝ) * φ (x + ε) < φ x at h
    convert h using 1
    ring
  have hlo := minimizing_pair hp hmin hij (-ε)
    (by linarith [hi₁.1]) (by linarith [hj₂.1])
  have hhi := minimizing_pair hp hmin hij ε
    (by linarith [hi₂.1]) (by linarith [hj₁.1])
  rw [← sub_eq_add_neg, sub_neg_eq_add] at hlo
  linarith [hmid (p i) hi₁ hi₂, hmid (p j) hj₁ hj₂]

/-- A sum of one-variable terms is nonnegative throughout the simplex if
the unit-vector case and the profiles with one larger coordinate are nonnegative,
under the stated curvature and boundary conditions. -/
private theorem simplex_sum_nonneg_of_one_large (hcard : 2 ≤ Fintype.card ι)
    {φ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hc : Continuous φ) (hd : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ φ x)
    (hsmall : StrictMonoOn (deriv φ) (Ioc 0 a)) (hlarge : StrictConcaveOn ℝ (Ioo a 1) φ)
    (hsplit : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo 0 y, φ t + φ (y - t) < φ 0 + φ y)
    (hzero : φ 0 = 0) (hone : φ 1 = 0)
    (hcurve : ∀ t ∈ Icc (1 / (Fintype.card ι : ℝ)) 1,
      0 ≤ φ t + ((Fintype.card ι : ℝ) - 1) * φ ((1 - t) / ((Fintype.card ι : ℝ) - 1)))
    {p : ι → ℝ} (hp : p ∈ probabilitySimplex) : 0 ≤ ∑ i, φ (p i) := by
  classical
  have hpos : 0 < Fintype.card ι := by omega
  let : Nonempty ι := Fintype.card_pos_iff.mp hpos
  have hcompact : IsCompact (probabilitySimplex : Set (ι → ℝ)) := isCompact_probabilitySimplex
  have hsumc : Continuous (fun y : ι → ℝ ↦ ∑ i, φ (y i)) :=
    continuous_finsetSum _ (fun i _ ↦ hc.comp (continuous_apply i))
  obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn ⟨p, hp⟩ hsumc.continuousOn
  refine le_trans ?_ (hmin hp)
  change 0 ≤ ∑ i, φ (z i)
  have hz1 (i : ι) : z i ≤ 1 := probabilitySimplex_le_one hz i
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  have hmax (i : ι) : z i ≤ z j := hj i (Finset.mem_univ i)
  have hsumP : (∑ i, z i) = 1 := hz.2
  have hsumJ : (∑ i ∈ Finset.univ.erase j, z i) + z j = 1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), hsumP]
  let q : ℝ := Fintype.card ι
  have hq : 0 < q := Nat.cast_pos.mpr hpos
  have hq' : 0 < q - 1 := by
    have he : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hcard
    linarith
  have ht : 1 / q ≤ z j := by
    rw [div_le_iff₀ hq]
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hmax i)
    simpa only [hsumP, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm (z j), q]
      using hb
  by_cases h1 : z j = 1
  · have hz0 (i : ι) (hi : i ∈ Finset.univ.erase j) : z i = 0 := by
      have h := Finset.single_le_sum (fun k _ ↦ hz.1 k) hi
      exact le_antisymm (by linarith) (hz.1 i)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), h1, hone, add_zero]
    exact Finset.sum_nonneg fun i hi ↦ by rw [hz0 i hi, hzero]
  have hzlt (i : ι) : z i < 1 := (hmax i).trans_lt (lt_of_le_of_ne (hz1 j) h1)
  have hzposJ : 0 < z j := (one_div_pos.mpr hq).trans_le ht
  have hzpos (i : ι) : 0 < z i := by
    by_contra! hi
    have he : z i = 0 := le_antisymm hi (hz.1 i)
    have hij : i ≠ j := fun h ↦ hzposJ.ne' (h ▸ he)
    obtain ⟨t, ht', hlt⟩ := hsplit (z j) ⟨hzposJ, hzlt j⟩
    have hb := minimizing_pair hz hmin hij t (by rw [he, zero_add]; exact ht'.1.le)
      (sub_nonneg.mpr ht'.2.le)
    rw [he, zero_add] at hb
    exact (not_lt_of_ge hb) hlt
  have hlow (i : ι) (hij : i ≠ j) : z i ∈ Ioc 0 a := by
    refine ⟨hzpos i, ?_⟩
    by_contra! h
    exact pair_not_both_above ha hlarge hz hmin hij ⟨h, hzlt i⟩
      ⟨h.trans_le (hmax i), hzlt j⟩
  let : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k, hkj⟩ := exists_ne j
  have heq (i : ι) (hij : i ≠ j) : z i = z k := by
    by_cases hik : i = k
    · rw [hik]
    apply hsmall.injOn (hlow i hij) (hlow k hkj)
    exact deriv_eq_at_minimizing_pair hz hmin hik (hzpos i) (hzpos k)
      (hd _ ⟨hzpos i, hzlt i⟩) (hd _ ⟨hzpos k, hzlt k⟩)
  have hCardMul (f : ℝ → ℝ) :
      ∑ i ∈ Finset.univ.erase j, f (z i) = (q - 1) * f (z k) := by
    calc
      _ = ∑ _i ∈ Finset.univ.erase j, f (z k) :=
        Finset.sum_congr rfl fun i hi ↦ congrArg f (heq i (Finset.mem_erase.mp hi).1)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Nat.cast_sub hpos]
        simp only [Nat.cast_one, q]
  have hs : z k = (1 - z j) / (q - 1) := by
    have he := hCardMul id
    dsimp only [id] at he
    apply (eq_div_iff hq'.ne').mpr
    linarith
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hCardMul, hs, add_comm]
  exact hcurve (z j) ⟨ht, hz1 j⟩

private theorem singletonComplement_transfer {α : ℝ} (hα : 0 < α)
    (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ t ∈ Ioo 0 y, singletonComplementIntegrand α t + singletonComplementIntegrand α (y - t) <
      singletonComplementIntegrand α 0 + singletonComplementIntegrand α y := by
  let φ := singletonComplementIntegrand α
  let d := Real.log (1 - y) + 1 + α * (Real.log (y / 2) + 1)
  let b := Real.exp ((d - 2) / α)
  let t := min (y / 2) b / 2
  have hy₀ : 0 < y := hy.1
  have hy₁ : y < 1 := hy.2
  have hb : 0 < b := Real.exp_pos _
  have ht₀ : 0 < t := half_pos (lt_min (half_pos hy₀) hb)
  have hty : t < y / 2 := by
    dsimp only [t] at ht₀ ⊢
    linarith [min_le_left (y / 2) b]
  have htb : t < b := by
    dsimp only [t] at ht₀ ⊢
    linarith [min_le_right (y / 2) b]
  have ht₁ : t < 1 := by linarith
  have hd : DifferentiableOn ℝ φ (interior (Icc (y / 2) y)) := by
    rw [interior_Icc]
    intro z hz
    exact (hasDerivAt_singletonComplementIntegrand α (by linarith [hz.1])
      (hz.2.trans hy₁)).differentiableAt.differentiableWithinAt
  have hderiv (z : ℝ) (hz : z ∈ interior (Icc (y / 2) y)) : d ≤ deriv φ z := by
    rw [interior_Icc] at hz
    rw [(hasDerivAt_singletonComplementIntegrand α (by linarith [hz.1])
      (hz.2.trans hy₁)).deriv]
    have h₁ := Real.log_le_log (sub_pos.mpr hy₁) (show 1 - y ≤ 1 - z by linarith [hz.2])
    have h₂ := Real.log_le_log (half_pos hy₀) hz.1.le
    dsimp only [d]
    linarith [mul_le_mul_of_nonneg_left h₂ hα.le]
  have hvar := (convex_Icc (y / 2) y).mul_sub_le_image_sub_of_le_deriv
    (continuous_singletonComplementIntegrand α).continuousOn hd hderiv (y - t)
    ⟨by linarith, by linarith⟩ y ⟨by linarith, le_rfl⟩ (by linarith)
  have hφt : φ t ≤ t + α * t * Real.log t := by
    have h := Real.negMulLog_le_one_sub_self (x := 1 - t) (sub_nonneg.mpr ht₁.le)
    rw [Real.negMulLog_eq_neg] at h
    change -((1 - t) * Real.log (1 - t)) ≤ _ at h
    rw [← neg_mul] at h
    unfold φ singletonComplementIntegrand
    linarith
  have hlog := Real.log_lt_log ht₀ htb
  change Real.log t < Real.log (Real.exp ((d - 2) / α)) at hlog
  rw [Real.log_exp, lt_div_iff₀ hα] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog ht₀
  have hvar' : d * t ≤ φ y - φ (y - t) := by
    simpa only [sub_sub_cancel] using hvar
  refine ⟨t, ⟨ht₀, by linarith⟩, ?_⟩
  change φ t + φ (y - t) < φ 0 + φ y
  have hφ0 : φ 0 = 0 := by simp [φ, singletonComplementIntegrand]
  rw [hφ0, zero_add]
  linarith [show t * (Real.log t * α) = α * t * Real.log t by ring,
    show t * (d - 2) = d * t - 2 * t by ring]

/-- The entropy comparison underlying Lemma 4.4 for all finite probability vectors. -/
theorem singletonComplement_sum_nonneg (hcard : 3 ≤ Fintype.card ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    let q : ℝ := Fintype.card ι
    let α := (q - 1) * (Real.log q - Real.log (q - 1)) / Real.log q
    0 ≤ ∑ i, singletonComplementIntegrand α (p i) := by
  dsimp only
  let q : ℝ := Fintype.card ι
  let α := (q - 1) * (Real.log q - Real.log (q - 1)) / Real.log q
  have hq : 3 ≤ q := by dsimp only [q]; exact_mod_cast hcard
  have hα : 0 < α := by
    refine div_pos (mul_pos (by linarith) (sub_pos.mpr ?_)) (Real.log_pos (by linarith))
    exact Real.log_lt_log (by linarith) (by linarith)
  have ha : 0 ≤ α / (1 + α) := div_nonneg hα.le (by linarith)
  change 0 ≤ ∑ i, singletonComplementIntegrand α (p i)
  refine simplex_sum_nonneg_of_one_large (by omega) ha
    (continuous_singletonComplementIntegrand α)
    (fun x hx ↦ (hasDerivAt_singletonComplementIntegrand α hx.1 hx.2).differentiableAt)
    (strictMonoOn_deriv_singletonComplementIntegrand hα)
    (strictConcaveOn_singletonComplementIntegrand hα)
    (singletonComplement_transfer hα) (by simp [singletonComplementIntegrand])
    (by simp [singletonComplementIntegrand]) ?_ ⟨hp, hsum⟩
  exact fun t ht ↦ singletonComplementCurve_nonneg hq ht.1 ht.2

end

end Papers.arxiv_2607_10119
