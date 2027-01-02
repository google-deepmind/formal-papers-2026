/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RowResolvent
public import Papers.arxiv_2612_50207.RotationDiagonal
import Mathlib.Tactic

/-! # Concentration of the individual row corrections about their observed average -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Matrix WithLp Real Set Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

private theorem two_opNorm_le (A : Matrix (Fin 2) (Fin 2) ℝ) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i j, |A i j| ≤ b) : ‖A‖ ≤ 4*b := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hrow (i : Fin 2) : |(A *ᵥ ofLp v) i| ≤ 2*b*‖v‖ := by
    change |∑ j, A i j * v j| ≤ _
    calc
      _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 2, b*‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (h _ _) (PiLp.norm_apply_le v j) (abs_nonneg _) hb
      _ = _ := by simp; ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖toLp 2 (A *ᵥ ofLp v)‖^2 ≤ _
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hh (i : Fin 2) := pow_le_pow_left₀ (abs_nonneg _) (hrow i) 2
  simp only [sq_abs] at hh
  nlinarith only [hh 0, hh 1, sq_nonneg (b*‖v‖)]

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ I
local notation:max "e" i:arg => EuclideanSpace.single i (1 : ℝ)
local notation "design" r => viewData (observationColumns r) id

private def pairEvent (dim : 2 ≤ N) (x y g t : ℝ) (a b : Fin 2) (i j : Fin n) :
    Set (I → E) :=
  {z | let A := symmetricRowKernel dim x y g a b z
       4*(2/g)*t < √n * (⟪e i,A (e i)⟫ - ⟪e j,A (e j)⟫)}

private theorem deterministic_row_deviation (dim : 2 ≤ N) {x y g t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (ht : 0 ≤ t) (hn : 0 < n)
    (z : I → E) (hgap : g ≤ leadingRidgeGap dim x y (empiricalGram (viewData z id)))
    (hpair : ∀ a b i j, z ∉ pairEvent dim x y g t a b i j) (i : Fin n) :
    ‖rowResolventGram dim x y (viewData z id) i - meanRowResolventGram dim x y (viewData z id)‖
      ≤ 16/g*(t/√n) := by
  let G := rowResolventGram dim x y (viewData z id)
  let m := meanRowResolventGram dim x y (viewData z id)
  let B := 4/g*(t/√n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn'
  have hdiff (a b : Fin 2) (k l : Fin n) : G k a b - G l a b ≤ B := by
    let A := symmetricRowKernel dim x y g a b z
    have h : √n*(⟪e k,A (e k)⟫ - ⟪e l,A (e l)⟫) ≤ 4*(2/g)*t :=
      le_of_not_gt (hpair a b k l)
    dsimp only [A] at h
    rw [symmetricRowKernel_diagonal dim hx hy hg z a b k hgap,
      symmetricRowKernel_diagonal dim hx hy hg z a b l hgap] at h
    change √n * (2*G k a b - 2*G l a b) ≤ _ at h
    dsimp [B]
    rw [← mul_div_assoc, le_div_iff₀ hs]
    linarith only [h, show 4*(2/g)*t = 2*(4/g*t) by ring]
  have hab (a b : Fin 2) : |(G i-m) a b| ≤ B := by
    have hmean : (G i-m) a b = (∑ j, (G i a b-G j a b))/(n:ℝ) := by
      simp only [m, meanRowResolventGram, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, G]
      field_simp
    rw [hmean, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc
      _ ≤ ∑ j, |G i a b-G j a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, B := Finset.sum_le_sum fun j _ ↦
        abs_le.mpr ⟨by linarith only [hdiff a b j i], hdiff a b i j⟩
      _ = _ := by simp [mul_comm]
  exact (two_opNorm_le _ (show 0 ≤ B by dsimp [B]; positivity) hab).trans_eq (by dsimp [B]; ring)

/-- A bad event for the maximum over rows. The center is the mean of the same row matrices. -/
def rowResolventDeviationExceeds (dim : 2 ≤ N) (x y u : ℝ)
    (r : Fin n → F) : Prop :=
  ∃ i, u < ‖rowResolventGram dim x y (design r) i - meanRowResolventGram dim x y (design r)‖

theorem measurableSet_rowResolventDeviationExceeds (dim : 2 ≤ N) (x y u : ℝ) :
    MeasurableSet {r : Fin n → F | rowResolventDeviationExceeds dim x y u r} := by
  have hm (i : Fin n) := (measurable_rowResolventGram (n := n) dim x y i).comp
    (show Measurable (observationColumns (n := n) (J := I)) by unfold observationColumns; fun_prop)
  have hav : Measurable (fun r : Fin n → F ↦ meanRowResolventGram dim x y (design r)) := by
    unfold meanRowResolventGram
    fun_prop
  simp only [rowResolventDeviationExceeds, ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const ((hm i).sub hav).norm

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem column_pair_tail (ν : Measure (I → E)) [IsProbabilityMeasure ν]
    (hrot : ∀ O : E ≃ₗᵢ[ℝ] E, ν.map (fun z j ↦ O (z j)) = ν)
    (dim : 2 ≤ N) {x y g t : ℝ} (hx : 0 < x) (hy : 0 < y) (hg : 0 < g)
    (ht : 0 ≤ t) (a b : Fin 2) (i j : Fin n) :
    MeasurableSet (pairEvent dim x y g t a b i j) ∧
    ν.real (pairEvent dim x y g t a b i j) ≤ 2*exp (-t^2/2) := by
  let A := symmetricRowKernel (n := n) dim x y g a b
  obtain ⟨hA,hO,hS,hN⟩ := symmetricRowKernel_properties (n := n) dim hx hy hg a b
  have hd (k : Fin n) : Measurable (fun z ↦ ⟪e k,A z (e k)⟫) :=
    (show Measurable (fun v : E ↦ ⟪e k,v⟫) by fun_prop).comp (hA (e k))
  constructor
  · change MeasurableSet {z | 4*(2/g)*t < √n * (⟪e i,A z (e i)⟫ - ⟪e j,A z (e j)⟫)}
    exact measurableSet_lt measurable_const (measurable_const.mul ((hd i).sub (hd j)))
  · exact rotated_diagonal_difference_tail ν hrot A hA hO hS (by positivity : 0 < 2/g) hN i j ht

private theorem deviation_union_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → F) (dim : 2 ≤ N) {x y g t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (ht : 0 ≤ t) (hn : 0 < n) :
    let col := fun ω ↦ observationColumns (fun i ↦ R i ω)
    let Gap := {ω | g ≤ leadingRidgeGap dim x y (empiricalGram (rowData R ω))}
    let Bad := fun a b i j ↦ col ⁻¹' pairEvent dim x y g t a b i j
    NullMeasurableSet Gap P → (∀ a b i j, P.real (Bad a b i j) ≤ 2*exp (-t^2/2)) →
    P.real {ω | rowResolventDeviationExceeds dim x y (16/g*(t/√n)) (fun i ↦ R i ω)} ≤
      (1 - P.real Gap) + 8*(n:ℝ)^2*exp (-t^2/2) := by
  intro col Gap Bad hgap hb
  let T := Fin 2 × Fin 2 × Fin n × Fin n
  let bad (k : T) := Bad k.1 k.2.1 k.2.2.1 k.2.2.2
  have hsub : {ω | rowResolventDeviationExceeds dim x y (16/g*(t/√n)) (fun i ↦ R i ω)}
      ⊆ Gapᶜ ∪ ⋃ k, bad k := by
    rintro ω ⟨i,hi'⟩
    by_cases hG : ω ∈ Gap
    · apply Or.inr
      by_contra h
      have hnone (a b i j) : col ω ∉ pairEvent dim x y g t a b i j :=
        fun hmem ↦ h (show ω ∈ ⋃ k : T, bad k from Set.mem_iUnion.mpr ⟨(a,b,i,j),hmem⟩)
      exact (not_lt_of_ge (deterministic_row_deviation dim hx hy hg ht hn (col ω) hG hnone i)) hi'
    · exact Or.inl hG
  calc
    _ ≤ _ := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    _ ≤ P.real Gapᶜ + ∑ _k : T, 2*exp (-t^2/2) :=
      add_le_add le_rfl ((measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun k _ ↦ hb k.1 k.2.1 k.2.2.1 k.2.2.2))
    _ = _ := by rw [probReal_compl_eq_one_sub₀ hgap]; simp [T]; ring

/-- The four entries and n² ordered row pairs cost only a polynomial prefactor. -/
theorem gaussian_rowResolventDeviation_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → F) (S : Matrix I I ℝ) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P) (dim : 2 ≤ N)
    {x y g t : ℝ} (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (ht : 0 ≤ t) (hn : 0 < n) :
    P.real {ω | rowResolventDeviationExceeds dim x y (16/g*(t/√n)) (fun i ↦ R i ω)} ≤
      (1 - P.real {ω | g ≤ leadingRidgeGap dim x y (empiricalGram (rowData R ω))}) +
        8*(n:ℝ)^2*exp (-t^2/2) := by
  let col := fun ω ↦ observationColumns (fun i ↦ R i ω)
  have hrows : AEMeasurable (fun ω i ↦ R i ω) P := .of_eval fun i ↦ (hlaw i).aemeasurable
  have hm : AEMeasurable col P := by
    apply Measurable.comp_aemeasurable (g := observationColumns)
    · unfold observationColumns; fun_prop
    · exact hrows
  let ν := P.map col
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have hGram : Measurable (fun r : Fin n → F ↦ empiricalGram (design r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns
    fun_prop
  have hG : NullMeasurableSet {ω | g ≤ leadingRidgeGap dim x y (empiricalGram (rowData R ω))} P :=
    nullMeasurableSet_le aemeasurable_const
      (((measurable_leadingRidgeGap dim x y).comp hGram).comp_aemeasurable hrows)
  apply deviation_union_bound P R dim hx hy hg ht hn hG
  intro a b i j
  have hrot (O : E ≃ₗᵢ[ℝ] E) : ν.map (fun z j ↦ O (z j)) = ν :=
    gaussian_columns_rotationInvariant P R S hi hlaw O
  obtain ⟨hset,h⟩ := column_pair_tail ν hrot dim hx hy hg ht a b i j
  change P.real (col ⁻¹' pairEvent dim x y g t a b i j) ≤ _
  exact (map_measureReal_apply_of_aemeasurable hm hset).ge.trans h

section Limit
variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => (Fin (pDim n) ⊕ Fin (qDim n))

/-- At a fixed penalty pair, the maximum operator norm deviation is at most a
constant times √(log n/n) with probability tending to one. The bound is also valid
for a deterministic sequence of positive penalties with the same gap margin. -/
theorem gaussian_rowResolventDeviation_tendsto_zero
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {g : ℝ}
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) (hg : 0 < g)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n)
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real {ω | rowResolventDeviationExceeds (dim n) (x n) (y n)
      ((16*√8/g)*√(log n/n)) (fun i ↦ R n i ω)}) atTop (𝓝 0) := by
  have hlim := ((tendsto_const_nhds (x := (1:ℝ))).sub hgap).add
    (tendsto_const_div_atTop_nhds_zero_nat (8:ℝ))
  simp only [sub_self, add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact .of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hl : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
    let t := √8 * √(log n)
    have he : exp (-t^2/2) = ((n:ℝ)^4)⁻¹ := by
      have ht : -t^2/2 = -(4*log n) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hl]
        ring
      rw [ht, exp_neg, show 4*log n = log n + log n + log n + log n by ring,
        exp_add, exp_add, exp_add, exp_log hn']
      ring
    have h := gaussian_rowResolventDeviation_tail (P n) (R n) (S n) (hi n) (hlaw n) (dim n)
      (hx n) (hy n) hg (t := t) (by dsimp [t]; positivity) hn
    rw [he, show 16/g*(t/√n) = (16*√8/g)*√(log n/n) by dsimp [t]; rw [sqrt_div hl]; ring] at h
    apply h.trans
    apply add_le_add le_rfl
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    calc
      _ = 8/(n:ℝ)^2 := by field_simp
      _ ≤ 8/n := by gcongr; nlinarith only [mul_nonneg (sub_nonneg.mpr hn1) hn'.le]

end Limit
end Papers.arxiv_2612_50207
