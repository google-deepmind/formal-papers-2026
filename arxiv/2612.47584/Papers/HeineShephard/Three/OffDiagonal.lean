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

public import Papers.HeineShephard.PlanarRealization.HeineForms

/-!
# Closedness after omitting the diagonal

If every index has a positive off-diagonal entry away from it, the four-index
inequality bounds every possible diagonal completion in a neighborhood of
the data. Otherwise the data are supported on a star and are realized by
segments along two axes. This proves the closedness assertion on p. 9.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Planar

open Matrix Finset Filter Topology
open VolumePolynomials.PlanarMixedForm

variable {n : ℕ}

private theorem realized_closed (n : ℕ) : IsClosed {B : Mat n | Realized B} := by
  refine isClosed_of_closure_subset fun B h => ?_
  have := mem_closure_iff_nhdsWithin_neBot.mp h
  have ha : ∀ᶠ A in 𝓝[{A : Mat n | Realized A}] B, ∃ s t, Nonempty (Boundary A s t) := by
    filter_upwards [self_mem_nhdsWithin] with A hA
    obtain ⟨K, rfl⟩ := hA
    exact mixedMatrix_boundary K
  obtain ⟨_, _, ⟨P⟩⟩ := boundary_of_tendsto
    (tendsto_id.mono_left nhdsWithin_le_nhds) ha
  obtain ⟨K, _, hK⟩ := P.realize
  exact ⟨K, hK⟩

namespace OffDiagonal

private def read (B : Mat n) (p : AboveDiagonal n) : ℝ := B p.val.1 p.val.2

private def fill (x : AboveDiagonal n → ℝ) (i j : Fin n) : ℝ :=
  if h : i < j then x ⟨(i, j), h⟩ else if h : j < i then x ⟨(j, i), h⟩ else 0

private theorem symm (x : AboveDiagonal n → ℝ) : (Matrix.of (fill x)).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [Matrix.of_apply, fill]
  split_ifs <;> first | rfl | omega

private theorem fill_eq {A : Mat n} (ha : A.IsSymm) (i j : Fin n) (h : i ≠ j) :
    fill (read A) i j = A i j := by
  unfold fill read
  split_ifs
  · rfl
  · exact symm_entry ha _ _
  · omega

private theorem read_fill (x : AboveDiagonal n → ℝ) : read (Matrix.of (fill x)) = x := by
  funext p
  simp only [read, Matrix.of_apply, fill, dite_eq_left p.property]

private theorem continuous_fill (i j : Fin n) :
    Continuous fun x : AboveDiagonal n → ℝ => fill x i j := by
  unfold fill
  split_ifs <;> fun_prop

private theorem projection_eq (n : ℕ) :
    offDiagonalProjection n = read '' {A : Mat n | Realized A} := by
  ext x
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨mixedMatrix K, ⟨K, rfl⟩, funext hK⟩
  · rintro ⟨A, ⟨K, rfl⟩, rfl⟩
    exact ⟨K, fun _ => rfl⟩

private theorem nonnegative {A : Mat n} (ha : Realized A) : Nonnegative A := by
  obtain ⟨K, rfl⟩ := ha
  exact fun _ _ => mixedArea_nonnegative _ _ _

open MeasureTheory

/-- The area estimate on p. 9, valid for any choice of distinguished row. -/
theorem complement_area (K : Tuple n) (i : Fin n) :
    volume.real (K i : Set Point) *
        volume.real ((∑ j ∈ univ.erase i, K j : PlanarBody) : Set Point) ≤
      (∑ j ∈ univ.erase i, mixedMatrix K i j) ^ 2 := by
  have hdim : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
  simpa only [mixedArea_sum_right, mixedMatrix_apply] using
    minkowski_squared volume hdim (K i) (∑ j ∈ univ.erase i, K j)

/-- If one area diverges, all mixed areas away from its row tend to zero.
This includes the diagonal entries, with no assumption on their limits. -/
theorem unbounded_diagonal {α : Type*} {l : Filter α} {A : α → Mat n} {i j k : Fin n}
    {a b : ℝ} (ha : ∀ t, Realized (A t)) (hi : Tendsto (fun t => A t i i) l atTop)
    (hj : Tendsto (fun t => A t i j) l (𝓝 a)) (hk : Tendsto (fun t => A t i k) l (𝓝 b)) :
    Tendsto (fun t => A t j k) l (𝓝 0) := by
  apply squeeze_zero' _ _ (((hj.mul hk).add (hk.mul hj)).div_atTop hi)
  · exact Eventually.of_forall fun t => nonnegative (ha t) j k
  · filter_upwards [hi.eventually (eventually_gt_atTop 0)] with t ht
    apply (le_div_iff₀ ht).mpr
    rw [mul_comm]
    exact (ha t).plucker i i j k

private theorem completion_bound (x : AboveDiagonal n → ℝ)
    (i j k : Fin n) (hj : j ≠ i) (hk : k ≠ i) (hp : 0 < fill x j k) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ∀ A : Mat n, Realized A → read A = y → A i i ≤ c := by
  let c := (2 * fill x i j * fill x i k + 1) / fill x j k
  have hlt : 2 * fill x i j * fill x i k < c * fill x j k := by
    unfold c
    rw [div_mul_cancel₀ _ hp.ne']
    exact lt_add_one _
  have hne : j ≠ k := by
    rintro rfl
    simp [fill] at hp
  have h₁ := ((continuous_fill j k).continuousAt (x := x)).eventually (lt_mem_nhds hp)
  have hc : Continuous fun y => 2 * fill y i j * fill y i k :=
    (continuous_const.mul (continuous_fill i j)).mul (continuous_fill i k)
  have hd : Continuous fun y => c * fill y j k := continuous_const.mul (continuous_fill j k)
  refine ⟨c, ?_⟩
  filter_upwards [h₁, (hc.continuousAt.eventually_lt hd.continuousAt hlt)] with y h h'
  rintro A ha rfl
  change 0 < fill (read A) j k at h
  simp only [fill_eq ha.symm j k hne, fill_eq ha.symm i j hj.symm,
    fill_eq ha.symm i k hk.symm] at h h'
  apply le_of_mul_le_mul_right _ h
  linarith only [h', ha.plucker i i j k]

private theorem uniform_bound (x : AboveDiagonal n → ℝ)
    (hp : ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ 0 < fill x j k) :
    ∃ C : Fin n → Vec n, ∀ᶠ y in 𝓝 x,
      ∀ A : Mat n, Realized A → read A = y → ∀ i j, A i j ≤ C i j := by
  choose j k hj hk hpos using hp
  choose c hc using fun i => completion_bound x i (j i) (k i) (hj i) (hk i) (hpos i)
  have hbound : ∀ᶠ y in 𝓝 x, ∀ i l, fill y i l < fill x i l + 1 := by
    exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun l =>
      (continuous_fill i l).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨fun i l => if i = l then c i else fill x i l + 1, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hc, hbound] with y hy h
  rintro A ha rfl i l
  split
  next he => subst l; exact hy i A ha rfl
  next he => exact (fill_eq ha.symm i l he).symm.trans_le (h i l).le

private theorem compact_image (C : Fin n → Vec n) :
    IsCompact (read '' ((Matrix.of '' Set.Icc 0 C) ∩ {A : Mat n | Realized A})) := by
  have h₁ : Continuous (Matrix.of : (Fin n → Vec n) → Mat n) :=
    continuous_matrix fun i j => by simp only [Matrix.of_apply]; fun_prop
  have h₂ : Continuous (read (n := n)) := continuous_pi fun i => by unfold read; fun_prop
  exact ((isCompact_Icc.image h₁).inter_right (realized_closed n)).image h₂

/-- The diagonal entries may be forgotten without taking the closure of
the remaining data, even when some of the specified mixed areas are zero. -/
theorem closed (n : ℕ) : IsClosed (offDiagonalProjection n) := by
  rw [projection_eq]
  let S := read '' {A : Mat n | Realized A}
  refine isClosed_of_closure_subset fun x h => ?_
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
  have hx (i j) : 0 ≤ fill x i j := by
    have ht := (continuous_fill i j).continuousWithinAt (x := x) (s := S)
    refine ge_of_tendsto ht.tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨A, ha, rfl⟩ := hy
    by_cases h : i = j
    · simp [fill, h]
    rw [fill_eq (Realized.symm ha) i j h]
    exact nonnegative ha _ _
  by_cases hp : ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ 0 < fill x j k
  · obtain ⟨C, hc⟩ := uniform_bound x hp
    have ht : Tendsto id (𝓝[S] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hmem : x ∈ read '' ((Matrix.of '' Set.Icc 0 C) ∩ {A : Mat n | Realized A}) := by
      refine (compact_image C).isClosed.mem_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin, hc.filter_mono nhdsWithin_le_nhds] with y hy hC
      obtain ⟨A, ha, rfl⟩ := hy
      exact ⟨A, ⟨⟨fun i j => A i j, ⟨nonnegative ha, hC A ha rfl⟩, rfl⟩, ha⟩, rfl⟩
    obtain ⟨A, ⟨_, ha⟩, he⟩ := hmem
    exact ⟨A, ha, he⟩
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    refine ⟨Matrix.of (fill x), ?_, read_fill x⟩
    exact (ThreeForms.star (symm x) hx i
      (fun j k hj hk => le_antisymm (hi j k hj hk) (hx j k))).realized

end OffDiagonal

end Papers.HeineShephard.Planar

end

end
