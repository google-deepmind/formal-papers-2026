/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraNativeStarts
public import Papers.pisot.Pisot.GeometryMismatch

public section

/-! Finite window observations are tested by compactly supported continuous
tents. A margin between the test and truncation makes each test continuous
as a function on the original suspension. -/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Filter
open scoped Topology

private theorem uniform_window_index_bound (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (T W : ℝ) :
    ∃ N : ℕ, ∀ p : CoverRow σ, |p.2| ≤ T → ∀ k : ℤ, |startAt σ ℓ p k| ≤ W →
      k ∈ Finset.Icc (-(N : ℤ)) N := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun i _ ↦ hℓ i)
  have hlo (i : Letter) : m ≤ ℓ i := Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨N, hN⟩ := exists_nat_gt ((W + T) / m)
  refine ⟨N, fun p ht k hk ↦ ?_⟩
  have hst : |(((roofStepHomeomorph σ ℓ) ^ k) p).2| ≤ W := by simpa [startAt] using hk
  have hdist := (roofStep_displacement σ ℓ m hlo k p).trans
    ((abs_sub (((roofStepHomeomorph σ ℓ) ^ k) p).2 p.2).trans (add_le_add hst ht))
  have hz : (k.natAbs : ℝ) < (N : ℝ) := by
    by_contra! he
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right he hm.le))
      (hdist.trans_lt ((div_lt_iff₀ hm).mp hN))
  have hz' : k.natAbs ≤ N := by exact_mod_cast hz.le
  rw [Finset.mem_Icc]
  omega

private theorem native_probe_on_cover (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (W r b : ℝ) (hmargin : |b| + r ≤ W) (p : CoverRow σ)
    (i : Letter) (N : ℕ) (hN : ∀ k : ℤ, |startAt σ ℓ p k| ≤ W →
      k ∈ Finset.Icc (-(N : ℤ)) N) :
    Geometry.startProbe r b (nativeWindowAtoms σ ℓ hℓ W (Quot.mk (roofRelation σ ℓ) p) i) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (if colorAt σ ℓ p k = i then (1 : ℝ) else 0) * max 0 (r - dist (startAt σ ℓ p k) b) := by
  classical
  let z := Quot.mk (roofRelation σ ℓ) p
  let A := (finite_native_starts_in_window σ ℓ hℓ z W i).toFinset
  let B := (Finset.Icc (-(N : ℤ)) N).filter
    (fun k ↦ |startAt σ ℓ p k| ≤ W ∧ colorAt σ ℓ p k = i)
  have hA : A = B.image (startAt σ ℓ p) := by
    ext s
    change s ∈ (finite_native_starts_in_window σ ℓ hℓ z W i).toFinset ↔ _
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, z, nativeTileAt_iff_integer_return,
      Finset.mem_image, B, Finset.mem_filter]
    constructor
    · rintro ⟨hs, k, rfl, hc⟩
      exact ⟨k, ⟨hN k hs, hs, hc⟩, rfl⟩
    · rintro ⟨k, ⟨_, hs, hc⟩, rfl⟩
      exact ⟨hs, k, rfl, hc⟩
  have hsingle (s : ℝ) : Geometry.startProbe r b (Finsupp.single s 1) =
      max 0 (r - dist s b) := by simp [Geometry.startProbe]
  change Geometry.startProbe r b (∑ s ∈ A, Finsupp.single s 1) = _
  rw [map_sum, hA, Finset.sum_image]
  · simp only [hsingle, B, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hc : colorAt σ ℓ p k = i <;> by_cases hw : |startAt σ ℓ p k| ≤ W
    · simp [hc, hw]
    · have htri := abs_add_le (startAt σ ℓ p k - b) b
      rw [sub_add_cancel] at htri
      have hzero : max 0 (r - dist (startAt σ ℓ p k) b) = 0 := by
        apply max_eq_left
        rw [Real.dist_eq]
        linarith
      simp [hc, hw, hzero]
    · simp [hc, hw]
    · simp [hc, hw]
  · exact (startAt_strictMono σ ℓ hℓ p).injective.injOn

theorem continuous_nativeWindowAtoms_startProbe (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (W r b : ℝ) (hmargin : |b| + r ≤ W) (i : Letter) :
    Continuous (fun z : Suspension σ ℓ ↦ Geometry.startProbe r b (nativeWindowAtoms σ ℓ hℓ W z
        i)) := by
  classical
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨N, hN⟩ := uniform_window_index_bound σ ℓ hℓ (|p.2| + 1) W
  let f (q : CoverRow σ) := ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    (if colorAt σ ℓ q k = i then (1 : ℝ) else 0) * max 0 (r - dist (startAt σ ℓ q k) b)
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro k _
    have hcolor : Continuous (fun q : CoverRow σ ↦ if colorAt σ ℓ q k = i then (1 : ℝ) else 0) :=
      (continuous_of_discreteTopology (f := fun j : Letter ↦ if j = i then (1 : ℝ) else 0)).comp
        (continuous_colorAt σ ℓ k)
    exact hcolor.mul <| continuous_const.max <| continuous_const.sub
      ((continuous_startAt σ ℓ k).dist continuous_const)
  apply hf.continuousAt.congr_of_eventuallyEq
  have hn : ∀ᶠ q : CoverRow σ in 𝓝 p, |q.2| < |p.2| + 1 :=
    continuous_snd.abs.continuousAt.eventually_lt continuousAt_const (by linarith)
  filter_upwards [hn] with q hq
  exact native_probe_on_cover σ ℓ hℓ W r b hmargin q i N (hN q hq.le)

theorem nativeWindowAtoms_visible (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {m M W : ℝ} (hm : 0 < m) (hlo : ∀ i, m ≤ ℓ i)
    (hhi : ∀ i, ℓ i ≤ M) (hW : M ≤ W) (z : Suspension σ ℓ) :
    ∃ i a, a ∈ Icc (-M) 0 ∧ nativeWindowAtoms σ ℓ hℓ W z i a ≠ 0 := by
  obtain ⟨x, t, ht, hz⟩ := Geometry.exists_bounded_suspension_representative σ ℓ hm hlo hhi z
  refine ⟨x.val 0, -t, ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩, ?_⟩
  have ha : |-t| ≤ W := by simpa [abs_of_nonneg ht.1] using ht.2.trans hW
  have htile : nativeTileAt σ ℓ z (-t) (x.val 0) := ⟨(x, t), hz, rfl, rfl⟩
  rw [nativeWindowAtoms_apply, ite_eq_left ⟨ha, htile⟩]
  norm_num

end Papers.pisot.Pisot.Native
