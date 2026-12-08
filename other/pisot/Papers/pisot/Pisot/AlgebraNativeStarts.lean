/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraNativeTopology
public import Papers.pisot.Pisot.NativePerron

public section

/-! Positioned, colored tile starts of a native suspension class.
Each return of the deck generator advances by one actual tile. -/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set

/-- A two-sided legal sequence together with a real suspension coordinate. -/
abbrev CoverRow (σ : Substitution) := Subshift σ × ℝ

/-- Physical start of the tile at index `k` in a lifted row. -/
@[expose] def startAt (σ : Substitution) (ℓ : Letter → ℝ) (p : CoverRow σ) (k : ℤ) : ℝ :=
  -(((roofStepHomeomorph σ ℓ) ^ k) p).2

/-- Letter at index `k` in a lifted row. -/
@[expose] def colorAt (σ : Substitution) (ℓ : Letter → ℝ) (p : CoverRow σ) (k : ℤ) : Letter :=
  (((roofStepHomeomorph σ ℓ) ^ k) p).1.val 0

/-- Some representative of the suspension point has a tile of label `i` starting at `s`. -/
@[expose] def nativeTileAt (σ : Substitution) (ℓ : Letter → ℝ) (z : Suspension σ ℓ)
    (s : ℝ) (i : Letter) : Prop :=
  ∃ p : CoverRow σ, Quot.mk (roofRelation σ ℓ) p = z ∧ -p.2 = s ∧ p.1.val 0 = i

theorem nativeTileAt_iff_integer_return (σ : Substitution) (ℓ : Letter → ℝ)
    (p : CoverRow σ) (s : ℝ) (i : Letter) :
    nativeTileAt σ ℓ (Quot.mk (roofRelation σ ℓ) p) s i ↔
      ∃ k : ℤ, startAt σ ℓ p k = s ∧ colorAt σ ℓ p k = i := by
  let := roofDeckAction σ ℓ
  let S := MulAction.orbitRel (Multiplicative ℤ) (CoverRow σ)
  constructor
  · rintro ⟨q, hq, hs, hi⟩
    have he := congrArg (suspensionOrbitHomeomorph σ ℓ) hq
    change Quotient.mk S q = Quotient.mk S p at he
    obtain ⟨k, hk⟩ := Quotient.exact he
    change ((roofStepHomeomorph σ ℓ) ^ k.toAdd) p = q at hk
    exact ⟨k.toAdd, by simpa only [startAt, hk] using hs,
      by simpa only [colorAt, hk] using hi⟩
  · rintro ⟨k, hs, hi⟩
    exact ⟨_, roofStep_power_same_class σ ℓ k p, hs, hi⟩

theorem startAt_succ (σ : Substitution) (ℓ : Letter → ℝ) (p : CoverRow σ) (k : ℤ) :
    startAt σ ℓ p (k + 1) = startAt σ ℓ p k + ℓ (colorAt σ ℓ p k) := by
  rw [show k + 1 = 1 + k by omega]
  simp only [startAt, colorAt, zpow_add, zpow_one, Homeomorph.mul_apply]
  change -(_ - _) = -_ + _
  unfold roof
  ring

theorem startAt_strictMono (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (p : CoverRow σ) : StrictMono (startAt σ ℓ p) :=
  strictMono_int_of_lt_succ fun k ↦ by rw [startAt_succ]; linarith [hℓ (colorAt σ ℓ p k)]

theorem continuous_startAt (σ : Substitution) (ℓ : Letter → ℝ) (k : ℤ) :
    Continuous (fun p : CoverRow σ ↦ startAt σ ℓ p k) :=
  (continuous_snd.comp ((roofStepHomeomorph σ ℓ) ^ k).continuous).neg

theorem continuous_colorAt (σ : Substitution) (ℓ : Letter → ℝ) (k : ℤ) :
    Continuous (fun p : CoverRow σ ↦ colorAt σ ℓ p k) :=
  (continuous_apply (0 : ℤ)).comp <| continuous_subtype_val.comp <|
    continuous_fst.comp ((roofStepHomeomorph σ ℓ) ^ k).continuous

theorem finite_startIndices (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (p : CoverRow σ) (W : ℝ) : {k : ℤ | |startAt σ ℓ p k| ≤ W}.Finite := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hℓ i
  have hlo (i : Letter) : m ≤ ℓ i := Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨N, hN⟩ := exists_nat_gt ((W + |p.2|) / m)
  apply (Set.finite_Icc (-(N : ℤ)) N).subset
  intro k hk
  change |startAt σ ℓ p k| ≤ W at hk
  have hk' : |(((roofStepHomeomorph σ ℓ) ^ k) p).2| ≤ W := by
    simpa only [startAt, abs_neg] using hk
  have hd := roofStep_displacement σ ℓ m hlo k p
  have hupper := (abs_sub (((roofStepHomeomorph σ ℓ) ^ k) p).2 p.2).trans
    (add_le_add_left hk' |p.2|)
  have hsmall : (k.natAbs : ℝ) < (N : ℝ) := by
    by_contra! he
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right he hm.le))
      ((hd.trans hupper).trans_lt ((div_lt_iff₀ hm).mp hN))
  have hn : k.natAbs ≤ N := by exact_mod_cast hsmall.le
  change -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ)
  omega

theorem finite_native_starts_in_window (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (z : Suspension σ ℓ) (W : ℝ) (i : Letter) : {s : ℝ | |s| ≤ W ∧
        nativeTileAt σ ℓ z s i}.Finite := by
  induction z using Quot.ind with
  | _ p =>
    apply ((finite_startIndices σ ℓ hℓ p W).image (startAt σ ℓ p)).subset
    rintro s ⟨hs, hi⟩
    obtain ⟨k, hk, _⟩ := (nativeTileAt_iff_integer_return σ ℓ p s i).mp hi
    exact ⟨k, show |startAt σ ℓ p k| ≤ W by rwa [hk], hk⟩

/-- The finite colored counting measure used in a bounded observation window. -/
@[expose]
noncomputable def nativeWindowAtoms (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (W : ℝ) (z : Suspension σ ℓ) (i : Letter) : ℝ →₀ ℤ := by
  classical
  exact ∑ s ∈ (finite_native_starts_in_window σ ℓ hℓ z W i).toFinset, Finsupp.single s 1

theorem nativeWindowAtoms_apply (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (W : ℝ) (z : Suspension σ ℓ) (i : Letter) (s : ℝ) :
    letI := Classical.propDecidable
    nativeWindowAtoms σ ℓ hℓ W z i s = if |s| ≤ W ∧ nativeTileAt σ ℓ z s i then 1 else 0 := by
  classical
  simp [nativeWindowAtoms, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Two vertices of one native tiling differ by the population of a finite
signed tile path. This uses the exact deck relation even for negative indices. -/
theorem within_row_population_difference (σ : Substitution) (ℓ : Letter → ℝ)
    (z : Suspension σ ℓ) {s t : ℝ} {i j : Letter}
    (hs : nativeTileAt σ ℓ z s i) (ht : nativeTileAt σ ℓ z t j) :
    ∃ u : Population, physicalHeight ℓ u = t - s := by
  obtain ⟨p, hclass, hp, _⟩ := hs
  rw [← hclass] at ht
  obtain ⟨k, hk, _⟩ := (nativeTileAt_iff_integer_return σ ℓ p t j).mp ht
  have hstep (n : ℤ) : ∃ u : Population, physicalHeight ℓ u = startAt σ ℓ p n - startAt σ ℓ
      p 0 := by
    induction n using Int.induction_on with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u + step (colorAt σ ℓ p n), ?_⟩
      rw [map_add, physicalHeight_step, hu, startAt_succ]
      ring
    | pred n ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u - step (colorAt σ ℓ p (-(n : ℤ) - 1)), ?_⟩
      rw [map_sub, physicalHeight_step, hu]
      have hr := startAt_succ σ ℓ p (-(n : ℤ) - 1)
      simp only [sub_add_cancel] at hr
      linarith
  obtain ⟨u, hu⟩ := hstep k
  refine ⟨u, ?_⟩
  have h0 : startAt σ ℓ p 0 = s := by simpa [startAt] using hp
  rwa [hk, h0] at hu

/-- Agreement of two configurations on the starts in a fixed interval. -/
@[expose]
def agreeOnStarts (σ : Substitution) (ℓ : Letter → ℝ) (x y : Suspension σ ℓ) (R : ℝ) : Prop :=
  ∀ i s, |s| ≤ R → (nativeTileAt σ ℓ x s i ↔ nativeTileAt σ ℓ y s i)

/-- Central exact patches can be retained in a pair with a common tile.
This is the patch consequence needed from strong regional proximality. -/
theorem common_population_coordinates_of_exact_patch_proximity
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hPisot : IsIrreduciblePisot σ β)
    (hlen : IsPerronLength σ β ℓ) (x y : Suspension σ ℓ)
    (hpatch : ∀ R > (0 : ℝ), ∃ x' y' : Suspension σ ℓ,
      agreeOnStarts σ ℓ x x' R ∧ agreeOnStarts σ ℓ y y' R ∧
        ∃ w b, nativeTileAt σ ℓ x' w b ∧ nativeTileAt σ ℓ y' w b)
    {s t : ℝ} {i j : Letter} (hs : nativeTileAt σ ℓ x s i) (ht : nativeTileAt σ ℓ y t j) :
    ∃! u : Population, physicalHeight ℓ u = t - s := by
  let R := |s| + |t| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨x', y', hc, hd, w, b, hw₁, hw₂⟩ := hpatch R hR
  have hs' := (hc i s (by dsimp [R]; linarith [abs_nonneg t])).mp hs
  have ht' := (hd j t (by dsimp [R]; linarith [abs_nonneg s])).mp ht
  obtain ⟨u, hu⟩ := within_row_population_difference σ ℓ x' hs' hw₁
  obtain ⟨v, hv⟩ := within_row_population_difference σ ℓ y' ht' hw₂
  have huv : physicalHeight ℓ (u - v) = t - s := by rw [map_sub, hu, hv]; ring
  exact ⟨u - v, huv, fun z hz ↦ physicalHeight_injective σ β ℓ hPisot hlen (hz.trans huv.symm)⟩

end Papers.pisot.Pisot.Native
