/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalBulkExterior
import Mathlib.Tactic

/-! # From exterior bulk traces to the empirical Schur complement and root count -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {p q r : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Every bulk root is at least δ below t. For a nonempty pencil it suffices to
check the largest root. Quantifying over the indices also covers empty early samples. -/
def BulkExterior {a b m : ℕ} (n : ℕ) (x y t δ : ℝ)
    (W : Matrix (Fin m) (Fin a ⊕ Fin b) ℝ) : Prop :=
  ∀ k, selectedRidgeRoot x y k (bulkGram n W) + δ ≤ t

/-- The two spectral inputs at fixed penalties and threshold. Trace convergence is
required only on the exterior event, and uses the original divisor n. -/
structure HasExteriorBulkLimits (P : ∀ n, Measure (Ω n))
    (W : ∀ n, Ω n → Matrix (Fin (r n)) (K n) ℝ) (x y t δ : ℝ) (F : Two) : Prop where
  edge : Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y t δ (W n ω)}) atTop (𝓝 0)
  trace : ∀ i j ε, 0 < ε → Tendsto (fun n ↦ P n {ω | BulkExterior n x y t δ (W n ω) ∧
    ε ≤ |(effectiveBlock n x y t i j (W n ω)).trace / n - F i j|}) atTop (𝓝 0)

/-- The diagonal penalty is added to the limiting traces. Off-diagonal traces
are multiplied by the population correlation of the two signal columns. -/
noncomputable def schurFromTraces (x y t ρ : ℝ) (F : Two) : Two :=
  fun i j ↦ signalPenalty t x y i j + (if i = j then 1 else ρ) * F i j

/-- The exterior root event and four bulk traces imply positivity of the empirical
bulk block with high probability and convergence of all four empirical Schur entries. -/
theorem HasExteriorBulkLimits.schur_limit {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : ∀ n, Ω n → Matrix (Fin (r n)) (K n) ℝ}
    {T : ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {U : ∀ n, Matrix (J n) (J n) ℝ}
    {x y t δ ρ D : ℝ} {F : Two} (h : HasExteriorBulkLimits P W x y t δ F)
    (hrest : ∀ᶠ n in atTop, ∃ H : RestoredPencil (r n) (P n) (T n) (U n) ρ, H.noise = W n)
    (hρ : |ρ| ≤ 1) (hx : 0 < x) (hy : 0 < y) (hδ : 0 < δ)
    (hr : ∀ᶠ n in atTop, r n ≤ n) (hrgrow : Tendsto r atTop atTop) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, 0 < Fintype.card (K n) ∧ (Fintype.card (K n) : ℝ) ≤ D * r n) :
    HasExteriorSchurLimit P T U (fun n ↦ order (p n) (q n)) x y t (schurFromTraces x y t ρ F) := by
  let ℓ := min x y
  have hℓ : 0 < ℓ := lt_min hx hy
  let good n (ω : Ω n) := BulkExterior n x y t δ (W n ω)
  let A n (ω : Ω n) := empiricalShiftedBlocks (T n ω) x y t (U n) (order (p n) (q n))
  constructor
  · apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.edge
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hrest, hd] with n hH hk
    obtain ⟨H,hw⟩ := hH
    apply measure_mono
    intro ω hfail hg
    have htop : selectedRidgeRoot x y ⟨0,hk.1⟩ (bulkGram n (H.noise ω)) + δ ≤ t := by
      simpa only [hw] using hg ⟨0,hk.1⟩
    exact hfail (H.bulk_exterior_inverse ω hk.1 hℓ hδ (min_le_left _ _) (min_le_right _ _) htop).2.1
  · intro i j ε hε
    let a := ε / 2
    have ha : 0 < a := half_pos hε
    let c : ℝ := if i = j then 1 else ρ
    have hc : |c| ≤ 1 := by by_cases hij : i = j <;> simp [c, hij, hρ]
    let J₀ := signalPenalty t x y i j
    let b n (ω : Ω n) := (effectiveBlock n x y t i j (W n ω)).trace / n
    let s n (ω : Ω n) := signalSchurComplement (A n ω) i j
    let bad n := {ω | good n ω ∧ a ≤ |s n ω - (J₀ + c * b n ω)|}
    let C := (|t|+1) + (|t|+1)^2*(gaussianDesignBound D 1)^2/(ℓ*δ)
    have hexp := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp hrgrow))
    have hrate := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (4*C^2/a^2))
    have hbad : Tendsto (fun n ↦ P n (bad n)) atTop (𝓝 0) := by
      have hz := hexp.add hrate
      simp only [ENNReal.ofReal_zero, zero_add] at hz
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [eventually_gt_atTop 0, hrest, hr, hd] with n hn hH hrn hk
      obtain ⟨H,hw⟩ := hH
      have hb := H.exterior_schur_tail (t := t) hn hrn hρ hk.1 hD hk.2 hℓ hδ
        (min_le_left _ _) (min_le_right _ _) ha i j
      rw [hw] at hb
      change P n (bad n) ≤ ENNReal.ofReal (Real.exp (-(r n : ℝ))) +
        ENNReal.ofReal (4*C^2/a^2/n)
      rw [div_right_comm (4*C^2) (a^2) (n : ℝ)]
      refine (measure_mono ?_).trans hb
      intro ω hω
      refine ⟨hω.1 ⟨0,hk.1⟩, ?_⟩
      change a ≤ |s n ω - (J₀ + c * (effectiveBlock n x y t i j (W n ω)).trace / n)|
      rw [mul_div_assoc]
      exact hω.2
    let out n := {ω | ¬good n ω}
    let far n := {ω | good n ω ∧ a ≤ |b n ω - F i j|}
    have hz := (h.edge.add hbad).add (h.trace i j a ha)
    simp only [zero_add] at hz
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ ↦ zero_le)
    intro n
    refine (measure_mono (t := (out n ∪ bad n) ∪ far n) ?_).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    intro ω hω
    change ε ≤ |s n ω - (J₀ + c * F i j)| at hω
    by_cases hg : good n ω
    · by_cases hs : a ≤ |s n ω - (J₀ + c*b n ω)|
      · exact Or.inl (Or.inr ⟨hg,hs⟩)
      · refine Or.inr ⟨hg, ?_⟩
        have htri : |s n ω - (J₀ + c*F i j)| ≤ |s n ω - (J₀ + c*b n ω)| + |b n ω - F i j| := by
          calc
            _ = |(s n ω - (J₀ + c*b n ω)) + c*(b n ω - F i j)| := by congr 1; ring
            _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (by
              rw [abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) hc))
        dsimp only [a] at hs ⊢
        linarith only [htri, hω, lt_of_not_ge hs]
    · exact Or.inl (Or.inl hg)

/-- For positive penalties the largest bulk root controls all the others, including ties. -/
theorem bulkExterior_iff_leading {a b m : ℕ} (n : ℕ) (W : Matrix (Fin m) (Fin a ⊕ Fin b) ℝ)
    {x y t δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < Fintype.card (Fin a ⊕ Fin b)) :
    BulkExterior n x y t δ W ↔ selectedRidgeRoot x y ⟨0,hk⟩ (bulkGram n W) + δ ≤ t := by
  have hS : (bulkGram n W).PosSemidef := by
    simpa only [bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  obtain ⟨G, hg, _⟩ := selectedRidgeBasis_spec _ hS hx hy
  refine ⟨fun h ↦ h _, fun h k ↦ ?_⟩
  have hle := G.decreasing (show (⟨0,hk⟩ : Fin (Fintype.card (Fin a ⊕ Fin b))) ≤ k from Nat.zero_le _)
  simp only [hg] at hle
  exact (add_le_add hle (le_refl δ)).trans h

/-- Number of independent noise rows under either centering convention. -/
def bulkRowCount (c : Bool) (n : ℕ) : ℕ := if c then n-1 else n

/-- A common change of coordinates and both noise arrays on the original sample space.
The arrays are chosen once for all thresholds and penalties. -/
structure PairedBulkRestoration (P : ∀ n, Measure (Ω n))
    (T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ) (ρ : ℝ) where
  /-- Orthogonal transformation aligning the signal directions. -/
  rotation : ∀ n, Matrix (J n) (J n) ℝ
  orthogonal : ∀ n, (rotation n)ᵀ * rotation n = 1
  /-- Noise matrix for each centering convention and sample size. -/
  noise : (c : Bool) → ∀ n, Ω n → Matrix (Fin (bulkRowCount c n)) (K n) ℝ
  restore : ∀ c n, 0 < n → ∃ H : RestoredPencil (bulkRowCount c n) (P n) (T c n) (rotation n) ρ,
    H.noise = noise c n

/-- The spherical one-pair Gaussian model supplies this representation for both fits,
even when the observations have a nonzero common mean. -/
theorem gaussian_paired_bulk_restoration (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n + 1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n + 1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    Nonempty (PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ) := by
  classical
  have each (n : ℕ) : ∃ (V : Matrix (J n) (J n) ℝ)
      (W : ∀ c : Bool, Ω n → Matrix (Fin (bulkRowCount c n)) (K n) ℝ),
      Vᵀ*V = 1 ∧ ∀ c, 0 < n → ∃ H : RestoredPencil (bulkRowCount c n) (P n)
        (ccaAnalysisRows (R n) (μ n) c) V ρ, H.noise = W c := by
    cases n with
    | zero => exact ⟨1, fun _ ↦ 0, by simp, fun _ hn ↦ (Nat.lt_irrefl 0 hn).elim⟩
    | succ m =>
      obtain ⟨A,B,hA,hB,_,_,⟨H₀⟩,⟨H₁⟩⟩ := gaussian_empirical_restoration_both
        (P (m+1)) (R (m+1)) (μ (m+1)) (u (m+1)) (v (m+1)) (hu _) (hv _)
        ρ hρ (hi _) (hl _)
      let W (c : Bool) : Ω (m+1) → Matrix (Fin (bulkRowCount c (m+1))) (K (m+1)) ℝ :=
        match c with
        | false => H₀.noise
        | true => H₁.noise
      refine ⟨frame A B, W, ?_, ?_⟩
      · simp [frame, fromBlocks_transpose, fromBlocks_multiply, hA, hB]
      · rintro (_ | _) _
        · exact ⟨H₀,rfl⟩
        · exact ⟨H₁,rfl⟩
  choose V W hOrth hW using each
  exact ⟨⟨V,hOrth,fun c n ↦ W n c,fun c n hn ↦ hW n c hn⟩⟩

/-- The leading index is the only one whose root exceeds t, and the second root
is strictly below t. Indices count multiplicities. -/
noncomputable def OneRootAbove {a b m : ℕ}
    (Z : Matrix (Fin m) (Fin a ⊕ Fin b) ℝ) (x y t : ℝ) (dim : 2 ≤ Fintype.card (Fin a ⊕ Fin b)) :
    Prop :=
  let root := fun k ↦ selectedRidgeRoot x y k (empiricalGram Z)
  (Finset.univ.filter fun k ↦ t < root k) = {((0 : Fin 2).castLE dim)} ∧
    root ((1 : Fin 2).castLE dim) < t

private theorem count_of_straddling {a b m : ℕ} (Z : Matrix (Fin m) (Fin a ⊕ Fin b) ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (dim : 2 ≤ Fintype.card (Fin a ⊕ Fin b))
    (h₁ : t < selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram Z))
    (h₂ : selectedRidgeRoot x y ((1 : Fin 2).castLE dim) (empiricalGram Z) < t) :
    OneRootAbove Z x y t dim := by
  obtain ⟨G,hg,_⟩ := selectedRidgeBasis_spec _ (empiricalGram_posSemidef Z) hx hy
  refine ⟨Finset.ext fun k ↦ ?_, h₂⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hk
    by_contra hne
    have hval : k.val ≠ 0 := fun he ↦ hne (Fin.ext he)
    have hidx : (1 : Fin 2).castLE dim ≤ k := Nat.one_le_iff_ne_zero.mpr hval
    have hle := G.decreasing hidx
    simp only [hg] at hle
    exact hk.not_ge (hle.trans h₂.le)
  · rintro rfl
    exact h₁

/-- From the two bulk inputs at a fixed threshold with negative limiting determinant,
exactly one empirical root exceeds it simultaneously for known means and sample centering. -/
theorem PairedBulkRestoration.root_count {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ x y t δ D : ℝ} {F : Two}
    (B : PairedBulkRestoration P T ρ) (hρ : |ρ| ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (hδ : 0 < δ) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, 0 < Fintype.card (K n) ∧ (Fintype.card (K n) : ℝ) ≤ D*(n-1 : ℕ))
    (h : ∀ c, HasExteriorBulkLimits P (B.noise c) x y t δ F)
    (hdet : (schurFromTraces x y t ρ F).det < 0) :
    Tendsto (fun n ↦ (P n).real {ω | ∀ c : Bool, OneRootAbove (T c n ω) x y t (by simp; omega)})
      atTop (𝓝 1) := by
  let dim (n : ℕ) : 2 ≤ Fintype.card (J n) := by simp; omega
  let d (c : Bool) n (ω : Ω n) (k : Fin (Fintype.card (J n))) :=
    selectedRidgeRoot x y k (empiricalGram (T c n ω))
  let fail (c : Bool) n := {ω | d c n ω ((0 : Fin 2).castLE (dim n)) ≤ t ∨
    t ≤ d c n ω ((1 : Fin 2).castLE (dim n))}
  have tails (c : Bool) : Tendsto (fun n ↦ (P n).real (fail c n)) atTop (𝓝 0) := by
    have hr (n : ℕ) : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
    have hrgrow : Tendsto (bulkRowCount c) atTop atTop := by
      cases c
      · exact tendsto_id
      · exact tendsto_sub_atTop_nat 1
    have hdim : ∀ᶠ n in atTop, 0 < Fintype.card (K n) ∧
        (Fintype.card (K n) : ℝ) ≤ D * bulkRowCount c n := by
      filter_upwards [hd] with n hn
      exact ⟨hn.1, hn.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (show n-1 ≤ bulkRowCount c n by cases c <;> simp [bulkRowCount])) hD)⟩
    have hs := (h c).schur_limit ((eventually_gt_atTop 0).mono (fun n hn ↦ B.restore c n hn))
      hρ hx hy hδ (Eventually.of_forall hr) hrgrow hD hdim
    exact (hs.root_count hdet (fun n ↦ IsUnit.of_mul_eq_one_right _ (B.orthogonal n)) hx hy dim).2
  let good n := {ω | ∀ c : Bool, OneRootAbove (T c n ω) x y t (dim n)}
  have hz := (tails false).add (tails true)
  rw [zero_add] at hz
  have hfail : Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ ↦ measureReal_nonneg)
    intro n
    refine (measureReal_mono (s₂ := fail false n ∪ fail true n) ?_ (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    intro ω hω
    by_contra hnone
    apply hω
    intro c
    have hout : ω ∉ fail c n := by
      cases c
      · exact fun hfalse ↦ hnone (Or.inl hfalse)
      · exact fun htrue ↦ hnone (Or.inr htrue)
    change ¬(_ ≤ t ∨ t ≤ _) at hout
    obtain ⟨h₁,h₂⟩ := not_or.mp hout
    exact count_of_straddling _ hx hy (dim n) (lt_of_not_ge h₁) (lt_of_not_ge h₂)
  have hlo := (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
  intro n
  have hcov := measureReal_union_le (μ := P n) (good n) (good n)ᶜ
  rw [union_compl_self, probReal_univ] at hcov
  change 1 - _ ≤ (P n).real (good n)
  linarith only [hcov]

end Papers.arxiv_2612_50207.SphericalDesign
