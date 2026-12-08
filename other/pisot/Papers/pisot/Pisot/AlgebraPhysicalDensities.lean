/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraNativeWindowCut
public import Papers.pisot.Pisot.SpectralDiscrepancy

public section

/-! Uniform physical-window label discrepancies for original finite packets. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Geometry
open scoped BigOperators Matrix

theorem contrast_population_height (ℓ : Letter → ℝ) (i : Letter) (ρ : ℝ) (w : Word) :
    physicalHeight (fun j ↦ (if j = i then 1 else 0) - ρ * ℓ j) (population w) =
      (w.count i : ℝ) - ρ * physicalHeight ℓ (population w) := by
  induction w with
  | nil => simp [population]
  | cons a w ih =>
    simp only [population, map_add, physicalHeight_step, ih, List.count_cons]
    by_cases h : a = i
    · subst a
      simp
      ring
    · simp [h]
      ring

theorem contrast_mean_zero (ℓ f : Letter → ℝ) (i : Letter) (hL : ℓ ⬝ᵥ f ≠ 0) :
    (fun j ↦ (if j = i then 1 else 0) - (f i / (ℓ ⬝ᵥ f)) * ℓ j) ⬝ᵥ f = 0 := by
  classical
  change (∑ j, ((if j=i then 1 else 0) - _ * ℓ j)*f j) = 0
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_assoc,
    ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change f i - f i / (ℓ ⬝ᵥ f) * (ℓ ⬝ᵥ f) = 0
  field_simp ; ring

/-- Every interval includes its left endpoint and excludes its right one.
The bound holds for arbitrary real endpoints and for every suspension class. -/
theorem native_physical_interval_label_bounds (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) :
    ∃ f : Letter → ℝ, (∀ i, 0 < f i) ∧ (∑ i, f i) = 1 ∧
      ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f ∧
      ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : Suspension σ ℓ) (a b : ℝ), a ≤ b →
        |((nativeIcoPoints σ ℓ hℓ z a b i).card : ℝ) - (f i / (ℓ ⬝ᵥ f)) * (b-a)| ≤ K := by
  classical
  obtain ⟨f, hpos, hsum, hf, hweights⟩ := native_pisot_legal_block_discrepancy σ β hprim hP
  refine ⟨f,hpos,hsum,hf,fun i ↦ ?_⟩
  have hL : 0 < ℓ ⬝ᵥ f := Finset.sum_pos (fun j _ ↦ mul_pos (hℓ j) (hpos j)) Finset.univ_nonempty
  let ρ := f i / (ℓ ⬝ᵥ f)
  let q := fun j ↦ (if j=i then 1 else 0) - ρ*ℓ j
  have hz : q ⬝ᵥ f = 0 := contrast_mean_zero ℓ f i hL.ne'
  have hc : centeredLetterRow q f = q := funext fun j ↦ by simp [centeredLetterRow,hz]
  obtain ⟨K,hK,hblock⟩ := (hweights q).2
  rw [hc] at hblock
  let H := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hH (j : Letter) : ℓ j ≤ H := Finset.le_sup' _ (Finset.mem_univ j)
  have hH0 : 0 ≤ H := (hℓ 0).le.trans (hH 0)
  refine ⟨K + |ρ| * (2*H), by positivity, fun z ↦ ?_⟩
  induction z using Quot.ind with
  | _ p =>
    intro a b hab
    let k := firstNativeStart σ ℓ hℓ p a
    let l := firstNativeStart σ ℓ hℓ p b
    let n := (l-k).toNat
    let w := block p.1.val k n
    let v := nativeVertex σ ℓ p
    have hkl : k ≤ l := firstNativeStart_mono σ ℓ hℓ p hab
    have he : k + (n : ℤ) = l := by dsimp [n]; omega
    have hlen : v l - v k = physicalHeight ℓ (population w) := by
      have hs := nativeVertex_block_length σ ℓ p k n
      rw [he] at hs
      change v l = v k + physicalHeight ℓ (population w) at hs
      linarith
    have hc' : (nativeIcoPoints σ ℓ hℓ (Quot.mk (roofRelation σ ℓ) p) a b i).card =
        w.count i := nativeIcoPoints_card_eq_block σ ℓ hℓ p a b hab i
    have hw : |(w.count i : ℝ) - ρ*physicalHeight ℓ (population w)| ≤ K := by
      rw [← contrast_population_height]
      exact hblock p.1 k n
    have hdiff : |(v l - v k) - (b-a)| ≤ 2*H := by
      rw [show (v l-v k) - (b-a) = (v l-b) - (v k-a) by ring]
      have h₁ : |v l-b| ≤ H := firstNativeStart_overshoot σ ℓ hℓ p b H hH
      have h₂ : |v k-a| ≤ H := firstNativeStart_overshoot σ ℓ hℓ p a H hH
      exact (abs_sub _ _).trans (by linarith)
    rw [hc']
    change |(w.count i : ℝ)-ρ*(b-a)| ≤ _
    calc
      _ = |((w.count i : ℝ)-ρ*physicalHeight ℓ (population w)) + ρ*((v l-v k)-(b-a))| := by
        rw [hlen]; congr 1 ; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hw (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg ρ)))

/-- Multiplicity is retained across a finite packet, including when several
rows have a labelled start at the same physical position. -/
theorem packet_physical_interval_label_bounds (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) :
    ∃ f : Letter → ℝ, (∀ i, 0 < f i) ∧ (∑ i, f i) = 1 ∧
      ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f ∧
      ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ c (rows : Fin c → Suspension σ ℓ) (a b : ℝ), a ≤ b →
        |(∑ r : Fin c, ((nativeIcoPoints σ ℓ hℓ (rows r) a b i).card : ℝ)) -
          (c : ℝ)*(f i / (ℓ ⬝ᵥ f))*(b-a)| ≤ (c : ℝ)*K := by
  classical
  obtain ⟨f, hpos, hsum, hf, hrows⟩ := native_physical_interval_label_bounds σ β hprim hP ℓ hℓ
  refine ⟨f,hpos,hsum,hf,fun i ↦ ?_⟩
  obtain ⟨K,hK,h⟩ := hrows i
  refine ⟨K,hK,fun c rows a b hab ↦ ?_⟩
  let N (r : Fin c) : ℝ := (nativeIcoPoints σ ℓ hℓ (rows r) a b i).card
  let d := (f i / (ℓ ⬝ᵥ f))*(b-a)
  have he : ∑ r : Fin c, (N r - d) = (∑ r : Fin c, N r) - (c:ℝ)*d := by
    simp [Finset.sum_sub_distrib]
  change |(∑ r : Fin c, N r) - (c:ℝ)*(f i / (ℓ ⬝ᵥ f))*(b-a)| ≤ _
  rw [mul_assoc, ← he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (fun r _ ↦ h (rows r) a b hab)).trans_eq (by simp)

end Papers.pisot.Pisot.Native
