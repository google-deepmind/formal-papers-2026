/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.GrowingRankEndpoint
public import Papers.arxiv_2612_42617.PolynomialMinimaxPrecision

/-! # Measurement precision for a fixed signal and sublinear positive rank -/

@[expose] public section

open Asymptotics Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

private theorem growingRank_source_above_one {a D ℓ H B ν : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (hℓ : 0 < ℓ) (hℓH : ℓ ≤ H) (hν : 1 ≤ ν)
    {p : ℕ → ℕ} {d : (n : ℕ) → Fin (p n) → ℝ} {θ : (n : ℕ) → Feature (p n)}
    (hd : ∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧ ∃ i, 0 < d n i)
    (hs : ∀ᶠ n in atTop, ‖θ n‖ < B ∧ ∀ i, 0 < d n i →
      ℓ * (d n i) ^ ν / eigenvalueCountAt (d n) (d n i) ≤ d n i * (θ n i) ^ 2 ∧
      d n i * (θ n i) ^ 2 ≤ H * (d n i) ^ ν / eigenvalueCountAt (d n) (d n i)) :
    ∃ s l u : ℝ, 1 < s ∧ 0 < l ∧ 0 ≤ u ∧
      ∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) s l u B := by
  rcases hν.eq_or_lt with he | hgt
  · subst ν
    refine ⟨3/2,ℓ / D^(1/2 : ℝ),H / a^(1/2 : ℝ),by norm_num,
      div_pos hℓ (Real.rpow_pos_of_pos (ha.trans_le haD) _),
      div_nonneg (hℓ.le.trans hℓH) (Real.rpow_nonneg ha.le _),?_⟩
    filter_upwards [hd, hs] with n hdn hsn
    exact finiteRank_endpoint_source_threeHalves ha haD hℓ hℓH hdn.1
      ⟨hsn.1,by simpa only [Real.rpow_one] using hsn.2⟩
  · exact ⟨ν,ℓ,H,hgt,hℓ,hℓ.le.trans hℓH,hs.mono fun n hn =>
      ⟨hgt,hℓ,hℓH,hn.1,hn.2⟩⟩

/-- Sharp measurement precision for the unrestricted spectral oracle under bounded aspect ratios. -/
theorem growingRank_allSpectralInstance_risk_precision (σsq : ℝ≥0)
    {a D φlo φhi ℓ H B ν : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hℓH : ℓ ≤ H) (hσ : 0 < σsq) (hν : 1 ≤ ν)
    {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (V : (n : ℕ) → Covariance (p n)) (μ : (n : ℕ) → Measure (LatentTraining n (p n)))
    (haspect : ∀ᶠ n in atTop, φlo ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ φhi)
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    (hrank : Tendsto (fun n : ℕ => ((Finset.univ.filter fun i => 0 <
      d n i).card : ℝ)/n) atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧ ∃ i, 0 < d n i)
    (hs : ∀ᶠ n in atTop, ‖θ n‖ < B ∧ ∀ i, 0 < d n i →
      ℓ*(d n i)^ν/eigenvalueCountAt (d n) (d n i) ≤ d n i*(θ n i)^2 ∧
      d n i*(θ n i)^2 ≤ H*(d n i)^ν/eigenvalueCountAt (d n) (d n i))
    (hV : ∀ᶠ n in atTop, V n*(V n)ᵀ = 1)
    (hμ : ∀ᶠ n in atTop, AdmissibleTraining (μ n) (V n*diagonal (d n)*(V n)ᵀ) (c n) σsq) :
    let r := fun n => (Finset.univ.filter fun i => 0 < d n i).card
    let x := fun n : ℕ => (r n : ℝ)/n
    let C := fun n => V n*diagonal (d n)*(V n)ᵀ
    let θ' := fun n => rotateFeature (V n) (θ n)
    let Q := fun n => allSpectralInstanceRisk (μ n) (C n) (θ' n) (c n)
    let T := fun n => ENNReal.ofReal (measurementLoss (C n) (c n) (θ' n)) + Q n
    ((fun n => (Q n).toReal) =O[atTop] x ↔ (fun n =>
      (c n:ℝ)) =O[atTop] (fun n => Real.sqrt (x n))) ∧
    ((fun n => (T n).toReal) =O[atTop] x ↔ (fun n => (c n:ℝ)) =O[atTop] x) := by
  intro r x C θ' Q T
  obtain ⟨s,l,u,hsmooth,hl,hu,hsrc⟩ := growingRank_source_above_one ha haD hℓ hℓH hν hd hs
  obtain ⟨k,hk⟩ := exists_nat_gt s
  have hq : s < (2*(k+1):ℕ) := hk.trans_le (by exact_mod_cast (show k ≤ 2*(k+1) by omega))
  have hb : 2 * (2 + Real.sqrt φhi)^2 < 2 * (2 + Real.sqrt φhi)^2 + 1 := by linarith
  obtain ⟨A,_,hgen⟩ := growingRank_allSpectralInstanceOptimality (B := B) k σsq
    ha haD hφ hφs hl hu hσ hsmooth hq hb
  obtain ⟨l₀,hl₀,u₀,hu₀,hr⟩ := hgen A le_rfl
  have hbnds := hr d θ c haspect hc hrank hd hsrc
  have hx (n) : 0 ≤ x n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let v := fun n => x n+(c n:ℝ)^2
  have hv : ∀ᶠ n in atTop, 0 ≤ v n := .of_forall fun n => add_nonneg (hx n) (sq_nonneg _)
  have hscale := (finiteRank_precision_thresholds r c).1
  have h := precision_of_oracle_risk_bounds (Q := Q) (T := T) (v := v) (x := x)
    (c := fun n => (c n:ℝ)) (aligned := fun _ => True)
    hl₀ hu₀ hx (fun n => (c n).val_nonneg) hv hscale (by
      filter_upwards [hbnds,hV,hμ] with n hn hVn hμn
      obtain ⟨hlow,hfit,hupp,hclean,htotal⟩ := hn (V n) hVn (μ n) hμn
      exact ⟨fun _ => hlow, hfit.trans hupp, hclean, (add_le_add le_rfl hfit).trans htotal⟩)
  exact ⟨h.2.1 (.of_forall fun _ => trivial),h.2.2⟩

/-- For each admissible sequence, characterize directly when its spectral oracle
preserves the clean rate. The two benchmarks and the endpoint ν = 1 are included. -/
theorem growingRank_spectralInstance_risk_precision (M σsq : ℝ≥0)
    {a D φ lo hi ℓ H B ν : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hℓH : ℓ ≤ H) (hσ : 0 < σsq) (hν : 1 ≤ ν)
    {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (V : (n : ℕ) → Covariance (p n)) (μ : (n : ℕ) → Measure (LatentTraining n (p n)))
    (haspect : Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 φ))
    (hc : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0))
    (hrank : Tendsto (fun n : ℕ => ((Finset.univ.filter fun i => 0 <
      d n i).card : ℝ)/n) atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧ ∃ i, 0 < d n i)
    (hs : ∀ᶠ n in atTop, ‖θ n‖ < B ∧ ∀ i, 0 < d n i →
      ℓ*(d n i)^ν/eigenvalueCountAt (d n) (d n i) ≤ d n i*(θ n i)^2 ∧
      d n i*(θ n i)^2 ≤ H*(d n i)^ν/eigenvalueCountAt (d n) (d n i))
    (hV : ∀ᶠ n in atTop, V n*(V n)ᵀ = 1)
    (hμ : ∀ᶠ n in atTop, AdmissibleTraining (μ n) (V n*diagonal (d n)*(V n)ᵀ) (c n) σsq) :
    let r := fun n => (Finset.univ.filter fun i => 0 < d n i).card
    let x := fun n : ℕ => (r n : ℝ)/n
    let C := fun n => V n*diagonal (d n)*(V n)ᵀ
    let θ' := fun n => rotateFeature (V n) (θ n)
    let Q := fun n => instanceSpectralRisk (μ n) (C n) (θ' n) (c n) M lo hi
    let T := fun n => ENNReal.ofReal (measurementLoss (C n) (c n) (θ' n)) + Q n
    ((fun n => (Q n).toReal) =O[atTop] x ↔ (fun n =>
      (c n:ℝ)) =O[atTop] (fun n => Real.sqrt (x n))) ∧
    ((fun n => (T n).toReal) =O[atTop] x ↔ (fun n => (c n:ℝ)) =O[atTop] x) := by
  intro r x C θ' Q T
  obtain ⟨s,l,u,hsmooth,hl,hu,hsrc⟩ := growingRank_source_above_one ha haD hℓ hℓH hν hd hs
  obtain ⟨k,hk⟩ := exists_nat_gt s
  have hq : s < (2*(k+1):ℕ) := hk.trans_le (by exact_mod_cast (show k ≤ 2*(k+1) by omega))
  have hb : 2 * (2 + Real.sqrt φ)^2 < 2 * (2 + Real.sqrt φ)^2 + 1 := by linarith
  obtain ⟨A,_,hgen⟩ := growingRank_spectralInstanceOptimality (B := B) k M σsq
    ha haD hφ hlohi hlo hhi hl hu hσ hsmooth hq hb
  obtain ⟨l₀,hl₀,u₀,hu₀,hr⟩ := hgen A le_rfl
  have hbnds := hr d θ c haspect hc hrank hd hsrc
  have hx (n) : 0 ≤ x n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let v := fun n => x n+(c n:ℝ)^2
  have hv : ∀ᶠ n in atTop, 0 ≤ v n := .of_forall fun n => add_nonneg (hx n) (sq_nonneg _)
  have hscale := (finiteRank_precision_thresholds r c).1
  have h := precision_of_oracle_risk_bounds (Q := Q) (T := T) (v := v) (x := x)
    (c := fun n => (c n:ℝ)) (aligned := fun _ => True)
    hl₀ hu₀ hx (fun n => (c n).val_nonneg) hv hscale (by
      filter_upwards [hbnds,hV,hμ] with n hn hVn hμn
      obtain ⟨_,hlow,hfit,hupp,hclean,htotal⟩ := hn (V n) hVn (μ n) hμn
      exact ⟨fun _ => hlow, hfit.trans hupp, hclean, (add_le_add le_rfl hfit).trans htotal⟩)
  exact ⟨h.2.1 (.of_forall fun _ => trivial),h.2.2⟩

end Papers.arxiv_2612_42617
