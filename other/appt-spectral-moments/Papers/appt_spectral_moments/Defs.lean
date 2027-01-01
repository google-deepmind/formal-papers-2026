module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Sharp Spectral Moments for Absolutely PPT Qutrit-Qudit States",
Hexagon 2612.05292v1 (2026), https://hexagonmath.org/2612.05292v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Defs

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators
open Matrix

/-- Nine-coordinate gap vector types. -/
abbrev ZVec := Fin 9 → ℤ
/-- APPT spectral-moment definition: `QVec`. -/
abbrev QVec := Fin 9 → ℚ
/-- APPT spectral-moment definition: `RVec`. -/
abbrev RVec := Fin 9 → ℝ

/-- Cast an integer 9-vector to ℝ. -/
def zToR (v : ZVec) : RVec := fun j => (v j : ℝ)

/-- Hildebrand's first 3×3 qutrit-qudit APPT boundary matrix `L₁(b)` on the 9 boundary eigenvalues
`b = (λ₁, λ₂, λ₃, λ_{d-5}, λ_{d-4}, λ_{d-3}, λ_{d-2}, λ_{d-1}, λ_d)`. -/
def L1 (b : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * b 8, b 7 - b 0, b 5 - b 1;
     b 7 - b 0, 2 * b 6, b 4 - b 2;
     b 5 - b 1, b 4 - b 2, 2 * b 3]

/-- Hildebrand's second 3×3 qutrit-qudit APPT boundary matrix `L₂(b)`. -/
def L2 (b : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * b 8, b 7 - b 0, b 6 - b 1;
     b 7 - b 0, 2 * b 5, b 4 - b 2;
     b 6 - b 1, b 4 - b 2, 2 * b 3]

/-- Nine consecutive differences `δ_r = b_r - b_{r+1}` (with `b_9 = 0`). -/
def nineDiff (b : Fin 9 → ℝ) : RVec :=
  ![b 0 - b 1, b 1 - b 2, b 2 - b 3, b 3 - b 4, b 4 - b 5,
    b 5 - b 6, b 6 - b 7, b 7 - b 8, b 8]

/-- The six rational witness vectors `v₁, ..., v₆` for `L₁ ≽ 0`.
`v₁..v₅` are Song's five cuts (`arXiv:2612.27862v1`); `v₆ = (3, 2, 2)` is the
new sixth cut removing the non-APPT vertex `z* = (0,3,0,0,0,0,0,0,2)`. -/
def wit1 : Fin 3 → ℝ := ![1, 1, 0]
/-- APPT spectral-moment definition: `wit2`. -/
def wit2 : Fin 3 → ℝ := ![1, 1, 1]
/-- APPT spectral-moment definition: `wit3`. -/
def wit3 : Fin 3 → ℝ := ![2, 1, 0]
/-- APPT spectral-moment definition: `wit4`. -/
def wit4 : Fin 3 → ℝ := ![2, 2, 1]
/-- APPT spectral-moment definition: `wit5`. -/
def wit5 : Fin 3 → ℝ := ![3, 3, 1]
/-- APPT spectral-moment definition: `wit6`. -/
def wit6 : Fin 3 → ℝ := ![3, 2, 2]

/-- Exact integer prefix-sum cut rows corresponding to `v₁, ..., v₆`. -/
def cut1 : ZVec := ![-1, -1, -1, -1, -1, -1, 0, 1, 2]
/-- APPT spectral-moment definition: `cut2`. -/
def cut2 : ZVec := ![-1, -2, -3, -2, -1, 0, 1, 2, 3]
/-- APPT spectral-moment definition: `cut3`. -/
def cut3 : ZVec := ![-2, -2, -2, -2, -2, -2, -1, 1, 5]
/-- APPT spectral-moment definition: `cut4`. -/
def cut4 : ZVec := ![-4, -6, -8, -7, -5, -3, 1, 5, 9]
/-- APPT spectral-moment definition: `cut5`. -/
def cut5 : ZVec := ![-9, -12, -15, -14, -11, -8, 1, 10, 19]
/-- APPT spectral-moment definition: `cut6`. -/
def cut6 : ZVec := ![-6, -12, -16, -12, -8, -2, 2, 8, 17]

/-- Linear functional evaluating an integer cut row on a real gap vector. -/
def cutEval (h : ZVec) : RVec →ₗ[ℝ] ℝ where
  toFun := fun x => ∑ j : Fin 9, (h j : ℝ) * x j
  map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.mul_sum, mul_left_comm]

theorem cut1_eq_quadForm (b : Fin 9 → ℝ) :
    cutEval cut1 (nineDiff b) = (wit1 ⬝ᵥ (L1 b).mulVec wit1) / 2 := by
  simp [cutEval, cut1, nineDiff, wit1, L1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem cut2_eq_quadForm (b : Fin 9 → ℝ) :
    cutEval cut2 (nineDiff b) = (wit2 ⬝ᵥ (L1 b).mulVec wit2) / 2 := by
  simp [cutEval, cut2, nineDiff, wit2, L1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem cut3_eq_quadForm (b : Fin 9 → ℝ) :
    cutEval cut3 (nineDiff b) = (wit3 ⬝ᵥ (L1 b).mulVec wit3) / 2 := by
  simp [cutEval, cut3, nineDiff, wit3, L1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem cut4_eq_quadForm (b : Fin 9 → ℝ) :
    cutEval cut4 (nineDiff b) = (wit4 ⬝ᵥ (L1 b).mulVec wit4) / 2 := by
  simp [cutEval, cut4, nineDiff, wit4, L1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem cut5_eq_quadForm (b : Fin 9 → ℝ) :
    cutEval cut5 (nineDiff b) = (wit5 ⬝ᵥ (L1 b).mulVec wit5) / 2 := by
  simp [cutEval, cut5, nineDiff, wit5, L1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem cut6_eq_quadForm (b : Fin 9 → ℝ) :
    cutEval cut6 (nineDiff b) = (wit6 ⬝ᵥ (L1 b).mulVec wit6) / 2 := by
  simp [cutEval, cut6, nineDiff, wit6, L1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Any boundary tuple with `L₁(b) ≽ 0` satisfies all six linear cuts on `nineDiff b`. -/
theorem lmi_implies_six_cuts (b : Fin 9 → ℝ) (hL1 : (L1 b).PosSemidef) :
    0 ≤ cutEval cut1 (nineDiff b) ∧
    0 ≤ cutEval cut2 (nineDiff b) ∧
    0 ≤ cutEval cut3 (nineDiff b) ∧
    0 ≤ cutEval cut4 (nineDiff b) ∧
    0 ≤ cutEval cut5 (nineDiff b) ∧
    0 ≤ cutEval cut6 (nineDiff b) := by
  have hq : ∀ v : Fin 3 → ℝ, 0 ≤ (v ⬝ᵥ (L1 b).mulVec v) / 2 := fun v =>
    div_nonneg (by simpa using hL1.dotProduct_mulVec_nonneg v) (by norm_num)
  rw [cut1_eq_quadForm, cut2_eq_quadForm, cut3_eq_quadForm,
      cut4_eq_quadForm, cut5_eq_quadForm, cut6_eq_quadForm]
  exact ⟨hq wit1, hq wit2, hq wit3, hq wit4, hq wit5, hq wit6⟩

/-- Suffix sum `s_r = ∑_{i ≥ r} z_i` of a 9-coordinate gap ray. -/
def raySuf (z : Fin 9 → ℕ) (r : Fin 9) : ℕ :=
  ∑ i : Fin 9, if r ≤ i then z i else 0

/-- Block multiplicities for the 9 positions `I(d, k) = (1, 2, k, d-5, d-4, d-3, d-2, d-1, d)`. -/
def blockMult (d k : ℕ) : Fin 9 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => k - 2
  | ⟨3, _⟩ => d - 5 - k
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 1

/-- Position vector `I(d, k) = (1, 2, k, d-5, d-4, d-3, d-2, d-1, d)`. -/
def posVec (d k : ℕ) : Fin 9 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => k
  | ⟨3, _⟩ => d - 5
  | ⟨4, _⟩ => d - 4
  | ⟨5, _⟩ => d - 3
  | ⟨6, _⟩ => d - 2
  | ⟨7, _⟩ => d - 1
  | ⟨8, _⟩ => d

/-- Total trace `T(z; d, k) = ∑_r I_r(d, k) z_r` of an unnormalized ray spectrum. -/
def rayTrace (z : Fin 9 → ℕ) (d k : ℕ) : ℕ :=
  ∑ r : Fin 9, posVec d k r * z r

/-- Normalized `p`-th spectral moment `m_p(z; d, k) = ∑_r m_r (s_r / T)^p` for real `p`. -/
noncomputable def rayMoment (z : Fin 9 → ℕ) (d k : ℕ) (p : ℝ) : ℝ :=
  ∑ r : Fin 9, (blockMult d k r : ℝ) * (((raySuf z r : ℝ) / (rayTrace z d k : ℝ)) ^ p)

/-- Excess-square functional `E_z(t) = ∑_r m_r (max(s_r/T - t, 0))^2` of a ray spectrum. -/
noncomputable def rayExcessSq (z : Fin 9 → ℕ) (d k : ℕ) (t : ℝ) : ℝ :=
  ∑ r : Fin 9, (blockMult d k r : ℝ) * (max ((raySuf z r : ℝ) / (rayTrace z d k : ℝ) - t) 0) ^ 2

/-- Single-spike APPT extremal family `λ^(1)(d) = (3, 1^{d-1}) / (d + 2)`. -/
noncomputable def firstMoment (d : ℕ) (p : ℝ) : ℝ :=
  ((3 : ℝ) ^ p + ((d : ℝ) - 1)) / (((d : ℝ) + 2) ^ p)

/-- Excess-square functional of `λ^(1)(d)`. -/
noncomputable def firstExcessSq (d : ℕ) (t : ℝ) : ℝ :=
  (max (3 / ((d : ℝ) + 2) - t) 0) ^ 2 +
    ((d : ℝ) - 1) * (max (1 / ((d : ℝ) + 2) - t) 0) ^ 2

/-- Ratio-two APPT extremal family `λ^(2)(d, k) = (2^k, 1^{d-k}) / (d + k)`. -/
noncomputable def ratioMoment (d k : ℕ) (p : ℝ) : ℝ :=
  ((k : ℝ) * (2 : ℝ) ^ p + ((d : ℝ) - (k : ℝ))) / (((d : ℝ) + (k : ℝ)) ^ p)

/-- Excess-square functional of `λ^(2)(d, k)`. -/
noncomputable def ratioExcessSq (d k : ℕ) (t : ℝ) : ℝ :=
  (k : ℝ) * (max (2 / ((d : ℝ) + (k : ℝ)) - t) 0) ^ 2 +
    ((d : ℝ) - (k : ℝ)) * (max (1 / ((d : ℝ) + (k : ℝ)) - t) 0) ^ 2

/-- Rényi-`p` entropy `H_p(m) = (1 / (1 - p)) * log m`. -/
noncomputable def renyiEntropy (m p : ℝ) : ℝ :=
  Real.log m / (1 - p)

/-- Ray 1: single-spike generator `(2, 0, 0, 0, 0, 0, 0, 0, 1)`. -/
def ray1 : Fin 9 → ℕ := ![2, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Ray 2: ratio-two generator `(0, 0, 1, 0, 0, 0, 0, 0, 1)`. -/
def ray2 : Fin 9 → ℕ := ![0, 0, 1, 0, 0, 0, 0, 0, 1]

/-- Spurious non-APPT vertex `z* = (0, 3, 0, 0, 0, 0, 0, 0, 2) ∈ C₅ \ C₆`. -/
def rayZStar : Fin 9 → ℕ := ![0, 3, 0, 0, 0, 0, 0, 0, 2]

/-- Direct verification that `λ^(1)(d) = (3, 1^{d-1})/(d+2)` satisfies BOTH Hildebrand LMIs
`L₁ ≽ 0` and `L₂ ≽ 0` for every `d ≥ 9`. -/
theorem firstFamily_L1_L2_psd (d : ℕ) (hd : 9 ≤ d) :
    let b : Fin 9 → ℝ := ![3 / (d + 2 : ℝ), 1 / (d + 2 : ℝ), 1 / (d + 2 : ℝ),
      1 / (d + 2 : ℝ), 1 / (d + 2 : ℝ), 1 / (d + 2 : ℝ),
      1 / (d + 2 : ℝ), 1 / (d + 2 : ℝ), 1 / (d + 2 : ℝ)]
    (L1 b).PosSemidef ∧ (L2 b).PosSemidef := by
  intro b
  have hd_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hL : L1 b = L2 b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L1, L2, b]
  have h1 : (L1 b).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [L1, b]
    · intro x
      have hx : star x ⬝ᵥ (L1 b).mulVec x =
          (2 / ((d : ℝ) + 2)) * ((x 0 - x 1) ^ 2 + (x 2) ^ 2) := by
        simp [L1, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring
      rw [hx]
      positivity
  exact ⟨h1, hL ▸ h1⟩

/-- Direct verification that `λ^(2)(d, k) = (2^k, 1^{d-k})/(d+k)` satisfies BOTH Hildebrand LMIs
`L₁ ≽ 0` and `L₂ ≽ 0` for every `3 ≤ k ≤ d - 6`. -/
theorem ratioFamily_L1_L2_psd (d k : ℕ) (hd : 9 ≤ d) (hk : 3 ≤ k) :
    let b : Fin 9 → ℝ := ![2 / ((d : ℝ) + k), 2 / ((d : ℝ) + k), 2 / ((d : ℝ) + k),
      1 / ((d : ℝ) + k), 1 / ((d : ℝ) + k), 1 / ((d : ℝ) + k),
      1 / ((d : ℝ) + k), 1 / ((d : ℝ) + k), 1 / ((d : ℝ) + k)]
    (L1 b).PosSemidef ∧ (L2 b).PosSemidef := by
  intro b
  have hdk_pos : (0 : ℝ) < (d : ℝ) + k := by positivity
  have hL : L1 b = L2 b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L1, L2, b]
  have h1 : (L1 b).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [L1, b]
    · intro x
      have hx : star x ⬝ᵥ (L1 b).mulVec x =
          (1 / ((d : ℝ) + k)) * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) := by
        simp [L1, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring
      rw [hx]
      positivity
  exact ⟨h1, hL ▸ h1⟩

end APPTAllP

end

end Papers.appt_spectral_moments
