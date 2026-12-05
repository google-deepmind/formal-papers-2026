/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierDilutedWindow
public import Papers.fourier_ten_percent.FourierRevelationRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common growing degree for the two spectral tests on all exposures and shifts. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierBinaryBranch
open FourierFreeModel FourierRevelationRates Filter RandomColorSpectralWindow

/-- Geometric cutoff and inverse errors decay to any inverse power of log n
using one integer degree bounded by a constant times log log n. -/
theorem geometric_degree_schedule {q₀ q₁ g : ℝ} (h₀ : 0 ≤ q₀) (h₀' : q₀ < 1)
    (h₁ : 0 ≤ q₁) (h₁' : q₁ < 1) (hg : 0 < g) (e : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ m : ℕ → ℕ,
      ∀ᶠ n in atTop, 0<m n ∧ (m n:ℝ) ≤ C * Real.log (L n) ∧
        q₀^(m n) ≤ invLog e n ∧ q₁^(m n)/g ≤ invLog e n := by
  let r := (1+max q₀ q₁)/2
  have hmax : max q₀ q₁<1 := max_lt h₀' h₁'
  have hmax0 : 0≤max q₀ q₁ := h₀.trans (le_max_left _ _)
  have rpos : 0<r := by dsimp [r]; linarith
  have rlt : r<1 := by dsimp [r]; linarith
  have hmr : max q₀ q₁≤r := by dsimp [r]; linarith
  have lr : Real.log r < 0 := Real.log_neg rpos rlt
  let D := ((e:ℝ)+1)/(-Real.log r)
  have dpos : 0<D := div_pos (by positivity) (neg_pos.mpr lr)
  let m (n : ℕ) := ⌈D*Real.log (L n)⌉₊
  refine ⟨D+1,by linarith,m,?_⟩
  have grows := Real.tendsto_log_atTop.comp log_grows
  filter_upwards [grows.eventually_ge_atTop 1, log_grows.eventually_ge_atTop
    (max 1 g⁻¹)] with n hlog hn
  change 1 ≤ Real.log (L n) at hlog
  have hL1 : 1≤L n := (le_max_left _ _).trans hn
  have hLg : g⁻¹ ≤ L n := (le_max_right _ _).trans hn
  have hL : 0<L n := zero_lt_one.trans_le hL1
  have mpos : 0<m n := Nat.ceil_pos.mpr (mul_pos dpos (by linarith))
  have mcap := Nat.ceil_lt_add_one (show 0≤D*Real.log (L n) from
    mul_nonneg dpos.le (by linarith))
  have mlow : D*Real.log (L n) ≤ (m n:ℝ) := Nat.le_ceil _
  have exponent : (m n:ℝ)*Real.log r ≤ -(((e:ℝ)+1)*Real.log (L n)) := by
    calc
      _ ≤ (D*Real.log (L n))*Real.log r := mul_le_mul_of_nonpos_right mlow lr.le
      _ = _ := by
        rw [mul_right_comm D, show D * Real.log r = -((e:ℝ)+1) by
          unfold D; rw [div_neg, neg_mul, div_mul_cancel₀ _ lr.ne]]
        ring
  have power : r^(m n) ≤ 1 / (L n)^(e+1) := calc
    _ = Real.exp ((m n:ℝ)*Real.log r) := by rw [Real.exp_nat_mul,Real.exp_log rpos]
    _ ≤ Real.exp (-(((e:ℝ)+1)*Real.log (L n))) := Real.exp_le_exp.mpr exponent
    _ = _ := by
      rw [Real.exp_neg,← Nat.cast_succ, Real.exp_nat_mul,Real.exp_log hL,one_div]
  have q₀pow := (pow_le_pow_left₀ h₀ ((le_max_left _ _).trans hmr) (m n)).trans power
  have q₁pow := (pow_le_pow_left₀ h₁ ((le_max_right _ _).trans hmr) (m n)).trans power
  refine ⟨mpos,by dsimp [m] at *; nlinarith,?_,?_⟩
  · refine q₀pow.trans (one_div_le_one_div_of_le (pow_pos hL e) ?_)
    rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hL.le _) hL1
  · apply (div_le_iff₀ hg).mpr
    refine q₁pow.trans ?_
    rw [invLog,pow_succ]
    have one : 1≤L n*g := (inv_le_iff_one_le_mul₀ hg).mp (by simpa [mul_comm] using hLg)
    apply (div_le_iff₀ (mul_pos (pow_pos hL _) hL)).mpr
    calc
      1 ≤ L n*g := one
      _ = (1 / L n^e * g) * (L n^e*L n) := by field_simp

/-- The local conditional tests attain the required logarithmic accuracy
at one growing degree throughout the full compact grid. -/
theorem calibrated_grid_tests (ρ lo hi : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hlo : 1 + edge ρ < lo) (e : ℕ) :
    ∃ g K C : ℝ, 0<g ∧ g≤K ∧ 2+max |lo| |hi|≤K ∧ 0<C ∧ ∃ m : ℕ → ℕ,
      ∀ᶠ n in atTop, 0<m n ∧ (m n:ℝ) ≤ C*Real.log (L n) ∧
        (cutoff K (g/2) g)^(m n)≤ invLog e n ∧ (1-(g/2)^2/K^2)^(m n)/(g/2) ≤ invLog e n ∧
        ∀ x ∈ Set.Icc lo hi, ∀ a (ha : 0≤a) (ha' : a≤1),
          let A := windowPencil ρ x a hρ half ha ha'
          let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
          let u := parameter ρ x
          ∀ (s : Bool) (j : Fin 3), 0<p.val j →
            ‖conditionalValue (repeatedMass p) s j
                (cfc (fun y : ℝ => (cutoff K (g/2) y)^(m n)) A)‖ ≤ invLog e n ∧
            ‖conditionalValue (repeatedMass p) s j (cfc (fun y : ℝ => inverseTest K y (m n)) A) -
              (((V ρ u-dilutedValues ρ u j)⁻¹:ℝ):ℂ)‖ ≤ invLog e n := by
  obtain ⟨g,K,hg,hgK,hKcap,hc,hi',tests⟩ := uniform_grid_polynomial_tests ρ lo hi hρ half hlo
  have hg' : 0 < g/2 := by positivity
  have hK : 0 < K := hg.trans_le hgK
  have hq : 1-g^2/K^2 ≤ 1-(g/2)^2/K^2 := by
    apply sub_le_sub_left; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg g])
        (sq_nonneg _)
  have qpos := hi'.1.trans hq
  have qlt : 1-(g/2)^2/K^2 < 1 := sub_lt_self _ (div_pos (sq_pos_of_pos hg') (sq_pos_of_pos hK))
  obtain ⟨C,hC,m,degrees⟩ := geometric_degree_schedule hc.1 hc.2 qpos qlt hg' e
  refine ⟨g,K,C,hg,hgK,hKcap,hC,m,?_⟩
  filter_upwards [degrees] with n hn
  refine ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,?_⟩
  intro x hx a ha ha'
  dsimp only
  intro s j hj
  have b := tests x hx a ha ha' s j (m n) hj
  have invbound : (1-g^2/K^2)^(m n)/g ≤ (1-(g/2)^2/K^2)^(m n)/(g/2) :=
    div_le_div₀ (pow_nonneg qpos _) (pow_le_pow_left₀ hi'.1 hq _) hg' (by linarith)
  exact ⟨b.1.trans hn.2.2.1,b.2.trans (invbound.trans hn.2.2.2)⟩

end FourierBinaryBranch

end

end Papers.fourier_ten_percent
