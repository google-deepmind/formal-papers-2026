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

public import Papers.fourier_ten_percent.FourierTenPercentUpperAssembly
public import Papers.fourier_ten_percent.FourierTenPercentLimit
public import Papers.fourier_ten_percent.FourierFreeModelStageAccuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! End-to-end sparse principal Fourier edge at one-tenth density. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTenPercentTheorem

open Filter Finset Matrix FourierBinaryBranch FourierFreeModel FourierRevelationRates
  FourierScalarBudgetSchedule FourierScalarExteriorUniform FourierTenPercentStageLaw
  FourierTenPercentLocalTests FourierTenPercentOldProbability FourierTenPercentUpperAssembly
  FourierTenPercentFlat FourierTenPercentUpper FourierTenPercentLimit
  FourierScalarRevealGrid FourierRevealGridProbability RandomDenseCompression
open scoped Topology Matrix Matrix.Norms.L2Operator Classical

private theorem invLog_antitone {n a b : ℕ} (hL : 1 ≤ L n) (hab : a ≤ b) :
    invLog b n ≤ invLog a n :=
  one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hL) _) (pow_le_pow_right₀ hL hab)

/-- In all sufficiently large dimensions, the probability of exceeding
\(3/5+\varepsilon\) is at most any prescribed inverse power of dimension.
The Bernoulli selector is shared between rows and columns. -/
theorem upper_tail_rate (A ε : ℝ) (hA : 0≤A) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      prob (tenthLaw n) (fun σ => 3/5+ε < principalNorm (fourierMatrix n) (selected σ)) ≤
        (n:ℝ)^(-A) := by
  let lo : ℝ := 8/5+ε/2
  let hi : ℝ := 8/5+ε
  have hρ : (0:ℝ)<1/10 := by norm_num
  have half : (1/10:ℝ)<1/2 := by norm_num
  have hlo : 1+edge (1/10)<lo := by rw [one_tenth_edge]; dsimp [lo]; linarith
  have int : lo<hi := by dsimp [lo,hi]; linarith
  obtain ⟨C,hC,coeff⟩ := coefficient_uniform (lo:=lo) (hi:=hi) hρ half hlo
  obtain ⟨g,K,D,hg,hgK,hK,hD,m,tests⟩ := uniform_stage_accuracy (1/10) lo hi hρ half hlo 80
  have hg' : 0<g/2 := by linarith
  have gK' : g/2<K := by linarith
  have degree : ∀ᶠ n in atTop, (m n:ℝ) ≤ D*Real.log (L n) ∧
      (1-(g/2)^2/K^2)^(m n)/(g/2) ≤ invLog 2 n := by
    filter_upwards [tests,log_grows.eventually_ge_atTop 1] with n h hn
    exact ⟨h.2.1,h.2.2.1.trans (invLog_antitone hn (by decide))⟩
  have out := upper_from_entries (g:=g/2) hA hC.le hD.le hg' gK' hK hlo int coeff m degree
  have closed := out (by
    filter_upwards [tests,log_grows.eventually_ge_atTop 2] with n h hn
    intro hn0 hv
    dsimp only
    intro j t ht τ wordGood
    let q := budget n hv C hC.le
    have hL : 1 ≤ L n := by linarith
    have hLp : 0<L n := by linarith
    have theta_pos : 0 < q.theta := by
      change 0 < 1/L n^16
      positivity
    have theta_lt : q.theta<1 := by
      change 1/L n^16 < 1
      exact (div_lt_one (pow_pos hLp _)).2 (one_lt_pow₀ (by linarith) (by decide))
    have above : 1+edge (1/10)<t := hlo.trans_le ht.1
    have hU := (stage_fourier_data n
      (fun i j => Classical.propDecidable (i=j)) inferInstance).1
    have entry := h.2.2.2 (ZMod n) (batchCount A n) (fourierMatrix n) hU τ j.val t ht
      (exposure q.theta j.val) (exposure_nonneg q.hTheta q.hTheta' _)
      (exposure_le_one q.hTheta' _) (fun i => sampled_atom_pos theta_pos theta_lt j.val false (τ i))
      wordGood
    apply entryTests_of_uniform q _ τ j.val (m n) hρ half above
      (show invLog 80 n ≤ q.leverage/2 by change _ ≤ 2*invLog 80 n/2; linarith)
      (invLog_antitone hL (show 20≤80 by decide))
      (invLog_antitone hL (show 2≤80 by decide))
    exact entry)
  have same : hi-1 = 3/5+ε := by dsimp [hi]; ring
  simpa only [same] using closed

/-- The largest singular value of the normalized DFT restricted to the
same Bernoulli-10% set of rows and columns converges in probability to 3/5. -/
theorem converges_in_probability :
    ∀ ε : ℝ, 0<ε → Tendsto (fun n : ℕ =>
      prob (tenthLaw (n+1)) (fun σ => ε < |sampleNorm n σ-3/5|)) atTop (𝓝 0) := by
  apply limit_of_eventual_upper_tail
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (upper_tail_rate 1 ε zero_le_one hε)
  apply eventually_atTop.2
  refine ⟨N,?_⟩
  intro n hn
  have h := hN (n+1) (by omega)
  simpa only [sampleNorm,Real.rpow_neg_one,one_div,Nat.cast_succ] using h

end FourierTenPercentTheorem

end

end Papers.fourier_ten_percent
