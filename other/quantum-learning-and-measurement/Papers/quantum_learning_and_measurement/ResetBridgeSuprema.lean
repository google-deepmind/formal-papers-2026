/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.ResetBridgeSimultaneous

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Supremal contrast ratios over classes of finite trees
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


open Filter Topology ResetInventory.Geometric

namespace Tree

variable {n z : ℝ} {t : Tree} {a b d : Bool}


open ResetInventory Endpoint

variable {m : ℕ} {A : ℕ → Tree → Prop}


/-- `ratios` is given by `{r | ∃ t, A m t ∧ 0 < t.value b true prior ∧ r = t.value a false prior /
t.value b true prior}`. -/
def ratios (A : ℕ → Tree → Prop) (a b : Bool) (m : ℕ) : Set ℝ :=
  {r | ∃ t, A m t ∧ 0 < t.value b true prior ∧ r = t.value a false prior / t.value b true prior}

lemma ratio_upper (a b : Bool) (hm : 2 ≤ m) (hb : ∀ t, A m t → t.budget ≤ m) :
    Real.sqrt (1+varyingFactor m) ∈ upperBounds (ratios A a b m) := by
  rintro _ ⟨t,ht,_,rfl⟩
  exact Real.le_sqrt_of_sq_le (t.ratio_finite a b (Nat.ofNat_le_cast.mpr hm) (hb t ht))

theorem supremum_upper (a b : Bool) (hm : 2 ≤ m) (hb : ∀ t, A m t → t.budget ≤ m) :
    sSup (ratios A a b m) / Real.sqrt (Real.log m) ≤
      Real.sqrt ((1+varyingFactor m) / Real.log m) := by
  have hn : 2 ≤ (m:ℝ) := Nat.ofNat_le_cast.mpr hm
  have h : 0 ≤ 1+varyingFactor m := by
    have h₁ := Real.log_nonneg (count_log hn)
    have h₂ := Real.log_nonneg (show 1 ≤ (m:ℝ) by linarith)
    unfold varyingFactor
    positivity
  rw [Real.sqrt_div h]
  exact div_le_div_of_nonneg_right (Real.sSup_le (fun _ h => ratio_upper a b hm hb h)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

lemma curve_reaches {v : ℝ} (hv : v < 1 / 2) : ∃ z : ℝ, 0 < z ∧ v < curve z/(2*z) := by
  let f := fun z : ℝ => 1/(2*Real.sqrt (z^2+1))
  have hc : Continuous f := by unfold f;fun_prop (disch := intro x; positivity)
  have he : f 0 = 1/2 := by simp [f]
  have h : Tendsto f (𝓝[>] 0) (𝓝 (1/2)) :=
    he ▸ (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0))
  have hp : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨z,hz,hh⟩ := (hp.and (h.eventually (lt_mem_nhds hv))).exists
  refine ⟨z,hz,hh.trans_le ?_⟩
  have h₁ := Real.sqrt_le_sqrt (rational_energy (sq_nonneg z))
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hz.le] at h₁
  refine le_trans ?_ (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ 2*z))
  unfold f
  have hp : 0 < Real.sqrt (z^2+1) := by positivity
  field_simp
  exact le_rfl

lemma ratio_lower (a b : Bool) {v : ℝ} (hz : 0 < z) (hv : v < curve z / (2 * z))
    (hb : ∀ᶠ m : ℕ in atTop, ∀ t, A m t → t.budget ≤ m)
    (hw : ∀ᶠ m in atTop, A m (experiment canonical z m)) :
    ∀ᶠ m : ℕ in atTop, v < sSup (ratios A a b m)/Real.sqrt (Real.log m) := by
  have h := declared_limit canonical hz.le b
  have hp : 0 < 2*z := by positivity
  have h' := (stop_limit canonical hz.le a).div h hp.ne'
  filter_upwards [hb,hw,eventually_ge_atTop 2,h.eventually (lt_mem_nhds hp),
    h'.eventually (lt_mem_nhds hv)] with m h₁ h₂ hm hd hv'
  let t := experiment canonical z m
  have hu : BddAbove (ratios A a b m) := ⟨_,ratio_upper a b hm h₁⟩
  have ht : 0 < t.value b true prior := pos_of_mul_pos_right hd (Real.sqrt_nonneg _)
  have hl := le_csSup hu (show t.value a false prior/t.value b true prior ∈ ratios A a b m from
    ⟨t,h₂,ht,rfl⟩)
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hl (Real.sqrt_nonneg _))
  rwa [← div_mul_eq_div_div,mul_comm]

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
