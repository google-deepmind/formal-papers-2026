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

public import Papers.quantum_learning_and_measurement.GuardedPhaseIndependent
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharpness for every length and uniformly over lengths

Small identical visibilities and independent measurements already
force the finite factor. The limit of the sharp finite factors is e.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.GuardedPhase

/-- `uniformH` is given by `coherentValue (fun _ : Fin m => (1 : ℝ)) (fun _ => c)`. -/
def uniformH (m : ℕ) (c : ℝ) :=
  coherentValue (fun _ : Fin m => (1 : ℝ)) (fun _ => c)

/-- `uniformJ` is given by `unrestricted (fun _ : Fin m => v) (fun _ => (1 : ℝ))`. -/
def uniformJ (m : ℕ) (v : ℝ) :=
  unrestricted (fun _ : Fin m => v) (fun _ => (1 : ℝ))

theorem independent_uniform (m : ℕ) {v : ℝ} (hv : Valid v) :
    (m : ℝ) * v^2 ≤ uniformJ m v := by
  simpa [uniformJ] using independent_lower (ι := Fin m) (v := fun _ => v)
    (d := fun _ => 1) (fun _ => hv)

theorem uniform_one {v : ℝ} (hv : Valid v) : uniformH 1 (noise v)^2 = v^2 := by
  let d : Fin 1 → ℝ := fun _ => 1
  let C : Fin 1 → ℝ := fun _ => noise v
  have hb : d ∈ cube (Fin 1) := fun _ => ⟨zero_le_one,le_rfl⟩
  have hs : Stationary d C d := by
    intro i
    simp [signal,d]
  have hmax := (stationary_iff_max (d := d) (C := C) (fun _ => zero_lt_one)
    (fun _ => noise_pos hv) hb).mp hs
  have hg : IsGreatest (response d C '' cube (Fin 1)) (response d C d) := by
    refine ⟨⟨_,hb,rfl⟩,?_⟩
    rintro _ ⟨b,h,rfl⟩
    exact hmax _ h
  change (sSup (response d C '' cube (Fin 1)))^2 = _
  rw [hg.csSup_eq]
  have he : response d C d = retained v 1 := by simp [response,signal,normalizer,d,C,retained]
  rw [he,retained_one hv]

theorem uniform_identity {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c)
    (hl : 1 ≤ (k : ℝ) * c) :
    (uniformH (k+1) c)^2 * c * finiteFactor (k+1) = (k : ℝ)+1 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let d : Fin (k+1) → ℝ := fun _ => 1
  let C : Fin (k+1) → ℝ := fun _ => c
  let t := √(1 / ((k : ℝ)*c))
  let b : Fin (k+1) → ℝ := fun _ => t
  have ht : 0 < t := by unfold t; positivity
  have h2 : t^2 = 1/((k : ℝ)*c) := Real.sq_sqrt (by positivity)
  have hb : b ∈ cube (Fin (k+1)) := fun _ =>
    ⟨ht.le,Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr hl)⟩
  have hsig : signal d b = ((k : ℝ)+1)*t := by simp [signal,d,b]
  have hs : Stationary d C b := by
    intro i
    have he : (signal d b - d i*b i)*C i*b i = d i := by
      rw [hsig]
      change (((k : ℝ)+1)*t - 1*t)*c*t = 1
      rw [show (((k : ℝ)+1)*t - 1*t)*c*t = k*c*t^2 by ring,h2]
      field_simp
    exact ⟨ht,he.le,fun _ => he⟩
  have hmax := (stationary_iff_max (d := d) (C := C) (fun _ => zero_lt_one)
    (fun _ => hc) hb).mp hs
  have hg : IsGreatest (response d C '' cube (Fin (k+1))) (response d C b) := by
    refine ⟨⟨_,hb,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hmax _ hx
  have hcost : (normalizer C b)^2 = (1+(k : ℝ)⁻¹)^(k+1) := by
    rw [normalizer_sq (fun _ => hc : ∀ i, 0 < C i)]
    have he : c*t^2 = (k : ℝ)⁻¹ := by rw [h2]; field_simp
    simp [b,he]
  change (sSup (response d C '' cube (Fin (k+1))))^2 * c * finiteFactor (k+1) = _
  rw [hg.csSup_eq,response,div_pow,hcost,hsig,mul_pow,h2,finiteFactor_succ,pow_succ]
  field_simp
  rw [pow_succ]
  field_simp

theorem uniform_formula {k : ℕ} (hk : 0 < k) {v : ℝ} (hv : Valid v)
    (hl : 1 ≤ (k : ℝ) * noise v) :
    uniformH (k+1) (noise v)^2 = ((k : ℝ)+1)*v^2 *
      (1-((k : ℝ)+1)⁻¹)^k / (1-v^2) := by
  have h := uniform_identity hk (noise_pos hv) hl
  rw [finiteFactor_formula (by omega), Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one] at h
  have hv' := hv.1
  have hq : 0 < 1-v^2 := by nlinarith only [hv.1,hv.2]
  have hp : 0 < (1-((k : ℝ)+1)⁻¹)^k := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    exact pow_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))) _
  apply (eq_div_iff hq.ne').mpr
  rw [← div_eq_mul_inv,div_eq_iff hp.ne'] at h
  have hm : noise v * v^2 = 1-v^2 := div_mul_cancel₀ _ (sq_pos_of_pos hv').ne'
  rw [← hm,← mul_assoc,h]
  ring

/-- A factor valid for all homogeneous lists of one fixed length
must be at least the stated finite constant. -/
theorem finite_sharp {m : ℕ} (hm : 0 < m) {K : ℝ}
    (hK : ∀ v : ℝ, Valid v → uniformJ m v ≤ K * uniformH m (noise v)^2) :
    finiteFactor m ≤ K := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  by_cases hk : k = 0
  · subst k
    have hv : Valid (1/2) := by norm_num [Valid]
    have h := (independent_uniform 1 hv).trans (hK _ hv)
    rw [uniform_one hv] at h
    norm_num [finiteFactor] at h ⊢
    linarith only [h]
  let F := finiteFactor (k+1)
  have hF : 0 < F := finiteFactor_pos _
  by_contra! hlt
  have hg : 0 < (F-K)/(2*F) := div_pos (sub_pos.mpr hlt) (by positivity)
  let v := min (1/2 : ℝ) (√((F-K)/(2*F)))
  have hv0 : 0 < v := lt_min (by norm_num) (Real.sqrt_pos.mpr hg)
  have hv1 : v ≤ 1/2 := min_le_left _ _
  have hv : Valid v := ⟨hv0,by linarith only [hv1]⟩
  have hv2 : v^2 ≤ (F-K)/(2*F) :=
    (pow_le_pow_left₀ hv0.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hg.le)
  rw [le_div_iff₀ (by positivity)] at hv2
  have hgap : K < F*(1-v^2) := by
    have : K < F := hlt
    linarith only [hv2,this]
  have hc : 1 ≤ noise v := (one_le_div (sq_pos_of_pos hv0)).mpr
    (by nlinarith only [hv0,hv1])
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have he := uniform_identity (Nat.pos_of_ne_zero hk) (noise_pos hv)
      (one_le_mul_of_one_le_of_one_le hk' hc)
  have hh : 0 < uniformH (k+1) (noise v)^2 := by
    have hp : 0 < (k : ℝ)+1 := by positivity
    exact pos_of_mul_pos_left (pos_of_mul_pos_left (he.trans_gt hp) hF.le) (noise_pos hv).le
  have hge : (k+1 : ℕ)*v^2 ≤ K * uniformH (k+1) (noise v)^2 :=
    (independent_uniform (k+1) hv).trans (hK _ hv)
  have hvn : noise v * v^2 = 1-v^2 := div_mul_cancel₀ _ (sq_pos_of_pos hv0).ne'
  apply (not_le_of_gt (mul_lt_mul_of_pos_right hgap hh))
  refine le_trans (le_of_eq ?_) hge
  rw [Nat.cast_add,Nat.cast_one,← he,← hvn]
  unfold F
  ring

theorem factor_limit :
    Tendsto (fun k : ℕ => finiteFactor (k+1)) atTop (𝓝 (Real.exp 1)) := by
  simpa only [finiteFactor_succ,one_div] using Real.tendsto_one_add_div_pow_exp 1

/-- The same extremal family forces the constant e across all lengths. -/
theorem universal_sharp {K : ℝ} (hK : ∀ (m : ℕ), 0 < m → ∀ v : ℝ, Valid v →
    uniformJ m v ≤ K * uniformH m (noise v)^2) : Real.exp 1 ≤ K := by
  exact le_of_tendsto factor_limit (Eventually.of_forall fun k =>
    finite_sharp (Nat.succ_pos k) (hK _ (Nat.succ_pos k)))

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
