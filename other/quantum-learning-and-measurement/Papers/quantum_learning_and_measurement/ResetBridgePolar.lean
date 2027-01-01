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

public import Papers.quantum_learning_and_measurement.ResetBridgeCombine
public import Papers.quantum_learning_and_measurement.StopBridgeGeometry

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single lottery matching all derivative coordinates at once

The directional inequality is used only as an upper bound on the
target.  There is no need to know the exact support function of the
implementable body.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {B C : Procedures E} {F H : E → ℝ}
variable {K T : Set (E →L[ℝ] ℝ)} {g : E →L[ℝ] ℝ} {Y : Ω → ℝ}


variable {b : ℝ}

/-- `Reports` is given by `(∑ i, Y i * P i 0) = 0 ∧ Calibrated P Y g ∧ StopBridge.second Y P ≤ b`.
-/
def Reports (P : Ω → E → ℝ) (Y : Ω → ℝ) (g : E →L[ℝ] ℝ) (b : ℝ) : Prop :=
  (∑ i, Y i * P i 0) = 0 ∧ Calibrated P Y g ∧ StopBridge.second Y P ≤ b

lemma Reports.risk_le (h : Reports P Y g b) : risk P Y ≤ b := by
  have hm : StopBridge.mean Y (observe 0 P) 0 = 0 := by
    simpa only [StopBridge.mean,observe,StopBridge.line,zero_smul] using h.1
  simpa only [risk,StopBridge.variance,hm,sub_zero,observe,StopBridge.line,zero_smul,
    StopBridge.second] using h.2.2

lemma rescale_report (hl : Law P) (hb : 0 ≤ b) {z : E →L[ℝ] ℝ} (hm : Moments P Y z)
    (hz : √b • z = g) : Reports P (fun i => √b * Y i) g b := by
  refine ⟨?_,?_,?_⟩
  · simp only [mul_assoc,← Finset.mul_sum,hm.centered,mul_zero]
  · intro v
    rw [show StopBridge.mean (fun i => √b * Y i) (observe v P) =
      fun t => √b * StopBridge.mean Y (observe v P) t from by
        ext t; simp only [StopBridge.mean,Finset.mul_sum,mul_assoc]]
    rw [← hz]
    exact (hm.calibrated hl v).const_mul _
  · simp only [StopBridge.second,mul_pow,mul_assoc,← Finset.mul_sum,Real.sq_sqrt hb]
    exact mul_le_of_le_one_right hb hm.budget

variable [FiniteDimensional ℝ E]

theorem Body.separation (h : Body B F K) (hg : ∀ v, g v ≤ √(F v)) :
    g ∈ convexHull ℝ K := by
  by_contra hn
  obtain ⟨l,a,hu,hl⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ K) (compact_hull h.compact).isClosed hn
  obtain ⟨v,he⟩ := eval_exists l
  obtain ⟨z,hz,hv⟩ := h.response v
  have hs := (hu z (subset_convexHull ℝ K hz)).trans hl
  rw [he z,he g] at hs
  exact hs.not_ge ((hg v).trans hv)

theorem Body.draw (h : Body B F K) (hg : g ∈ convexHull ℝ K) :
    realizes (Draw B) g := by
  obtain ⟨ι,_,z,w,hc,hz,hw,ht,he⟩ := positive_mixture hg
  rw [dual_dimension] at hc
  choose Ω f P Y hd hl hm using fun i => h.available (z i) (hz i)
  have hw' := fun i => (hw i).le
  have hs := Moments.mix hl hm hw' ht
  rw [he] at hs
  exact ⟨Σ i, Ω i,inferInstance,_,_,.mix hc hw ht hd,Law.mix hl hw' ht,hs⟩

theorem Body.program (h : Body B F K) (hb : 0 ≤ b) (hg : ∀ v, g v ^ 2 ≤ b * F v) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Y : Ω → ℝ),
      Draw B Ω P ∧ Law P ∧ Reports P Y g b := by
  let z := (√b)⁻¹ • g
  have hz (v : E) : z v ≤ √(F v) := by
    change (√b)⁻¹ * g v ≤ _
    rcases hb.eq_or_lt with hz|hp
    · rw [← hz,Real.sqrt_zero,_root_.inv_zero,zero_mul]
      exact Real.sqrt_nonneg _
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hp),← Real.sqrt_mul hb]
    exact Real.le_sqrt_of_sq_le (hg v)
  have he : √b • z = g := by
    rcases hb.eq_or_lt with hz|hp
    · ext v
      have hv := hg v
      rw [← hz,zero_mul] at hv
      change √b * z v = g v
      rw [← hz,Real.sqrt_zero,zero_mul]
      nlinarith only [hv]
    · rw [show z = _ from rfl,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne',one_smul]
  obtain ⟨Ω,_,P,Y,hd,hl,hm⟩ := h.draw (h.separation hz)
  exact ⟨_,_,_,_,hd,hl,rescale_report hl hb hm he⟩

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
