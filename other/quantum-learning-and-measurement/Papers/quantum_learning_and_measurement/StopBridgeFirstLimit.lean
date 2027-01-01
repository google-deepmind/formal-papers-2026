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

public import Papers.quantum_learning_and_measurement.StopBridgeRunLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

namespace Timing

variable {α u v a b : ℝ} {k g s j : ℕ} {ls : List ℕ}
open Filter Topology

variable {M : ℕ → ℕ} {L : ℕ → List ℕ} {U : ℕ → ℝ} {B : ℕ} {t : ℝ}

variable {G S : ℕ → ℕ} {β : ℝ}

theorem packed_fraction (hp : 0 < p) (hk : k ≤ p) (g s : ℕ) :
    fraction p (List.replicate g p ++ List.replicate s k) =
      (walk (ratio p k) (g+1) (List.replicate s 0) / ((g+s+1:ℕ):ℝ))^2 := by
  rw [← packed_cuts,fraction_map hp hk (by simp),walk_cons,stretch_zero _ (by positivity)]
  have hh : calls (g::List.replicate s 0) = g+s+1 := by
    simp [calls,List.sum_replicate,add_assoc]
  rw [hh]

theorem packed_scaled (α : ℝ) (hm : Tendsto M atTop atTop)
    (he : ∀ n, M n = G n + S n + 1)
    (hb : Tendsto (fun n => (G n : ℝ) / M n) atTop (𝓝 β)) :
    Tendsto (fun n => (((G n:ℝ)+1)+α*calls (List.replicate (S n) 0)) / M n)
      atTop (𝓝 (β+(1-β)*α)) := by
  have hz := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp hm)
  have ht := hb.add hz
  rw [add_zero] at ht
  have hu := ht.add (((tendsto_const_nhds (x:=(1:ℝ))).sub ht).mul_const α)
  apply hu.congr'
  filter_upwards with n
  have hh : calls (List.replicate (S n) 0) = S n := by simp [calls,List.sum_replicate]
  simp only [Function.comp_apply,he,hh,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem packed_limit (hk : 0 < k) (hp : k ≤ p)
    (hm : Tendsto (fun n => G n + S n + 1) atTop atTop)
    (hb : Tendsto (fun n => (G n : ℝ) / ((G n + S n + 1 : ℕ) : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n => fraction p (List.replicate (G n) p ++ List.replicate (S n) k))
      atTop (𝓝 ((β+(1-β)*Real.sqrt ((k:ℝ)/p))^2)) := by
  have hp' := hk.trans_le hp
  have hl (n) : (List.replicate (S n) 0).length ≤ G n+S n+1 := by
    rw [List.length_replicate]
    omega
  have hv (n) : ∀ j ∈ List.replicate (S n) 0, j ≤ 0 := fun j hj =>
    (List.eq_of_mem_replicate hj).le
  have ht := packed_scaled (G:=G) (S:=S) (ratio p k) hm (fun _ => rfl) hb
  have hw := walk_limit (ratio_pos hp' hk) (ratio_le hp' hp) hm
    (Eventually.of_forall (fun n => show (0:ℝ) ≤ G n+1 by positivity))
    (Eventually.of_forall hl) (Eventually.of_forall hv) ht
  simp_rw [packed_fraction hp' hp]
  exact hw.pow 2

theorem half_value (hp : 0 < p) :
    ((1:ℝ)/2+(1-1/2)*Real.sqrt ((1:ℝ)/p))^2 / (1/p) = (1+Real.sqrt p)^2/4 := by
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)
  have hv : 0 < Real.sqrt p := by positivity
  rw [Real.sqrt_div (by positivity),Real.sqrt_one]
  field_simp
  rw [hh]
  ring

theorem half_limit (hp : 0 < p)
    (hm : Tendsto (fun n => G n + S n + 1) atTop atTop)
    (hb : Tendsto (fun n => (G n : ℝ) / ((G n + S n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 / 2)))
    (hc : Tendsto (fun n => calls (L n)) atTop atTop)
    (hr : ∀ᶠ n in atTop, ∀ j ∈ L n, j ≤ B) :
    Tendsto (fun n => fraction p (List.replicate (G n) p ++ List.replicate (S n) 1) /
      fraction p (cuts p 1 (L n))) atTop (𝓝 ((1+Real.sqrt p)^2/4)) := by
  have hu := packed_limit (k:=1) (by decide) hp hm hb
  have hv := bounded_limit (k:=1) (by decide) hp hc hr
  have hh := hu.div hv (by positivity)
  simp only [Nat.cast_one,half_value hp] at hh
  exact hh

end Timing
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
