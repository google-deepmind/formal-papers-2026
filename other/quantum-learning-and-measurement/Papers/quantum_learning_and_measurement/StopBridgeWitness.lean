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

public import Papers.quantum_learning_and_measurement.StopBridgeUniversalFrame
public import Papers.quantum_learning_and_measurement.EchoMemoryRelease

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
variable {budget : ℕ} {C : Mat n} {H : ι → Mat n} {e : ι ↪ Fin p}
  {K : Paths n a (a × n × n) ω m}

/-- `Retains` has type `Prop` in the companion construction. -/
def Retains (K : Paths n a b ω m) (H : ι → Mat n) (q : ℕ) : Prop :=
  (∃ h, K (fun _ => 1) h ≠ 0) ∧
  ∀ h, K (fun _ => 1) h ≠ 0 → ∀ j : Fin m, j.val + 1 < m →
    ∀ (d : Type) [Fintype d],
      Fits d (K (fun _ => 1) h) (fun i => K (place j (kick (H i))) h) →
        q ≤ Fintype.card d

omit [Fintype ι] [DecidableEq ι] [DecidableEq ω] [DecidableEq b] in
theorem Retains.required {K : Paths n a b ω m} {q : ℕ} (he : Retains K H q)
    (hk : Runs n b budget K) (hm : 2 ≤ m) : q ≤ budget := by
  obtain ⟨⟨x,hx⟩,hs⟩ := he
  let j : Fin m := ⟨0,by omega⟩
  obtain ⟨d,_,hb,hf⟩ := hk.cut (fun i => kick (H i)) j hm x
  exact (hs x hx j hm d hf).trans hb

omit [DecidableEq ι] in
theorem desired_partial (a : Type) [Finite a] [DecidableEq a] (C : Mat n) (e : ι ↪ Fin p)
    (H : ι → Mat n) (m : ℕ) (i : ι) :
    HasDerivAt (fun x : ℝ => desired a m C e H (Pi.single (e i) x))
      ((m : ℂ) • response (attach a C) (attach a (kick (H i) * C))) 0 := by
  let _ := Fintype.ofFinite a
  have hd := sensor_derivative e H i
  have hv : sensor e H (Pi.single (e i) (0:ℝ)) = 1 := by simp [sensor_zero]
  have hh := outer_derivative (target_derivative (a:=a) hv hd m C)
  rw [hv,target_one,response_smul_nat] at hh
  exact hh

omit [DecidableEq ι] [DecidableEq ω] in
theorem measured_partial (hk : Runs n (a × n × n) budget K) (e : ι ↪ Fin p)
    (H : ι → Mat n) (i : ι) :
    HasDerivAt (fun x : ℝ => experiment K e H (Pi.single (e i) x))
      (∑ j, outputD (K (fun _ => 1)) (K (place j (kick (H i))))) 0 :=
  hk.choi_derivative (by simp [sensor_zero]) (sensor_derivative e H i)

omit [DecidableEq ω] in
theorem Suitable.each_cut [Nonempty a] (hs : Suitable C H) (hk : Runs n (a × n × n) budget K)
    (he : Matches K C e H) :
    Retains K H (Fintype.card a * (Fintype.card ι + 1)) := by
  have hf := probe_frame (a:=a) hs.state hs.hermitian hs.balanced hs.centered hs.stable.definite
  have hy := hk.energy (kick_balance hs.hermitian hs.balanced)
  have hz : output (K (fun _ => 1)) = outer (attach a C) (attach a C) := by
    simpa only [experiment,desired,sensor_zero,target_one] using he.1
  have hd (i : ι) := (measured_partial hk e H i).deriv.symm.trans
    ((he.2 (e i)).trans (desired_partial a C e H m i).deriv)
  obtain ⟨hx,hh⟩ := branch_obstruction hf hy hz hd
  exact ⟨hx,fun x h j _ => hh x h j⟩

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
