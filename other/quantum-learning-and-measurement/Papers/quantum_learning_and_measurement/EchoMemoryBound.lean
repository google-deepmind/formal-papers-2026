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

public import Papers.quantum_learning_and_measurement.EchoMemorySensor
public import Papers.quantum_learning_and_measurement.EchoMemoryInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A memory lower bound for preserving nominal channels and their first partial derivatives
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {n a r ι p ω : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype r] [Fintype ι] [Fintype ω] {budget m : ℕ}
  {K : Paths n a (a × n × r) ω m} {H : ι → Mat n} {C : Matrix n r ℂ}

/-- Terminal Choi matrix for a repeated query. -/
def experiment (K : Paths n a (a × n × r) ω m) (e : ι ↪ p) (H : ι → Mat n) (θ : p → ℝ) :=
  output (K (fun _ => sensor e H θ))

/-- Choi matrix of the target isometric channel. -/
def desired (a : Type) [DecidableEq a] (m : ℕ) (C : Matrix n r ℂ) (e : ι ↪ p)
    (H : ι → Mat n) (θ : p → ℝ) :=
  let T := target a m C (sensor e H θ)
  outer T T

variable [DecidableEq p] [Nonempty a]

/-- Exact agreement at the origin and of all ordinary first partial derivatives. -/
def Matches (K : Paths n a (a × n × r) ω m) (C : Matrix n r ℂ) (e : ι ↪ p)
    (H : ι → Mat n) : Prop :=
  experiment K e H 0 = desired a m C e H 0 ∧
  ∀ j : p, deriv (fun t => experiment K e H (Pi.single j t)) 0 =
    deriv (fun t => desired a m C e H (Pi.single j t)) 0

/-- The first-cut obstruction, including the nominal-only case of zero active directions. -/
theorem Runs.sensor_bound (hk : Runs n (a × n × r) budget K) (hm : 2 ≤ m)
    (hc : (C * Cᴴ).trace = 1)
    (hh : ∀ i, (H i).IsHermitian)
    (hb : ∑ i, H i * H i = (Fintype.card ι : ℂ) • (1 : Mat n))
    (hz : ∀ i, (C * Cᴴ * H i).trace = 0)
    (hp : (gram (C * Cᴴ) H).PosDef) {e : ι ↪ p} (he : Matches K C e H) :
    Fintype.card a * (Fintype.card ι + 1) ≤ budget := by
  let V := fun i (t : ℝ) => sensor e H (Pi.single (e i) t)
  have hv (i : ι) : V i 0 = 1 := by simp [V,sensor_zero]
  have hd (i : ι) : HasDerivAt (V i) (kick (H i)) 0 := sensor_derivative e H i
  refine hk.derivative_bound (T := fun i t => target a m C (V i t)) hm hv hd
    (kick_balance hh hb) (probe_frame hc hh hb hz hp)
    (fun i => by rw [hv,target_one]) (fun i => target_derivative (hv i) (hd i) m C)
    ?_ (fun i => he.2 (e i))
  simpa only [experiment,desired,sensor_zero,target_one] using he.1

/-- With the maximum number of active directions this is the claimed
dimension bound in terms of the sensor and ambient parameter dimensions. -/
theorem Runs.dimension_bound [Fintype p] [Nonempty n]
    (hk : Runs n (a × n × r) budget K) (hm : 2 ≤ m)
    (hc : (C * Cᴴ).trace = 1)
    (hh : ∀ i, (H i).IsHermitian)
    (hb : ∑ i, H i * H i = (Fintype.card ι : ℂ) • (1 : Mat n))
    (hz : ∀ i, (C * Cᴴ * H i).trace = 0)
    (hp : (gram (C * Cᴴ) H).PosDef) {e : ι ↪ p} (he : Matches K C e H)
    (ht : Fintype.card ι = min (Fintype.card p) (Fintype.card n ^ 2 - 1)) :
    Fintype.card a * min (Fintype.card p + 1) (Fintype.card n ^ 2) ≤ budget := by
  have hn : 0 < Fintype.card n ^ 2 := pow_pos Fintype.card_pos _
  rw [show min (Fintype.card p + 1) (Fintype.card n ^ 2) = Fintype.card ι + 1 by omega]
  exact hk.sensor_bound hm hc hh hb hz hp he


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
