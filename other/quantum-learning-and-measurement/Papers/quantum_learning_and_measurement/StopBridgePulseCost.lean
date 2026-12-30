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

public import Papers.quantum_learning_and_measurement.StopBridgePulse

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]


variable {B : Multiset ℕ} {flex : Bool}

/-- Fields of `Allowed` for the companion construction: `available`, `declared`. -/
structure Allowed (flex : Bool) (B : Multiset ℕ) (G : Grid n) : Prop where
  /-- `Allowed.available` has type `∀ i : Fin n, duration G i ∈ B`. -/
  available : ∀ i : Fin n, duration G i ∈ B
  /-- `Allowed.declared` has type `flex = false → n = 1`. -/
  declared : flex = false → n = 1

/-- `rate` is given by `if flex then shifted L 0 else 1`. -/
def rate (flex : Bool) (L : ℕ) : ℝ := if flex then shifted L 0 else 1

theorem rate_nonneg (flex : Bool) (L : ℕ) : 0 ≤ rate flex L := by
  unfold rate
  split
  · exact shifted_nonneg _ le_rfl
  exact zero_le_one

theorem grid_one (G : Grid 1) {q : ℕ → ℝ} (hq : IsLaw 1 q) :
    G.J q = G.second q := by
  have he : q 0 = 1 := by simpa only [sum_range_one] using hq.mass
  simp [Grid.J,Grid.width,Grid.second,G.origin,hq.tail_zero,he]

theorem Allowed.price (h : Allowed flex B G) (hl : Cap B L)
    {q : ℕ → ℝ} (hq : IsLaw n q) : G.J q ≤ rate flex L * G.second q := by
  cases flex with
  | false =>
    obtain rfl := h.declared rfl
    simp [rate,grid_one G hq]
  | true =>
    have hn : 0 < n := hq.pos
    let i : Fin n := ⟨n-1,by omega⟩
    have hx : G.b n ≤ L := by
      simpa only [duration,i,Nat.sub_add_cancel hn] using hl _ (h.available i)
    simpa only [rate,ite_true,zero_mul,add_zero] using G.cap_bound hq le_rfl hx

omit [∀ i, DecidableEq (β i)] in
theorem Packet.cost (p : Packet G β) (ha : Allowed flex B G) (hl : Cap B L) (θ : ℝ) :
    (∑ i, qfi (p.path θ i)) ≤
      rate flex L * ∑ i, mass (p.path θ i) 0 * (duration G i : ℝ)^2 := by
  classical
  obtain ⟨hq,hb⟩ := p.quantum θ
  refine (hb.trans (ha.price hl hq)).trans_eq ?_
  rw [Grid.second,← Fin.sum_univ_eq_sum_range]
  apply congrArg (rate flex L * ·)
  exact sum_congr rfl fun i _ => by rw [p.law_at,mul_comm]; rfl

omit [∀ i, DecidableEq (β i)] in
theorem Packet.allowance (p : Packet G β) (ha : Allowed flex B G) (hl : Cap B L) (θ : ℝ) :
    (∑ i, qfi (p.path θ i)) +
      ∑ i, mass (p.path θ i) 0 * (rate flex L * energy (B.erase (duration G i))) ≤
        rate flex L * energy B := by
  classical
  refine (add_le_add_left (p.cost ha hl θ) _).trans_eq ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  calc
    _ = ∑ i, mass (p.path θ i) 0 * (rate flex L * energy B) := by
      refine sum_congr rfl fun i _ => ?_
      have he := energy_erase (ha.available i)
      rw [← he]
      ring
    _ = _ := by rw [← Finset.sum_mul,p.total,one_mul]

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
