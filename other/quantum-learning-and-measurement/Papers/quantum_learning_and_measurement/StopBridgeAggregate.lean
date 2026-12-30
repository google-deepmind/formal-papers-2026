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

public import Papers.quantum_learning_and_measurement.StopBridgeTailProcess

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype H]

/-- `totals` is given by `fun i => ∑ a, scales (x a) (y a) i`. -/
def totals (x : H → E) (y : H → Fin p → E) : Profile p :=
  fun i => ∑ a, scales (x a) (y a) i

/-- `proposals` is given by `fun i => ∑ a, trial (x a) (y a) i`. -/
def proposals (x : H → E) (y : H → Fin p → E) : Profile p :=
  fun i => ∑ a, trial (x a) (y a) i

variable (x : H → E) (y : H → Fin p → E)

theorem totals_sorted : Sorted (totals x y) :=
  Sorted.sum (X:=fun a => scales (x a) (y a)) (fun _ => spectrum_sorted _)

theorem totals_supported {k : ℕ} (hk : finrank ℂ E ≤ k + 1) :
    Supported (totals x y) (min p k) := by
  intro i hi
  refine sum_eq_zero fun a _ => ?_
  have he := retained_rank (x a) (y a)
  have ht : finrank ℂ (retained (x a) (y a)).range ≤ k := by omega
  exact spectrum_supported _ ht i (by omega)

theorem aggregate (hx : ∑ a, ‖x a‖ ^ 2 = 1) (i : Fin p) :
    proposals x y i ≤ boost (totals x y) i := by
  let f := fun a => scales (x a) (y a) i
  have hf (a : H) : 0 ≤ f a := (spectrum_sorted _).nonneg _
  have hc := Real.sum_sqrt_mul_sqrt_le univ (fun a => sq_nonneg ‖x a‖) hf
  simp only [Real.sqrt_sq (norm_nonneg _),hx,Real.sqrt_one,one_mul] at hc
  change (∑ a, (‖x a‖ + Real.sqrt (f a))^2) ≤ (1 + Real.sqrt (∑ a, f a))^2
  simp only [add_sq,Real.sq_sqrt (hf _),sum_add_distrib,hx,mul_assoc,← Finset.mul_sum,
    Real.sq_sqrt (sum_nonneg (fun a _ => hf a)),one_pow,one_mul]
  gcongr

theorem proposals_tail (hx : ∑ a, ‖x a‖ ^ 2 = 1)
    {c : Counter p} (ht : TailLE (totals x y) c.x) :
    TailLE (proposals x y) (boost c.x) :=
  (tail_mono (aggregate x y hx)).trans
    (ht.increases (totals_sorted x y).nonneg c.sorted)

theorem proposals_gain (hx : ∑ a, ‖x a‖ ^ 2 = 1)
    {c : Counter p} (ht : TailLE (totals x y) c.x) :
    (∑ i, proposals x y i) - ∑ i, totals x y i ≤ gain c.x := by
  have hh := (tail_mono (aggregate x y hx)).total
  rw [boost_total (totals_sorted x y).nonneg] at hh
  have hr := (ht.roots (totals_sorted x y).nonneg c.sorted).total
  unfold gain at *
  linarith only [hh,hr]

variable {W : H → Type} [∀ a, NormedAddCommGroup (W a)] [∀ a, InnerProductSpace ℂ (W a)]

theorem calls_gain (V : ∀ a, E →ₗᵢ[ℂ] Probe p (W a))
    (hx : ∑ a, ‖x a‖ ^ 2 = 1) {c : Counter p} (ht : TailLE (totals x y) c.x)
    (hb : ∑ a, budget (x a) (y a) ≤ c.info) (k : ℕ) :
    ∑ a, budget (V a (x a)) (callTangent (V a) (x a) (y a)) ≤ (c.step k).info := by
  refine (sum_le_sum (fun a _ => before_instrument (V a) (x a) (y a))).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,add_sub_assoc,sum_comm (f:=fun a i => trial (x a) (y a) i),
    sum_comm (f:=fun a i => scales (x a) (y a) i)]
  exact add_le_add hb (proposals_gain x y hx ht)

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
