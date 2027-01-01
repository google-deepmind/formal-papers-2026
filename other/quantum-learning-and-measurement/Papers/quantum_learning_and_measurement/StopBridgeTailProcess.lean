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

public import Papers.quantum_learning_and_measurement.StopBridgeSignalGrowth

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

variable {E F W B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Fintype B]

/-- `shifted` is given by `x ≠ 0 → ∀ i, ∃ c : ℂ, y i = z i + c • x`. -/
def shifted (x : E) (y z : Fin p → E) : Prop :=
  x ≠ 0 → ∀ i, ∃ c : ℂ, y i = z i + c • x

theorem clean_shift (x : E) (y : Fin p → E) : shifted x y (fun i => clean x (y i)) := by
  intro hx i
  refine ⟨⟪x,y i⟫_ℂ / ((‖x‖^2:ℝ):ℂ),?_⟩
  simp only [clean_formula hx,sub_add_cancel]

theorem call_shift (V : E →ₗᵢ[ℂ] Probe p W) (x : E) (y : Fin p → E) :
    shifted (V x) (callTangent V x y) (incoming V x y) := by
  intro hx i
  obtain ⟨c,hc⟩ := clean_shift x y (fun he => hx (he ▸ map_zero V)) i
  refine ⟨c,?_⟩
  rw [callTangent,hc,map_add,map_smul,incoming]
  abel

omit [FiniteDimensional ℂ F] in
theorem shifted.same {x : E} {y z : Fin p → E} (hs : shifted x y z)
    (A : E →L[ℂ] F) (v : Space p) :
    retained (A x) (fun i => A (y i)) v = clean (A x) (A (columns z v)) := by
  have he (i : Fin p) : clean (A x) (A (y i)) = clean (A x) (A (z i)) := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨c,hc⟩ := hs hx i
    rw [hc,map_add,map_smul,map_add,map_smul,clean_self,smul_zero,add_zero]
  simp only [retained,he]
  rw [columns_map _ _ (clean (A x))]
  simp only [columns_apply,map_sum,map_smul]

/-- `outcomes` is given by `fun i => ∑ b, scales (A.op b x) (fun t => A.op b (y t)) i`. -/
def outcomes (A : Instrument E F B) (x : E) (y : Fin p → E) : Profile p :=
  fun i => ∑ b, scales (A.op b x) (fun t => A.op b (y t)) i

theorem processed_tail (A : Instrument E F B) {x : E} {y z : Fin p → E}
    (hs : shifted x y z) (b : Frame p) (j : ℕ) :
    tail (outcomes A x y) j ≤ ∑ i ∈ slice p j, ‖columns z (b i)‖^2 := by
  let T := fun h => retained (A.op h x) (fun t => A.op h (y t))
  change tail (fun i => ∑ h, spectrum (T h) i) j ≤ _
  rw [tail_sum (fun h => spectrum (T h))]
  refine (sum_le_sum (fun h _ => frame_tail (T h) b j)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← A.complete (columns z (b i))]
  refine sum_le_sum fun h _ => ?_
  unfold T
  rw [hs.same]
  exact clean_short _ _

theorem free_tail [FiniteDimensional ℂ E] (A : Instrument E F B) (x : E) (y : Fin p → E) :
    TailLE (outcomes A x y) (scales x y) := by
  intro j
  rw [scales,spectral_tail]
  exact processed_tail A (clean_shift x y) _ j

theorem query_tail [FiniteDimensional ℂ E] (V : E →ₗᵢ[ℂ] Probe p W)
    (A : Instrument (Probe p W) F B) (x : E) (y : Fin p → E) :
    TailLE (outcomes A (V x) (callTangent V x y)) (trial x y) := by
  intro j
  refine (processed_tail A (call_shift V x y) (frame (retained x y)) j).trans ?_
  exact sum_le_sum fun i _ => incoming_value V x y i

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
