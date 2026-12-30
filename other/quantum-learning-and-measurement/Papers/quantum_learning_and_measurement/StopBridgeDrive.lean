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

public import Papers.quantum_learning_and_measurement.StopBridgeLostBranches

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
namespace Encoding
variable (c : Encoding A Y d r)

/-- `lead` is given by `((A none)ᴴ ⊗ₖ (1:Mat r)) * c.embed`. -/
def lead := ((A none)ᴴ ⊗ₖ (1:Mat r)) * c.embed
/-- `drive` is given by `roundTrip c.embed (A none) V`. -/
def drive (V : Mat n) := roundTrip c.embed (A none) V

omit [Fintype a] [DecidableEq b] [DecidableEq e] in
theorem lead_iso (hu : (A none)ᴴ * A none = 1) : c.leadᴴ*c.lead = 1 :=
  column_iso (inverse_tensor_isometry hu) c.isometry

omit [DecidableEq n] [Fintype a] [DecidableEq b] [DecidableEq e] in
theorem drive_lead (V : Mat n) :
    c.drive V = c.embedᴴ * ((V ⊗ₖ (1:Mat r))*c.lead) := by
  rw [drive,roundTrip,lead,← Matrix.mul_assoc (V ⊗ₖ _),← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

omit [Fintype a] [DecidableEq b] [DecidableEq e] in
theorem drive_nominal (hu : (A none)ᴴ * A none = 1) : c.drive (A none) = 1 := by
  rw [drive,roundTrip,mul_eq_one_comm.mp hu,Matrix.one_kronecker_one,Matrix.one_mul,
    c.isometry]

/-- `circuit` in the companion construction. -/
def circuit (o : d) (V : Mat n) (X : Mat a) : ℕ → Mat d
  | 0 => c.state * X * c.stateᴴ
  | m+1 => channelMap (rebound o c.embed)
      ((V ⊗ₖ (1:Mat r)) * (c.lead * circuit o V X m * c.leadᴴ) * (V ⊗ₖ (1:Mat r))ᴴ)

omit [DecidableEq b] [DecidableEq e] in
theorem circuit_transfer (hu : (A none)ᴴ * A none = 1) (o : d) (m : ℕ) :
    ∃ (w : Type) (_ : Fintype w) (B : w → Matrix d (Slots m n × a) ℂ) (i : w),
      Normal B ∧ (∀ V X, wires B V X = c.circuit o V X m) ∧
      ∀ V, channelOutput (B i) V = c.drive V ^ m * c.state := by
  induction m with
  | zero =>
    refine ⟨Unit,inferInstance,_,(),Normal.origin n c.launch,fun V X => ?_,fun V => ?_⟩
    · exact wires_origin _ _ _
    rw [origin_output,pow_zero,Matrix.one_mul]
  | succ m ih =>
    obtain ⟨w,hw,B,i,hb,hm,hi⟩ := ih
    have hh := ((hb.through (c.lead_iso hu)).query).split (rebound_complete o c.isometry)
    refine ⟨_,_,_,(i,none),hh,fun V X => ?_,fun V => ?_⟩
    · rw [wires_split (B:=fun i => addSlot (c.lead * B i)) (rebound o c.embed),
        wires_query (B:=fun i => c.lead * B i),wires_through (B:=B),hm,circuit]
    rw [pow_succ']
    simp only [output_post,rebound,output_query,hi,c.drive_lead,
      Matrix.mul_assoc]

end Encoding
end Phase.Operations
end

end Papers.quantum_learning_and_measurement
