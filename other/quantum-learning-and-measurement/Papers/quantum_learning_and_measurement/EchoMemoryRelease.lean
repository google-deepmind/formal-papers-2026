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

public import Papers.quantum_learning_and_measurement.EchoMemoryBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite path circuit realizing the powered target with unrestricted memory

The trial input remains in the explicitly counted register along with
the sensor and the purifying system. No parameter-dependent controls are needed.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {n a r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]

/-- `onProbe` is given by `(1 : Mat a) ⊗ₖ (Q ⊗ₖ (1 : Mat r))`. -/
def onProbe (a r : Type) [DecidableEq a] [DecidableEq r] (Q : Mat n) :
    Mat (a × n × r) := (1 : Mat a) ⊗ₖ (Q ⊗ₖ (1 : Mat r))

omit [DecidableEq n] in
lemma onProbe_attach (Q : Mat n) (C : Matrix n r ℂ) :
    onProbe a r Q * attach a C = attach a (Q * C) := by
  ext ⟨x,y,z⟩ w
  simp [Matrix.mul_apply,onProbe,attach,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul,mul_ite,Finset.mul_sum]

lemma onProbe_balance {ι : Type} [Fintype ι] {Z : ι → Mat n} {c : ℂ}
    (hz : ∑ i, (Z i)ᴴ * Z i = c • (1 : Mat n)) :
    ∑ i, (onProbe a r (Z i))ᴴ * onProbe a r (Z i) = c • (1 : Mat (a × n × r)) := by
  let U := fun i => Z i ⊗ₖ (1 : Mat r)
  have hu : ∑ i, (U i)ᴴ * U i = c • (1 : Mat (n × r)) := fresh_slot_balance hz
  have he : (∑ i, (1 : Mat a) ⊗ₖ ((U i)ᴴ * U i)) =
      (1 : Mat a) ⊗ₖ (∑ i, (U i)ᴴ * U i) := by
    ext x y
    simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]
  change (∑ i, ((1 : Mat a) ⊗ₖ U i)ᴴ * ((1 : Mat a) ⊗ₖ U i)) = _
  simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  rw [he,hu,kronecker_smul,one_kronecker_one]

variable {u : Type} [Fintype u] [DecidableEq u]

/-- `loadProbe` in A finite path circuit realizing the powered target with unrestricted memory. -/
def loadProbe (E : Matrix (a × n × r) u ℂ) : Action n u (a × n × r) Unit :=
  fun _ => {
    toFun := fun Q => onProbe a r Q * E
    map_add' := by
      intro X Y
      simp only [onProbe,add_kronecker,kronecker_add,Matrix.add_mul]
    map_smul' := by
      intro c X
      simp only [onProbe,smul_kronecker,kronecker_smul,Matrix.smul_mul,RingHom.id_apply]
  }

omit [Fintype u] in
lemma loadProbe_stage [Finite u] {E : Matrix (a × n × r) u ℂ} (he : Eᴴ * E = 1) :
    Stage (loadProbe E) := by
  let _ := Fintype.ofFinite u
  intro ι inst Z c hz
  simp only [Fintype.sum_unique]
  have h := sum_through E (fun i => onProbe a r (Z i)) (onProbe_balance hz)
  rw [he] at h
  exact h

theorem probe_paths (m : ℕ) (E : Matrix (a × n × r) u ℂ) (he : Eᴴ * E = 1) :
    ∃ (ω : Type) (_ : Fintype ω) (_ : Unique ω)
      (K : Paths n u (a × n × r) ω (m+1)),
      Runs n (a × n × r) (Fintype.card (a × n × r)) K ∧
      ∀ (V : Mat n) h, K (fun _ => V) h = onProbe a r V ^ (m+1) * E := by
  induction m generalizing u with
  | zero =>
    exact ⟨Unit,_,inferInstance,last (loadProbe E),Runs.finish (loadProbe_stage he),
      fun _ _ => by rw [pow_one]; rfl⟩
  | succ m ih =>
    obtain ⟨ω,hw,hω,K,hK,heq⟩ := ih (u := a × n × r) 1 (by simp)
    let R := fun _ : Unit => K
    let hω' : Unique (Σ _ : Unit, ω) := {
      default := ⟨(),hω.default⟩
      uniq := by rintro ⟨⟨⟩,x⟩; rw [hω.uniq x]
    }
    refine ⟨Σ _ : Unit, ω,_,hω',prepend (η := fun _ => ω) (loadProbe E) R,
      Runs.step le_rfl (loadProbe_stage he) (fun _ => hK),?_⟩
    intro V h
    rw [prepend]
    unfold R
    rw [heq,Matrix.mul_one,pow_succ _ (m+1),Matrix.mul_assoc]
    rfl

lemma onProbe_power (V : Mat n) (C : Matrix n r ℂ) (m : ℕ) :
    onProbe a r V ^ m * attach a C = target a m C V := by
  induction m with
  | zero => simp [target]
  | succ m ih =>
    rw [pow_succ',Matrix.mul_assoc,ih,target,onProbe_attach,target,pow_succ',Matrix.mul_assoc]

omit [DecidableEq r] in
/-- The target channel is itself a finite causal experiment for every positive call count. -/
theorem target_realized (a : Type) [Fintype a] [DecidableEq a]
    (C : Matrix n r ℂ) (hc : (C * Cᴴ).trace = 1) {m : ℕ} (hm : 0 < m) :
    ∃ (ω : Type) (_ : Fintype ω) (K : Paths n a (a × n × r) ω m),
      Runs n (a × n × r) (Fintype.card (a × n × r)) K ∧
      ∀ V, output (K (fun _ => V)) = outer (target a m C V) (target a m C V) := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨ω,hw,hω,K,hK,heq⟩ := probe_paths k (attach a C) (attach_isometry hc)
  refine ⟨ω,hw,K,hK,?_⟩
  intro V
  rw [output,Fintype.sum_unique,heq,onProbe_power]


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
