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

public import Papers.quantum_learning_and_measurement.StopBridgeScript

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory


theorem prepared (hp : 0 < p) (ks : List ℕ) :
    ∃ (t : ℕ) (ht : t ≤ p) (H : Type) (_ : Fintype H)
      (l : Ledger (counter p ks) H),
      Supported (counter p ks).x t ∧ Script p ks l.u (l.tangent ht) := by
  induction ks using List.reverseRecOn with
  | nil =>
    rw [counter_nil]
    let l := Ledger.initial hp
    refine ⟨0,Nat.zero_le _,Fin p,inferInstance,l,fun _ _ => rfl,?_⟩
    have he : l.tangent (Nat.zero_le p) = 0 := by
      funext h i
      simp [Ledger.tangent,signalVector,l,Ledger.initial,Counter.initial,root]
    rw [he]
    exact .start l.u l.unit
  | append_singleton ks k ih =>
    obtain ⟨t,ht,H,hH,l,hs,hu⟩ := ih
    obtain ⟨B,hB,⟨w⟩⟩ := wave_exists (counter p ks) hp k
    rw [counter_last]
    exact ⟨min p k,min_le_left _ _,Branch H B,inferInstance,l.extend w,
      (counter p ks).step_support k,l.upgrade ht w hs hu⟩

theorem closed_script {ks : List ℕ} {a : Counter p} {t : ℕ} {ht : t ≤ p}
    {H : Type} [Fintype H] (l : Ledger a H)
    (he : t = 0) (hz : a.x = 0) (h : Script p ks l.u (l.tangent ht)) :
    Script p ks l.u (fun b i => (l.u b * l.report b i) • basis (none : Direction 0)) := by
  subst t
  have hx : l.tangent ht =
      fun b i => (l.u b * l.report b i) • basis (none : Direction 0) := by
    funext b i
    simp [Ledger.tangent,signalVector,hz,root,smul_smul]
  rwa [hx] at h

theorem arrangement (hp : 0 < p) (ks : List ℕ) :
    ∃ (H : Type) (_ : Fintype H) (u : H → ℝ) (b : H → Profile p),
      Columns (precision p ks / p) u b ∧
      Script p (ks ++ [0]) u (fun h i => b h i • basis (none : Direction 0)) := by
  obtain ⟨t,ht,H,hH,l,hs,hu⟩ := prepared hp ks
  let w := Snapshot.wave (counter p ks) hp
  let v := l.extend w
  have hx := closed_script v (Nat.min_zero p) (Counter.step_reset _) (l.upgrade ht w hs hu)
  have he : ((counter p ks).step 0).paid = precision p ks := by
    rw [Counter.paid,Counter.step_reset,precision,counter_last]
    simp
  refine ⟨_,inferInstance,v.u,fun b i => v.u b * v.report b i,⟨v.nz,v.unit,?_,?_⟩,hx⟩
  · intro i
    simp only [← mul_assoc,← sq,v.center]
  intro i j
  rw [← he,← v.second]
  exact sum_congr rfl fun _ _ => by ring

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
