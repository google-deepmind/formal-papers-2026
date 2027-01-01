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

public import Papers.quantum_learning_and_measurement.EchoMemoryBalance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The common continuation across every interior cut
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {ι : Type}

lemma Fits.input {a b d e : Type} [Fintype d] [Fintype a]
    {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ} (hf : Fits d P W) (L : Matrix a e ℂ) :
    Fits d (P * L) (fun i => W i * L) := by
  obtain ⟨C,U,T,h0,h⟩ := hf
  exact ⟨C,U*L,fun i => T i*L,by rw [← Matrix.mul_assoc,h0],
    fun i => by rw [← Matrix.mul_assoc,h]⟩

variable {n a b ω : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [Fintype ω] {budget m : ℕ} {K : Paths n a b ω m}

/-- The map after a cut depends on the refined path. It is independent of
the nominal or inserted input at the call immediately before that cut. -/
theorem Runs.cut (hk : Runs n b budget K) (Z : ι → Mat n) (j : Fin m)
    (hj : j.val + 1 < m) (h : ω) :
    ∃ (d : Type) (_ : Fintype d), Fintype.card d ≤ budget ∧
      Fits d (K (fun _ => 1) h) (fun i => K (place j (Z i)) h) := by
  induction hk with
  | finish _ => omega
  | @step a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [prepend,place_tail,place_head]
      exact ⟨d,_,hd,R h.1 (fun _ => 1) h.2,L h.1 1,fun i => L h.1 (Z i),rfl,fun _ => rfl⟩
    | succ j =>
      obtain ⟨e,he,hb,hf⟩ := ih h.1 j (Nat.lt_of_succ_lt_succ hj) h.2
      simp only [prepend,place_succ_tail,place_succ_head]
      exact ⟨e,he,hb,hf.input (L h.1 1)⟩

variable [Fintype ι] [Nonempty a] {P : Matrix b a ℂ}
  {W : ι → Matrix b a ℂ} {Z : ι → Mat n}

/-- A matching output at the nominal point and in each active direction
requires a full frame on every nonzero path of a multi-call experiment. -/
theorem Runs.memory_bound (hk : Runs n b budget K) (hm : 2 ≤ m)
    (hz : ∑ i, (Z i)ᴴ * Z i = (Fintype.card ι : ℂ) • (1 : Mat n))
    (hf : Frame P W)
    (h0 : output (K (fun _ => 1)) = outer P P)
    (hd : ∀ i, (∑ j, outputD (K (fun _ => 1)) (K (place j (Z i)))) =
      (m : ℂ) • response P (W i)) :
    Fintype.card a * (Fintype.card ι + 1) ≤ budget := by
  obtain ⟨⟨h,hn⟩,hall⟩ := branch_obstruction (Y := fun j i => K (place j (Z i))) hf
    (hk.energy hz) h0 hd
  let j : Fin m := ⟨0,by omega⟩
  obtain ⟨d,_,hb,hh⟩ := hk.cut Z j (by exact hm) h
  exact (hall h hn j d hh).trans hb


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
