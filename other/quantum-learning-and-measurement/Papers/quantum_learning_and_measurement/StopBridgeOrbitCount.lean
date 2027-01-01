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

public import Papers.quantum_learning_and_measurement.StopBridgeSelect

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

variable {τ : ι → ι}

/-- Abbreviation for `{i // Fintype.equivFin ι i < Fintype.equivFin ι (τ i)}`. -/
abbrev Lead (τ : ι → ι) := {i // Fintype.equivFin ι i < Fintype.equivFin ι (τ i)}
/-- Abbreviation for `{i // τ i = i}`. -/
abbrev Self (τ : ι → ι) := {i // τ i = i}

theorem orbit_count (hτ : Function.Involutive τ) :
    2 * Fintype.card (Lead τ) + Fintype.card (Self τ) = Fintype.card ι := by
  let e := Fintype.equivFin ι
  let f := fun i => if e i < e (τ i) then 1 else 0
  let g := fun i => if τ i = i then 1 else 0
  have ht (i : ι) : f i + f (τ i) + g i = 1 := by
    simp only [f,g,hτ i]
    by_cases h : τ i = i
    · simp [h]
    have hne := e.injective.ne h
    split_ifs <;> omega
  have hs := Finset.sum_congr (s₁:=univ) rfl (fun i _ => ht i)
  have he : ∑ i, f (τ i) = ∑ i, f i := Equiv.sum_comp (hτ.toPerm τ) f
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,he,sum_const,card_univ,
    smul_eq_mul,mul_one] at hs
  rw [two_mul,Fintype.card_subtype,Fintype.card_subtype,Finset.card_filter,
    Finset.card_filter]
  exact hs

theorem pick_exists (hτ : Function.Involutive τ) (hp : p ≤ Fintype.card (Lead τ))
    (hf : s ≤ Fintype.card (Self τ)) : Nonempty (Pick τ (Fin p) (Fin s)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin p) (β:=Lead τ)
    (by rw [Fintype.card_fin]; exact hp)
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin s) (β:=Self τ)
    (by rw [Fintype.card_fin]; exact hf)
  refine ⟨⟨e.trans (Function.Embedding.subtype _),d.trans (Function.Embedding.subtype _),
    ?_,fun j => (d j).property⟩⟩
  intro i j
  change (e i).val ≠ τ (e j).val
  intro he
  have h := (e i).property
  rw [he,hτ] at h
  exact lt_asymm h (e j).property

theorem Orbit.choose {W : ι → Mat n} (hw : Orbit W τ) (t : ℕ) :
    ∃ p s, Nonempty (Pick τ (Fin p) (Fin s)) ∧
      p*2+s = min (2*(t/2)) (Fintype.card ι) := by
  have he := orbit_count hw.involution
  let p := min (t/2) (Fintype.card (Lead τ))
  let s := min (2*(t/2)-2*p) (Fintype.card (Self τ))
  refine ⟨p,s,pick_exists hw.involution (min_le_right _ _) (min_le_right _ _),?_⟩
  dsimp only [p,s]
  omega

theorem Orbit.collect {W : ι → Mat n} (hw : Orbit W τ) (t : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (H : κ → Mat n),
      OffDiagonal H ∧ Fintype.card κ = min (2*(t/2)) (Fintype.card ι) := by
  obtain ⟨p,s,⟨P⟩,he⟩ := hw.choose t
  exact ⟨_,_,_,_,P.valid hw,by simpa using he⟩

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
