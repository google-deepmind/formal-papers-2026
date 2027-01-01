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

public import Papers.quantum_learning_and_measurement.ResetBridgeGain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Preserving a common duration law while reading at a threshold

After the selected call the same normalized overlap is maintained on
every remaining branch. The threshold need not be a permitted ending.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Menu
variable {m : Menu} {q k : Fin m.L → ℝ}


/-- `Supports` is given by `∃ p : m.Path, ∀ i, (p.stop i).a = q i ∧ (p.stop i).b = q i ∧ (p.stop
i).c ≤ q i * k i`. -/
def Supports (m : Menu) (q k : Fin m.L → ℝ) : Prop :=
  ∃ p : m.Path, ∀ i, (p.stop i).a = q i ∧ (p.stop i).b = q i ∧
    (p.stop i).c ≤ q i * k i

theorem Law.round (h : m.Law q) {u : Fin (m.L + 1) → ℝ}
    (h₀ : u 0 = 1) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) (tailMass q i))
    (hk : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ i, (Gram.common (hu i.castSucc).1 (hu i.castSucc).2).cut (m.γ i) ≤
      q i * k i + u i.succ) : m.Supports q k := by
  let X := fun i => Gram.common (hu i).1 (hu i).2
  let Y := fun i => Gram.common (mul_nonneg (h.1 i) (hk i).1)
    (mul_le_of_le_one_right (h.1 i) (hk i).2)
  have hb : Bounds m.γ m.allowed X Y :=
    ⟨Gram.ext h.unit h.unit h₀,Gram.zero_of_diag (tailMass_last _) (tailMass_last _),
      tail_next q,tail_next q,hs,fun i hi =>
        Gram.zero_of_diag (h.2.2 i hi) (h.2.2 i hi)⟩
  obtain ⟨p,_,hp⟩ := hb.round
  exact ⟨p,fun i => ⟨(hp i).left,(hp i).right,(hp i).cross⟩⟩

/-- `later` is given by `if i < t then x else y`. -/
def later {L : ℕ} (t : Fin L) (x y : ℝ) (i : Fin L) := if i < t then x else y

/-- `Progress` is given by `∀ (hl : 0 ≤ tailMass q i.castSucc - u i.castSucc) (hr : tailMass q
i.castSucc - u i.castSucc ≤ tailMass q i.castSucc), (Gram.common hl hr).cut (m.γ i) ≤ tailMass q
i.castSucc - u i.succ`. -/
def Progress (m : Menu) (q : Fin m.L → ℝ) (u : Fin (m.L + 1) → ℝ) (i : Fin m.L) : Prop :=
  ∀ (hl : 0 ≤ tailMass q i.castSucc - u i.castSucc)
    (hr : tailMass q i.castSucc - u i.castSucc ≤ tailMass q i.castSucc),
    (Gram.common hl hr).cut (m.γ i) ≤ tailMass q i.castSucc - u i.succ

theorem Law.threshold (h : m.Law q) {t : Fin m.L} {K : ℝ} {u : Fin (m.L + 1) → ℝ}
    (h₀ : u 0 = 0) (hu : ∀ i ≤ t.castSucc, u i ∈ Set.Icc (0 : ℝ) (tailMass q i))
    (hs : ∀ i ≤ t, m.Progress q u i)
    (hk : K ∈ Set.Icc (0 : ℝ) 1) (ht : tailMass q t.castSucc * (1 - K) ≤ u t.succ) :
    m.Supports q (later t 1 K) := by
  let f := fun i => if i ≤ t.castSucc then tailMass q i - u i else tailMass q i * K
  have hf (i) : f i ∈ Set.Icc (0:ℝ) (tailMass q i) := by
    unfold f
    split
    case isTrue hi => exact ⟨sub_nonneg.mpr (hu _ hi).2,sub_le_self _ (hu _ hi).1⟩
    case isFalse => exact ⟨mul_nonneg (h.tail _) hk.1,mul_le_of_le_one_right (h.tail _) hk.2⟩
  have hinit : f 0 = 1 := by rw [show f 0 = _ from ite_eq_left (Fin.zero_le _),h₀,h.unit,sub_zero]
  refine h.round hinit hf (fun i => ?_) ?_
  · unfold later
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · exact hk
  intro i
  by_cases hi : i ≤ t
  · have he : f i.castSucc = tailMass q i.castSucc - u i.castSucc :=
      ite_eq_left (Fin.castSucc_le_castSucc_iff.mpr hi)
    have ha : 0 ≤ tailMass q i.castSucc - u i.castSucc := (hf i.castSucc).1.trans_eq he
    have hb : tailMass q i.castSucc - u i.castSucc ≤ tailMass q i.castSucc :=
      he.symm.trans_le (hf i.castSucc).2
    have hG : Gram.common (hf i.castSucc).1 (hf i.castSucc).2 = Gram.common ha hb :=
      Gram.ext rfl rfl he
    rw [hG]
    refine (hs i hi ha hb).trans ?_
    rcases hi.eq_or_lt with hj|hj
    · subst i
      rw [later,ite_eq_right (lt_irrefl _),show f t.succ = _ from
        ite_eq_right Fin.castSucc_lt_succ.not_ge,← add_mul,← tail_next]
      linarith
    · rw [later,ite_eq_left hj,show f i.succ = _ from ite_eq_left
        (Fin.succ_le_castSucc_iff.mpr hj),tail_next,mul_one]
      linarith
  refine (Gram.cut_le _ _).trans ?_
  change f i.castSucc ≤ _
  simp only [f,later,Fin.castSucc_le_castSucc_iff,Fin.succ_le_castSucc_iff,
    ite_eq_right hi,ite_eq_right (not_lt.mpr (le_of_not_ge hi))]
  rw [← add_mul,← tail_next]

end Menu
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
