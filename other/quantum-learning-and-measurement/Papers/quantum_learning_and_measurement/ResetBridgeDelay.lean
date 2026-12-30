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

public import Papers.quantum_learning_and_measurement.ResetBridgeAlternatives

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Forced intervals, with and without an archive
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


/-- `Angle.ks` is given by `capped (n*γ.θ)`. -/
def Angle.ks (γ : Angle) (n : ℕ) := capped (n*γ.θ)

lemma Angle.ks_nonneg (γ : Angle) (n : ℕ) : 0 ≤ γ.ks n :=
  capped_nonneg (mul_nonneg (by positivity) γ.nonneg)

lemma Angle.ks_le (γ : Angle) (n : ℕ) : γ.ks n ≤ 1 := Real.cos_le_one _

lemma Angle.ks_one (γ : Angle) : γ.ks 1 = γ.k := by
  simp [ks,capped,min_eq_right γ.le,Angle.k]

lemma Angle.ks_zero (γ : Angle) : γ.ks 0 = 1 := by
  simp [ks,capped,min_eq_right Real.pi_div_two_pos.le]

namespace Tree
variable {n : ℕ} {γ : Angle} {t : Tree} {G : Gram}

/-- Abbreviation for `⟨n+1,fun _ => γ,{i | i = Fin.last n},⟨_,rfl⟩⟩`. -/
abbrev fixedMenu (γ : Angle) (n : ℕ) : Menu :=
  ⟨n+1,fun _ => γ,{i | i = Fin.last n},⟨_,rfl⟩⟩

/-- `delay` in forced intervals, with and without an archive. -/
def delay (γ : Angle) : ℕ → Tree → Tree
  | 0,t => t
  | n+1,t => .node (fixedMenu γ n) (fun _ => t)

/-- `series` in forced intervals, with and without an archive. -/
def series (γ : Angle) : List ℕ → Tree → Tree
  | [],t => t
  | n::l,t => delay γ n (series γ l t)

/-- `chain` is given by `series γ l done`. -/
def chain (γ : Angle) (l : List ℕ) := series γ l done

/-- `product` is given by `(l.map γ.ks).prod`. -/
def product (γ : Angle) (l : List ℕ) := (l.map γ.ks).prod

lemma fixed_factor (γ : Angle) (n : ℕ) :
    factor (fixedMenu γ n).γ (Fin.last n) = γ.ks (n+1) := by
  rw [factor,repeated_width (m := fixedMenu γ n) (γ := γ) (fun _ => rfl),Angle.ks]
  simp

lemma fixed_state (γ : Angle) (n : ℕ) :
    unbroken (fixedMenu γ n).γ (Fin.last n).succ = Gram.fresh.calls γ (n+1) := by
  refine Gram.ext (Gram.calls_left Gram.fresh γ (n+1)).symm (Gram.calls_right Gram.fresh γ
      (n+1)).symm ?_
  rw [Gram.calls_fresh]
  exact fixed_factor _ _

theorem forced_return (t : Tree) (a d : Bool) (G : Gram) (p : (fixedMenu γ n).Path) :
    after (m := fixedMenu γ n) (fun _ => t) a d G p =
      t.value a d ((G.keep a).schur (Gram.fresh.calls γ (n+1))) := by
  have h : Only p.stop (Fin.last n) := fun i hi => p.forbidden i hi
  rw [after,Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _) (fun i _ hi => by
    rw [h i hi,Gram.schur_zero,at_zero]),p.chosen h,fixed_state]

theorem delay_step (γ : Angle) (n : ℕ) (t : Tree) (a d : Bool) (G : Gram) :
    ∃ P : Fin 3 → Gram, G.Parts P ∧ (delay γ (n+1) t).value a d G =
      ∑ i, t.value a d (((P i).keep a).schur (Gram.fresh.calls γ (n+1))) := by
  obtain ⟨P,p,h,_,he⟩ := recursion (fixedMenu γ n) (fun _ => t) a d G
  exact ⟨P,h,he.trans (Finset.sum_congr rfl fun i _ => forced_return _ _ _ _ _)⟩

theorem delay_lower (γ : Angle) (n : ℕ) (t : Tree) (a d : Bool) (G : Gram) :
    t.value a d ((G.keep a).schur (Gram.fresh.calls γ (n+1))) ≤
      (delay γ (n+1) t).value a d G := by
  let m := fixedMenu γ n
  have hh : m.allowed (Fin.last n) := rfl
  rw [← forced_return t a d G (declare m.γ hh)]
  exact single (m := m) (declared_restrict m.γ hh d)

theorem delay_overlap (γ : Angle) (n : ℕ) (t : Tree) :
    (delay γ n t).overlap = γ.ks n * t.overlap := by
  cases n with
  | zero => rw [delay,Angle.ks_zero,one_mul]
  | succ n =>
    obtain ⟨i,hi,he⟩ := (overlap_node (fixedMenu γ n) (fun _ => t)).1
    have hh : i = Fin.last n := hi
    rw [delay,he,hh,fixed_factor]

lemma fixed_score (γ : Angle) (n : ℕ) (G : Gram) (k : ℝ) :
    (G.schur (Gram.fresh.calls γ n)).score k = G.score (γ.ks n * k) := by
  simp only [Gram.score,Gram.mass,Gram.schur,Gram.calls_left,Gram.calls_right,
    Gram.calls_fresh,Angle.ks]
  simp only [Gram.fresh]
  ring_nf

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
