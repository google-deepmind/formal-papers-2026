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

public import Papers.quantum_learning_and_measurement.ResetBridgeFixed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Multiplying independent block laws on a declared list
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open scoped Kronecker
namespace Archive

variable {n α β γ ι : Type} [Fintype n] [DecidableEq n]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ}

open Records
variable {Ω Δ Ψ : Type} [Fintype Ω] [Fintype Δ] [Fintype Ψ]
variable {L : Set (List ℕ)} {l : List ℕ}


theorem Fixed.next [Nonempty Ω] {p : Mat n → Ω → ℝ} {q : Mat n → Δ → ℝ}
    {r : Mat n → Ψ → ℝ} (hp : Block V M p) (hm : 0 < M) (hq : Fixed V l q)
    (e : Ω × Δ ≃ Ψ) (hr : ∀ X a b, r X (e (a, b)) = p X a * q X b) :
    Fixed V (M :: l) r := by
  intro α ι _ _ _ L E f h he h₁ hf
  obtain ⟨B,F,hb,hF,hs,hp'⟩ := hp.read
  let g := fun a : ι × Ω => fun y => f a.1 (e (a.2,y))
  let G := fun a : ι × Ω => E a.1 ⊗ₖ F a.2
  have hg (a : ι × Ω) : (G a).PosSemidef := (he a.1).kronecker (hF a.2)
  obtain ⟨P,hP,hP'⟩ := hq (L := {l | M :: l ∈ L}) (f := g) h hg (paired_effect h₁ hs)
    (fun a y => hf _ _)
  refine ⟨_,Plan.next (ι := Unit) (A := fun _ => (1 : Mat α)) (B := fun _ => B)
    (ℓ := fun _ => M) (P := fun _ => P) (by simp) (fun _ => hm) (fun _ => hb)
    (fun _ => hP),?_⟩
  intro X hx Z hz
  rw [Fintype.sum_unique,branch,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
    hP' X hx _ (hz.kronecker (output_psd B hx.1)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [avg,← e.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show G (i,j) = E i ⊗ₖ F j from rfl,paired_reading (he i) hz,← hp' X hx j]
  simp only [hr,g,avg,Finset.mul_sum,mul_assoc]

theorem Fixed.control {W : ℕ → Mat n} (hw : ∀ i ∈ l, cross V (W i))
    (hl : ∀ i ∈ l, 0 < i) {u : Fin l.length → ℂ} (hu : ∀ i, u i * conj (u i) = 1) :
    Fixed V l (bitLaw W l u) := by
  induction l with
  | nil =>
    let _ : Unique (Fin ([] : List ℕ).length → Bool) :=
      ⟨⟨fun i => Fin.elim0 i⟩,fun _ => funext fun i => Fin.elim0 i⟩
    apply Fixed.start
    intro X y
    simp [bitLaw,bitRecord,independentLaw]
  | cons M l ih =>
    have ht : Fixed V l (bitLaw W l (fun i => u i.succ)) := ih (fun i h =>
        hw i (List.mem_cons_of_mem M h))
      (fun i h => hl i (List.mem_cons_of_mem M h)) (u := fun i => u i.succ)
      (fun i => hu i.succ)
    apply Fixed.next (Block.control (hw M (by simp)) (hu 0) M)
      (hl M (by simp)) ht (Fin.consEquiv (fun _ => Bool))
    intro X a b
    refine (Fin.prod_univ_succ (n := l.length) (fun i =>
      bit (bitChances W (M :: l) u X i) ((Fin.consEquiv (fun _ => Bool)) (a,b) i))).trans ?_
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rfl

theorem Fixed.reports [Nonempty Ω] {H : Ω → Mat n} (hH : ∀ i, (H i).PosSemidef)
    (hT : tester V (∑ i, H i)) (hl : ∀ i ∈ l, 0 < i) :
    Fixed V l (repetitions l.sum H) := by
  induction l with
  | nil =>
    let _ : Unique (Fin ([] : List ℕ).sum → Ω) :=
      ⟨⟨fun i => Fin.elim0 i⟩,fun _ => funext fun i => Fin.elim0 i⟩
    apply Fixed.start
    intro X y
    rw [repetitions,independentLaw]
    apply Finset.prod_eq_one
    intro i _
    exact Fin.elim0 i
  | cons M l ih =>
    have ht : Fixed V l (repetitions l.sum H) := ih (fun i h => hl i (List.mem_cons_of_mem M h))
    rw [List.sum_cons]
    apply Fixed.next (Block.reports hH hT M) (hl M (by simp)) ht (Fin.appendEquiv M l.sum)
    intro X a b
    rw [repetitions,independentLaw,Fin.prod_univ_add]
    simp only [Fin.appendEquiv_apply,Fin.append_left,Fin.append_right]
    rfl

end Archive
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
