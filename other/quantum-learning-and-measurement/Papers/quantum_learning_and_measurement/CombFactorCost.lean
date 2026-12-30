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

public import Papers.quantum_learning_and_measurement.CombFactorTesters
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cost chain rule for arbitrary coherent feedback

We differentiate the actual interleaved joint amplitude in the complex
disk coordinate. In the overlap with its reference value, the effect of
every later isometry cancels. This proves the chain rule starting from
the one-gate derivative cost in the paper.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter
open scoped Matrix Topology

section Derivative

variable {A B D E G I R : Type}

/-- Entrywise complex derivative at the reference. -/
def slope (M : ℂ → Matrix I R ℂ) : Matrix I R ℂ :=
  of fun i r => deriv (fun z => M z i r) 1

/-- `HasSlope` is given by `∀ i r, HasDerivAt (fun z => M z i r) (X i r) 1`. -/
def HasSlope (M : ℂ → Matrix I R ℂ) (X : Matrix I R ℂ) : Prop :=
  ∀ i r, HasDerivAt (fun z => M z i r) (X i r) 1

theorem HasSlope.eq {M : ℂ → Matrix I R ℂ} {X : Matrix I R ℂ} (h : HasSlope M X) :
    slope M = X := by
  ext i r
  exact (h i r).deriv

theorem HasSlope.congr {M N : ℂ → Matrix I R ℂ} {X : Matrix I R ℂ}
    (h : HasSlope M X) (he : N =ᶠ[𝓝 1] M) : HasSlope N X := by
  intro i r
  apply (h i r).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  simp only [hz]

theorem slope_const (X : Matrix I R ℂ) : HasSlope (fun _ => X) 0 :=
  fun _ _ => hasDerivAt_const _ _

theorem HasSlope.mul [Fintype R] {M : ℂ → Matrix I R ℂ} {N : ℂ → Matrix R D ℂ}
    {X : Matrix I R ℂ} {Y : Matrix R D ℂ} (hm : HasSlope M X) (hn : HasSlope N Y) :
    HasSlope (fun z => M z * N z) (X * N 1 + M 1 * Y) := by
  intro i d
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun r _ => (hm i r).fun_mul (hn r d))

theorem HasSlope.left [Fintype R] (C : Matrix I R ℂ) {N : ℂ → Matrix R D ℂ}
    {Y : Matrix R D ℂ} (hn : HasSlope N Y) : HasSlope (fun z => C * N z) (C * Y) := by
  simpa only [Matrix.zero_mul, zero_add] using (slope_const C).mul hn

theorem HasSlope.incoming [Fintype G] (T : Matrix (A × E) G ℂ)
    {ψ : ℂ → Matrix G R ℂ} {X : Matrix G R ℂ} (h : HasSlope ψ X) :
    HasSlope (fun z => CombFactor.incoming T (ψ z)) (CombFactor.incoming T X) :=
  fun i e => (h.left T) (i.1, e) i.2

/-- One product rule, with the previous tangent propagated through the
reference gate and the new gate's tangent applied to the reference input. -/
theorem interact_chain [Fintype A] [DecidableEq A] [Fintype B] [Fintype D]
    [Fintype G] [DecidableEq G] [Fintype R] [DecidableEq R] [Fintype E]
    (T : Matrix (A × E) G ℂ) (ht : Isometric T)
    (U : ℂ → Matrix (B × D) (A × R) ℂ) (hu : Isometric (U 1))
    (du : HasSlope U (slope U)) (ψ : ℂ → Matrix G R ℂ) (dψ : HasSlope ψ (slope ψ)) :
    let out := fun z => interact (U z) T (ψ z)
    HasSlope out (slope out) ∧
    overlap (out 1) (slope out) = overlap (ψ 1) (slope ψ) +
      overlap (incoming T (ψ 1)) ((U 1)ᴴ * slope U * incoming T (ψ 1)) := by
  have hprod := du.mul (dψ.incoming T)
  have hout : HasSlope (fun z => interact (U z) T (ψ z))
      (ungroup (slope U * incoming T (ψ 1) + U 1 * incoming T (slope ψ))ᵀ) :=
    fun i d => hprod (i.1, d) i.2
  dsimp only
  rw [hout.eq]
  refine ⟨hout, ?_⟩
  rw [interact, overlap_ungroup, overlap_transpose, overlap_add, overlap_iso _ hu,
    overlap_incoming _ ht, add_comm]
  congr 1
  rw [overlap, overlap, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc (U 1)ᴴ]

/-- The one-gate cost from the paper, tensored with the identity on the
tester register. Its column index labels that retained register. -/
def gateCost [Fintype I] [Fintype R] [Fintype E] (κ : ℝ) (U : ℂ → Matrix I R ℂ)
    (ξ : Matrix R E ℂ) : ℝ :=
  2 * κ * (overlap ξ ((U 1)ᴴ * slope U * ξ)).re

theorem slope_value (Q : Matrix I R (Polynomial ℂ)) :
    HasSlope (value Q) (slope (value Q)) :=
  fun i r => (eval_analytic (Q i r) 1).differentiableAt.hasDerivAt

end Derivative

variable {P : List Port} {G : Register}

/-- Add the local gate costs on the actual reference inputs. -/
def Tester.cost (κ : ℝ) : {P : List Port} → {G : Register} →
    Tester P G → Circuit P → ℝ
  | _, _, .start, .start => 0
  | _, _, .add _ _ old T _, .add _ pre U =>
      old.cost κ pre + gateCost κ U (incoming T (old.run pre 1))

theorem Tester.chain (t : Tester P G) (c : Circuit P) (h : c.Inner) (κ : ℝ) :
    HasSlope (t.run c) (slope (t.run c)) ∧
    t.cost κ c = 2 * κ * (overlap (t.run c 1) (slope (t.run c))).re := by
  induction t with
  | start =>
    cases c
    rw [run, cost, (slope_const _).eq]
    refine ⟨slope_const _, ?_⟩
    simp [overlap]
  | add p E old T ht ih =>
    cases c with
    | add _ pre U =>
      rw [Circuit.Inner] at h
      obtain ⟨hold, hr, hi⟩ := h
      have du : HasSlope U (slope U) :=
        fun i j => ((hr i j).analytic (z := 1) (by simp)).differentiableAt.hasDerivAt
      obtain ⟨hpre, hcost⟩ := ih pre hold
      obtain ⟨hout, hover⟩ :=
        interact_chain T ht U (hi 1 (by simp)) du (old.run pre) hpre
      rw [run, cost, hcost, hover, Complex.add_re, mul_add]
      exact ⟨hout, rfl⟩

/-- For every purified tester, the sum of the turn costs equals a single
derivative pairing with the final outer factor and its reference. -/
theorem Factors.cost_eq {J : Response P} (f : Factors J) (h : J.Causal)
    (t : Tester P G) (κ : ℝ) :
    t.cost κ f.synthesize =
      2 * κ * (trace (t.F * slope (value f.top) * (value f.top 1)ᴴ)).re := by
  have he : t.run f.synthesize =ᶠ[𝓝 1] (fun z => t.wires * value f.top z) := by
    filter_upwards [f.amplitude_near (z := 1) (by simp)] with z hz
    rw [t.run_eq, hz]
  have hs := ((slope_value f.top).left t.wires).congr he
  rw [(t.chain _ (f.inner h) κ).2, hs.eq, he.eq_of_nhds, overlap_test, Tester.F]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
