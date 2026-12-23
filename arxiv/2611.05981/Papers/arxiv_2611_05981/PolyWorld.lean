module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PolyMachine

/-!
# Uniform polynomial bounds over families of inputs
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

/-- A family of test inputs with a size scale. The index may also carry ghost
information, such as a mathematical interpretation of a machine register. -/
structure World where
  /-- Instances, including any proof-only information. -/
  pt : Type
  /-- Data visible to the program. -/
  input : pt → Word
  /-- Common size parameter for all subcomputations on one instance. -/
  scale : pt → ℕ
  /-- A read-only table available throughout a run. -/
  port : pt → Port
  /-- Lets us absorb constant factors by changing an absolute exponent. -/
  two : ∀ i, 2 ≤ scale i
  /-- The input can be copied at polynomial cost. -/
  bounded : ∃ d : ℕ, ∀ i, (input i).size ≤ scale i ^ d

instance : CoeSort World Type := ⟨World.pt⟩

variable {Γ Δ : World}

/-- The exponent is chosen before the input, including its width and all loop limits. -/
@[expose] def Small (Γ : World) (x : Γ → ℕ) : Prop :=
  ∃ d : ℕ, ∀ i, x i ≤ Γ.scale i ^ d

namespace Small

variable {x y : Γ → ℕ}

theorem mono (h : Small Γ x) (hxy : ∀ i, y i ≤ x i) : Small Γ y := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun i ↦ (hxy i).trans (hd i)⟩

theorem const (Γ : World) (c : ℕ) : Small Γ (fun _ ↦ c) :=
  ⟨c, fun i ↦ (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left (Γ.two i) c)⟩

theorem env (Γ : World) : Small Γ (fun i ↦ (Γ.input i).size) := Γ.bounded

theorem scale (Γ : World) : Small Γ Γ.scale := ⟨1, fun i ↦ by rw [pow_one]⟩

theorem add (hx : Small Γ x) (hy : Small Γ y) : Small Γ (fun i ↦ x i + y i) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨max a b + 1, fun i ↦ ?_⟩
  have hn : 0 < Γ.scale i := lt_of_lt_of_le (by decide : 0 < 2) (Γ.two i)
  rw [pow_succ]
  calc
    _ ≤ Γ.scale i ^ max a b + Γ.scale i ^ max a b := Nat.add_le_add
      ((ha i).trans (Nat.pow_le_pow_right hn (le_max_left ..)))
      ((hb i).trans (Nat.pow_le_pow_right hn (le_max_right ..)))
    _ ≤ _ := by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (Γ.two i)

theorem mul (hx : Small Γ x) (hy : Small Γ y) : Small Γ (fun i ↦ x i * y i) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, fun i ↦ by rw [pow_add]; exact Nat.mul_le_mul (ha i) (hb i)⟩

theorem pow (hx : Small Γ x) (k : ℕ) : Small Γ (fun i ↦ x i ^ k) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨a * k, fun i ↦ by rw [pow_mul]; exact Nat.pow_le_pow_left (ha i) k⟩

theorem pow_scale (Γ : World) (k : ℕ) : Small Γ (fun i ↦ Γ.scale i ^ k) :=
  (scale Γ).pow k

theorem pull (hx : Small Γ x) (ρ : Δ → Γ) (h : ∀ i, Γ.scale (ρ i) = Δ.scale i) :
    Small Δ (fun i ↦ x (ρ i)) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, fun i ↦ by rw [← h]; exact ha _⟩

end Small

/-- One finite program evaluates to the indicated family in polynomial time. -/
@[expose] def Builds (Γ : World) (x : Γ → Word) : Prop :=
  ∃ p : Program, (∀ i, (p.runWith (Γ.port i) (Γ.input i)).value = x i) ∧
    Small Γ (fun i ↦ (p.runWith (Γ.port i) (Γ.input i)).ticks)

theorem Builds.size {x : Γ → Word} (h : Builds Γ x) : Small Γ (fun i ↦ (x i).size) := by
  obtain ⟨p, hp, ht⟩ := h
  exact ht.mono fun i ↦ by rw [← hp]; exact Program.size_le _ _ _

/-- Restriction or extension of registers. Only a polynomial-time calculation
may recover the outer input from an inner input. -/
structure Access (Δ Γ : World) where
  /-- Projection of test instances. -/
  proj : Δ → Γ
  /-- Keep the same size parameter in every new context. -/
  same : ∀ i, Γ.scale (proj i) = Δ.scale i
  /-- Executable access to the outer registers. -/
  read : Builds Δ (fun i ↦ Γ.input (proj i))
  /-- Access does not alter the attached records. -/
  records : ∀ i, Γ.port (proj i) = Δ.port i

instance : CoeFun (Access Δ Γ) (fun _ ↦ Δ → Γ) := ⟨Access.proj⟩

theorem Small.along {x : Γ → ℕ} (hx : Small Γ x) (ρ : Access Δ Γ) :
    Small Δ (fun i ↦ x (ρ i)) :=
  hx.pull ρ ρ.same

end

end

end Papers.arxiv_2611_05981.Time
