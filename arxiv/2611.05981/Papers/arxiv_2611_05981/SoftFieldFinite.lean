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

public import Papers.arxiv_2611_05981.SoftFieldCentral

/-!
# The finite-width soft-field recursion of Algorithm 1
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- Parameters of a planted tree with d children per clause. The forcing
mean is λ₊ in the paper, T is the half-log-odds window radius. -/
structure Params where
  /-- Number of child variables per clause. -/
  d : ℕ
  /-- Poisson intensity of each allowed sign pattern. -/
  rate : ℝ
  /-- Half-width of the retained field interval. -/
  T : ℝ
  degree : 0 < d
  pos : 0 < rate

/-- Scale for the unfrozen probability. -/
@[expose] def Params.S (P : Params) := P.d * P.rate

/-- Finite-width prefactor of the weighted update. -/
@[expose] def Params.beta (P : Params) := P.S * exp (-P.rate)

/-- The parameter matching the prefactor in the limiting recursion. -/
@[expose] def Params.gamma (P : Params) := P.rate - log P.S

/-- Probability that all other children of a clause are frozen. -/
@[expose] def Params.siblings (P : Params) (L : Law) :=
  (1 - L.u / P.S) ^ (P.d - 1)

/-- Parent law before the marginal-window test. -/
@[expose] def Params.raw (P : Params) (L : Law) :=
  update P.beta (L.scale (P.siblings L))

/-- Parent law after both reveal tests. -/
@[expose] def Params.step (P : Params) (L : Law) := (P.raw L).clip P.T

/-- Unthinned iterates. The separate retention coin is used only on
the last input to the root. -/
@[expose] def Params.path (P : Params) : ℕ → Law
  | 0 => frozen
  | r + 1 => P.step (P.path r)

/-- The analytic invariants required for a finite-width child law. -/
structure Valid (P : Params) (L : Law) : Prop where
  reg : Regular L
  window : Window L P.T
  prob : L.u ≤ P.S

variable {P : Params} {L : Law} {x : ℝ}

theorem Params.S_pos (P : Params) : 0 < P.S :=
  mul_pos (Nat.cast_pos.mpr P.degree) P.pos

theorem Params.beta_pos (P : Params) : 0 < P.beta := mul_pos P.S_pos (exp_pos _)

theorem Params.beta_eq (P : Params) : P.beta = exp (-P.gamma) := by
  rw [beta, gamma, neg_sub, sub_eq_add_neg, exp_add, exp_log P.S_pos]

theorem Valid.scale (h : Valid P L) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Valid P (L.scale x) := by
  refine ⟨h.reg.scale hx.1, h.window.scale x, ?_⟩
  rw [Law.scale_u]
  exact (mul_le_of_le_one_left h.reg.u_nonneg hx.2).trans h.prob

theorem Valid.unit (h : Valid P L) : L.u / P.S ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg h.reg.u_nonneg P.S_pos.le, (div_le_one P.S_pos).mpr h.prob⟩

theorem Valid.siblings (h : Valid P L) : P.siblings L ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg (sub_nonneg.mpr h.unit.2) _, pow_le_one₀ (sub_nonneg.mpr h.unit.2)
    (sub_le_self _ h.unit.1)⟩

theorem Valid.raw (h : Valid P L) : Regular (P.raw L) :=
  update_regular (h.scale h.siblings).reg P.beta_pos.le

theorem Valid.raw_total (h : Valid P L) :
    (P.raw L).total = P.beta * exp (P.siblings L * L.h) := by
  rw [Params.raw, update_mass (h.scale h.siblings).reg, Law.scale_h]

theorem Valid.raw_u (h : Valid P L) :
    (P.raw L).u = P.beta * exp (P.siblings L * L.u) := by
  rw [Params.raw, update_u (h.scale h.siblings).reg, Law.scale_u]

end

end

end Papers.arxiv_2611_05981.SoftField
