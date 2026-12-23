/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "An answer regarding the
   sum of inverses of subgroup orders in finite groups", arXiv:2612.17519 (v1),
   https://arxiv.org/abs/2612.17519.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-!
# Definitions

The objects of the paper (introduction):

* `invOrderSum G` is the paper's `f(G) = ∑_{H ≤ G} 1/|H|`;
* `IsZMGroup G`: `G` is a ZM-group, i.e. a finite group all of whose Sylow subgroups are cyclic;
* `ZM m n r` is the group given by the presentation
  `ZM(m, n, r) = ⟨a, b | a^m = b^n = 1, b⁻¹ a b = a^r⟩`;
* `IsZMTriple m n r` records the paper's conditions on the parameters:
  `gcd(m, n) = gcd(m, r - 1) = 1` and `r^n ≡ 1 (mod m)`;
* `cor2Expr m d t` is the closed expression for `f(ZM(m, d^t, r))` in Corollary 2.
-/

public section

namespace Papers.arxiv_2612_17519

/-- The paper's `f(G) = ∑_{H ≤ G} 1/|H|`: the sum of the inverses of the orders of all subgroups
of `G`. The paper only considers finite groups; all results below assume `[Finite G]` (for an
infinite group the `finsum` would be `0` by convention). -/
@[expose] noncomputable def invOrderSum (G : Type*) [Group G] : ℝ :=
  ∑ᶠ H : Subgroup G, 1 / (Nat.card H : ℝ)

/-- A ZM-group is a finite group all of whose Sylow subgroups are cyclic (Mathlib's `IsZGroup`
is exactly "every Sylow subgroup is cyclic"). -/
structure IsZMGroup (G : Type*) [Group G] : Prop where
  finite : Finite G
  isZGroup : IsZGroup G

/-- The two generators `a` and `b` of the presentation of `ZM(m, n, r)`. -/
inductive ZMGen : Type
  | a
  | b
  deriving DecidableEq

/-- The relators `a^m`, `b^n` and `b⁻¹ a b (a^r)⁻¹` of `ZM(m, n, r)`. -/
@[expose] def zmRels (m n r : ℕ) : Set (FreeGroup ZMGen) :=
  {FreeGroup.of .a ^ m, FreeGroup.of .b ^ n,
    (FreeGroup.of .b)⁻¹ * FreeGroup.of .a * FreeGroup.of .b * (FreeGroup.of .a ^ r)⁻¹}

/-- The group `ZM(m, n, r) = ⟨a, b | a^m = b^n = 1, b⁻¹ a b = a^r⟩`. -/
abbrev ZM (m n r : ℕ) : Type := PresentedGroup (zmRels m n r)

/-- The paper's standing conditions on the parameters of `ZM(m, n, r)`:
`m, n ≥ 1`, `gcd(m, n) = gcd(m, r - 1) = 1` and `r^n ≡ 1 (mod m)`. The parameter `r` is a natural
number; `r - 1` is computed in `ℤ`. -/
structure IsZMTriple (m n r : ℕ) : Prop where
  m_pos : 0 < m
  n_pos : 0 < n
  coprime_m_n : Nat.Coprime m n
  coprime_m_r_sub_one : Int.gcd (m : ℤ) ((r : ℤ) - 1) = 1
  pow_modEq_one : r ^ n ≡ 1 [MOD m]

/-- The right-hand side of Corollary 2:
`(1 / (m d^t)) · [(m² + 1)(d^{t+1} - 1)/(d - 1) - m(m - 1) d (d^t - 1)/(d - 1)]`, computed in `ℝ`.
It is only used with `d ≥ 2` (Corollary 2 has `d` prime), so the division by `d - 1` is genuine. -/
@[expose] noncomputable def cor2Expr (m d t : ℕ) : ℝ :=
  1 / ((m : ℝ) * (d : ℝ) ^ t) *
    (((m : ℝ) ^ 2 + 1) * ((d : ℝ) ^ (t + 1) - 1) / ((d : ℝ) - 1) -
      (m : ℝ) * ((m : ℝ) - 1) * (d : ℝ) * ((d : ℝ) ^ t - 1) / ((d : ℝ) - 1))

end Papers.arxiv_2612_17519
