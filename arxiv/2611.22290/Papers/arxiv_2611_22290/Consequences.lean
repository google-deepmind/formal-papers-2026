/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2611_22290.MaurerReduction

/-!
# Conditional Consequences of the Advice-Assisted DH-to-DLP Reduction

Formalization of the conditional consequences from Sections 4–6 of Yuwen Zhou,
*A Little Advice Suffices: Diffie-Hellman Is as Hard as Discrete Logarithm*
(`arXiv:2611.22290v1`, CC-BY-4.0):
- `prop_goodcurve_of_smooth`: existence of a smooth genus-2 curve yields `thm_main`.
- `lem_density_of_smooth`: positive-density smooth set yields a smooth witness.
- `cor_imperfect`: failure-probability amplification `(1 - p)^k ≤ (1/3)^k` and
  expected trials `1 / p ≤ 3 / 2` for `p ≥ 2/3`.
- `thm_char_crt`: Pohlig-Hellman CRT reduction for general group order `N`, plus
  `prime_sq_dvd_le_sqrt` for `q^2 ∣ N`.
- `cor_bbf`: combining `BlackBoxField` extraction with `thm_main`.

Note: `thm:qrh` (`[OAI26]`, zero-free strip `Re s > 7/8`) is an unrefereed 2026
preprint and `thm:smooth` / `thm:lpp` are external analytic/algebraic-geometry inputs;
they are therefore represented as explicit `: Prop` hypotheses here.
-/

namespace Papers.arxiv_2611_22290

public section

/-- Abstract smooth-curve existence hypothesis (capturing the output of
`prop:goodcurve` conditional on `thm:smooth` / `thm:qrh` / `thm:lpp`). -/
def HasSmoothGenus2Curve.{u} (p y : ℕ) [Fact p.Prime] : Prop :=
  ∃ σ : Genus2CurveData.{u} p, IsYSmooth y σ.totalOrder

/-- Conditional form of `prop:goodcurve`: any `y`-smooth genus-2 curve over `𝔽_p`
yields the full `thm_main` DH-to-DLP extraction conclusion. -/
theorem prop_goodcurve_of_smooth.{u} {p y : ℕ} [Fact p.Prime]
    (hcurve : HasSmoothGenus2Curve.{u} p y)
    {G : Type*} [Group G] (g : G) (hg : orderOf g = p)
    (oracle : DiffieHellmanOracle G g p) :
    ∃ σ : Genus2CurveData.{u} p, IsYSmooth y σ.totalOrder ∧
      ∀ a r b : ZMod p, ∀ hb : b ^ 2 = σ.f.eval (a + r),
        let res := maurerExtract σ (σ.embed (a + r) b hb) r
        adviceBitBudget (bitLen p) = 30 * bitLen p + 12 ∧
        res.fst = a ∧
        res.snd ≤ ∑ q ∈ σ.totalOrder.primeFactors,
          maxExp (fun i ↦ (σ.orders i).factorization q) * q ^ 4 ∧
        (150 ≤ p → p ≤ 3 * (Finset.univ.filter fun r' : ZMod p ↦
          IsSquare (σ.f.eval (a + r'))).card) ∧
        (∃ bbf : BlackBoxField p G, ∀ x : ZMod p, bbf.encode x = g ^ x.val) := by
  rcases hcurve with ⟨σ, hsmooth⟩
  exact ⟨σ, hsmooth, fun a r b hb ↦ thm_main g p hg oracle σ a r b hb⟩

/-- `lem:density` (pigeonhole/density extraction): if a nonempty finite set `S` of
candidates has a `δ`-fraction (`δ > 0`) of `y`-smooth elements, then at least one
element of `S` is `y`-smooth. -/
theorem lem_density_of_smooth {S : Finset ℕ} (hS : S.Nonempty) {y : ℕ}
    [DecidablePred (IsYSmooth y)] {δ : ℝ}
    (hδ : 0 < δ)
    (hdens : δ * (S.card : ℝ) ≤ ((S.filter (IsYSmooth y)).card : ℝ)) :
    ∃ n ∈ S, IsYSmooth y n := by
  have hpos_card : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hpos_filt : (0 : ℝ) < ((S.filter (IsYSmooth y)).card : ℝ) :=
    lt_of_lt_of_le (mul_pos hδ hpos_card) hdens
  have hfilt_ne : (S.filter (IsYSmooth y)).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hpos_filt)
  rcases hfilt_ne with ⟨n, hn⟩
  obtain ⟨hnS, hny⟩ := Finset.mem_filter.mp hn
  exact ⟨n, hnS, hny⟩

/-- `cor:imperfect` (amplification & expected-time bound): if each independent trial
succeeds with probability `p ≥ 2/3` (`p ≤ 1`), then `k` independent trials fail with
probability `(1 - p)^k ≤ (1/3)^k`, and the expected number of trials `1 / p ≤ 3 / 2`. -/
theorem cor_imperfect {p : ℝ} (hp_ge : (2 : ℝ) / 3 ≤ p) (hp_le : p ≤ 1) (k : ℕ) :
    (1 - p) ^ k ≤ ((1 : ℝ) / 3) ^ k ∧ 1 / p ≤ (3 : ℝ) / 2 := by
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
    have hbound : 1 - p ≤ (1 : ℝ) / 3 := by linarith
    exact pow_le_pow_left₀ hnonneg hbound k
  · have hp_pos : 0 < p := by linarith
    rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- For any prime `q` with `q^2 ∣ N`, we have `q ≤ Nat.sqrt N` (used in `thm:char`
to bound baby-step giant-step work on the squarefull part). -/
theorem prime_sq_dvd_le_sqrt {q N : ℕ} (hq2 : q ^ 2 ∣ N) (hN : 0 < N) :
    q ≤ Nat.sqrt N := by
  rw [Nat.le_sqrt]
  calc
    q * q = q ^ 2 := (sq q).symm
    _ ≤ N := Nat.le_of_dvd hN hq2

private lemma modEq_finset_prod_of_pairwise {x a : ℕ} (S : Finset ℕ) (f : ℕ → ℕ)
    (hcop : ∀ q ∈ S, ∀ r ∈ S, q ≠ r → Nat.Coprime (f q) (f r))
    (hmod : ∀ q ∈ S, x ≡ a [MOD f q]) :
    x ≡ a [MOD ∏ q ∈ S, f q] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs, Nat.modEq_iff_dvd]
    have hq_mod : ((f q : ℤ) ∣ (a : ℤ) - (x : ℤ)) :=
      Nat.modEq_iff_dvd.mp (hmod q (Finset.mem_insert_self q s))
    have hs_mod : ((∏ r ∈ s, f r : ℕ) : ℤ) ∣ (a : ℤ) - (x : ℤ) :=
      Nat.modEq_iff_dvd.mp (ih
        (fun r hr t ht hne ↦ hcop r (Finset.mem_insert_of_mem hr)
          t (Finset.mem_insert_of_mem ht) hne)
        (fun r hr ↦ hmod r (Finset.mem_insert_of_mem hr)))
    have hcop_prod : Nat.Coprime (f q) (∏ r ∈ s, f r) :=
      Nat.Coprime.prod_right fun r hr ↦
        hcop q (Finset.mem_insert_self q s) r (Finset.mem_insert_of_mem hr)
          (fun h ↦ hqs (h ▸ hr))
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_prod).mul_dvd hq_mod hs_mod

/-- `thm:char` (composite-order Pohlig-Hellman CRT reduction): if `g : G` has order
`N > 0`, and for every prime `q` dividing `N` we have an oracle finding `a mod q^e`
(where `e = N.factorization q`), then `crtList` recovers `a mod N` and hence `g^a = h`. -/
theorem thm_char_crt {G : Type*} [Group G] (g : G) (N : ℕ) (hN : 0 < N)
    (hg : orderOf g = N) (a : ℕ)
    (modOracle : ℕ → ℕ)
    (hmod : ∀ q, q.Prime → q ∣ N →
      modOracle q ≡ a [MOD q ^ (N.factorization q)]) :
    let primes := N.primeFactorsList.dedup
    let mods := primes.map fun q ↦ (q, q ^ (N.factorization q))
    let x := crtList modOracle mods
    x ≡ a [MOD N] ∧ g ^ x = g ^ a := by
  intro primes mods x
  have hmem : ∀ q ∈ primes, q.Prime ∧ q ∣ N := fun q hq ↦ by
    have hq' := List.mem_dedup.mp hq
    exact ⟨Nat.prime_of_mem_primeFactorsList hq',
      Nat.dvd_of_mem_primeFactorsList hq'⟩
  have hpairwise : mods.Pairwise fun u v ↦ Nat.Coprime u.snd v.snd := by
    rw [List.pairwise_map]
    refine (List.nodup_dedup N.primeFactorsList).pairwise_of_forall_ne
      fun q₁ hq₁ q₂ hq₂ hne ↦ ?_
    have h1 := hmem q₁ hq₁
    have h2 := hmem q₂ hq₂
    exact (Nat.coprime_primes h1.left h2.left).mpr hne |>.pow _ _
  have hpos : ∀ u ∈ mods, 0 < u.snd := fun u hu ↦ by
    rw [List.mem_map] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    exact pow_pos (hmem q hq).left.pos _
  obtain ⟨_, hmod_all⟩ := crtList_spec modOracle mods hpairwise hpos
  have hmod_primes : ∀ q ∈ N.factorization.support,
      x ≡ a [MOD q ^ (N.factorization q)] := fun q hq ↦ by
    have hq_mem : q ∈ primes := by
      rw [List.mem_dedup]
      exact (Nat.mem_primeFactorsList hN.ne').mpr
        ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq⟩
    have hu_mem : (q, q ^ (N.factorization q)) ∈ mods :=
      List.mem_map.mpr ⟨q, hq_mem, rfl⟩
    have hq_pair := hmem q hq_mem
    exact (hmod_all _ hu_mem).trans (hmod q hq_pair.left hq_pair.right)
  have hx_mod : x ≡ a [MOD N] := by
    rw [← Nat.prod_factorization_pow_eq_self hN.ne']
    refine modEq_finset_prod_of_pairwise N.factorization.support
      (fun q ↦ q ^ (N.factorization q)) ?_ hmod_primes
    intro q hq r hr hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr)).mpr hne |>.pow _ _
  refine ⟨hx_mod, ?_⟩
  calc
    g ^ x = g ^ (x % orderOf g) := (pow_mod_orderOf g x).symm
    _ = g ^ (a % orderOf g) := by rw [hg, hx_mod]
    _ = g ^ a := pow_mod_orderOf g a

/-- `cor:bbf` (black-box field DH-to-DLP): given a `BlackBoxField p Enc`, an
element `g : G` of order `p` with a DH oracle, and a `Genus2CurveData p`, we
simultaneously get the black-box field encoding property on `Enc` and `thm_main`
extraction on `G`. -/
theorem cor_bbf {p : ℕ} [Fact p.Prime] {Enc : Type*} (B : BlackBoxField p Enc)
    {G : Type*} [Group G] (g : G) (hg : orderOf g = p)
    (oracle : DiffieHellmanOracle G g p) (σ : Genus2CurveData p)
    (a r b : ZMod p) (hb : b ^ 2 = σ.f.eval (a + r)) :
    Function.Injective B.encode ∧
    (maurerExtract σ (σ.embed (a + r) b hb) r).fst = a ∧
    (∃ bbf : BlackBoxField p G, ∀ x : ZMod p, bbf.encode x = g ^ x.val) := by
  obtain ⟨_, ha, _, _, hbbf⟩ := thm_main g p hg oracle σ a r b hb
  exact ⟨B.encode.injective, ha, hbbf⟩

end

end Papers.arxiv_2611_22290
