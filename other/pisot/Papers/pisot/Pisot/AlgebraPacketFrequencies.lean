/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraPhysicalDensities
public import Papers.pisot.Pisot.AlgebraPacketEnumeration

public section

/-! Physical densities and nonperiodicity of the true labelled multiset of
every nonempty finite collection of native suspension rows. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Observation Filter
open scoped BigOperators Matrix Topology

theorem nativeTileAt_iff_hasNativeTile (σ : Substitution) (ℓ : Letter → ℝ)
    (z : Suspension σ ℓ) (s : ℝ) (i : Letter) :
    nativeTileAt σ ℓ z s i ↔ Geometry.HasNativeTile σ ℓ z i s := by
  constructor
  · rintro ⟨p,hp,hs,hi⟩
    exact ⟨p,hp,0,by simpa [Geometry.nativeVertex] using hs,
      by simpa [Geometry.nativeVertexLabel] using hi⟩
  · rintro ⟨p,hp,k,hs,hi⟩
    rw [← hp]
    exact (nativeTileAt_iff_integer_return σ ℓ p s i).mpr ⟨k,hs,hi⟩

/-- The physical density of label `i` for `c` rows is `c*f i/(ℓ·f)`.
The enumeration is only required to order the actual start set without
omissions. Its spacings can vary and the rows need not have a common phase. -/
theorem actual_packet_marked_densities (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {c : ℕ} (hc : 0 < c) (rows : Fin c → Suspension σ ℓ)
    (x : ℤ → ℝ) (hx : StrictMono x) (hfull : Set.range x = packetNativeSites σ ℓ rows) :
    ∃ f : Letter → ℝ, (∀ i, 0 < f i) ∧ (∑ i, f i) = 1 ∧
      ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f ∧
      HasMarkedDensities x (fun k ↦ packetNativeProfile σ ℓ rows (x k)) id
        (fun i ↦ (c : ℝ)*(f i / (ℓ ⬝ᵥ f))) ∧
      LinearIndependent ℚ (fun i ↦ (c : ℝ)*(f i / (ℓ ⬝ᵥ f))) := by
  classical
  obtain ⟨f,hpos,hsum,hE,herr⟩ := packet_physical_interval_label_bounds σ β hprim hP ℓ hℓ
  let C := (c : ℝ) / (ℓ ⬝ᵥ f)
  let v := fun i ↦ (c : ℝ)*(f i / (ℓ ⬝ᵥ f))
  let mark := fun k : ℤ ↦ packetNativeProfile σ ℓ rows (x k)
  have hL : 0 < ℓ ⬝ᵥ f := Finset.sum_pos (fun j _ ↦ mul_pos (hℓ j) (hpos j)) Finset.univ_nonempty
  have hC : 0 < C := div_pos (by exact_mod_cast hc) hL
  have hfac (i : Letter) : v i = C * f i := by dsimp [v,C]; ring
  have hcofinal (B : ℝ) : ∃ N : ℕ, ∀ n ≥ N, B < x (n : ℤ) - x 0 := by
    obtain ⟨s,hs,hgt⟩ := (packetNativeSites_unbounded σ ℓ hℓ hc rows (B+x 0)).2
    obtain ⟨j,hj⟩ : s ∈ Set.range x := hfull ▸ hs
    refine ⟨j.toNat,fun n hn ↦ ?_⟩
    have hle : j ≤ (n : ℤ) := by omega
    have hv := hx.monotone hle
    rw [hj] at hv
    linarith
  refine ⟨f,hpos,hsum,hE,?_,?_⟩
  · intro i
    obtain ⟨K,hK,hh⟩ := herr i
    have hbound (n : ℕ) :
        |(prefixMarkCount mark id n i : ℝ) - v i * (x n - x 0)| ≤ (c : ℝ)*K := by
      change |(prefixMarkCount (fun k ↦ packetNativeProfile σ ℓ rows (x k)) id n i : ℝ) - _| ≤ _
      rw [prefixMarkCount_packetNativeProfile σ ℓ hℓ rows x hx hfull n i, Nat.cast_sum]
      exact hh c rows (x 0) (x n) (hx.monotone (by omega))
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hcofinal (((c : ℝ)*K+1)/ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlarge := hN n hn
    have hden : 0 < x n - x 0 := (div_pos (by positivity) hε).trans hlarge
    change dist ((prefixMarkCount mark id n i : ℝ) / (x n-x 0)) (v i) < ε
    have hdiv : (prefixMarkCount mark id n i : ℝ)/(x n-x 0) - v i =
        ((prefixMarkCount mark id n i : ℝ)-v i*(x n-x 0))/(x n-x 0) := by
      field_simp
    rw [Real.dist_eq, hdiv, abs_div, abs_of_pos hden, div_lt_iff₀ hden]
    linarith [(div_lt_iff₀ hε).mp hlarge,hbound n]
  · change LinearIndependent ℚ v
    apply native_right_perron_independent σ β v hP
    · intro h
      have h0 : v 0 = 0 := congrFun h 0
      exact (mul_pos hC (hpos 0)).ne' ((hfac 0).symm.trans h0)
    · intro i
      have hEi := congrFun hE i
      change (∑ j, (incidence σ i j : ℝ)*f j) = β*f i at hEi
      calc
        (∑ j, (incidence σ i j : ℝ)*v j) = ∑ j, C*((incidence σ i j : ℝ)*f j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hfac]
          ring
        _ = C*(∑ j, (incidence σ i j : ℝ)*f j) := (Finset.mul_sum _ _ _).symm
        _ = β * v i := by rw [hEi,hfac]; ring

/-- True labelled superpositions have no nonzero positive index period
jointly preserving geometric displacements and all label multiplicities. -/
theorem actual_packet_marked_aperiodicity [Nat.AtLeastTwo
    Papers.pisot.Pisot.Native.AlphabetSize.card] (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {c : ℕ} (hc : 0 < c) (rows : Fin c → Suspension σ ℓ)
    (x : ℤ → ℝ) (hx : StrictMono x) (hfull : Set.range x = packetNativeSites σ ℓ rows) :
    ¬ ∃ k : ℤ, 0 < k ∧ ∀ n, x (n+k) = x n + (x k-x 0) ∧
      packetNativeProfile σ ℓ rows (x (n+k)) = packetNativeProfile σ ℓ rows (x n) := by
  obtain ⟨f,_,_,_,hd,hi⟩ := actual_packet_marked_densities σ β hprim hP ℓ hℓ hc rows x hx hfull
  exact independent_densities_exclude_period x _ id _ hd hx hi

end Papers.pisot.Pisot.Native
