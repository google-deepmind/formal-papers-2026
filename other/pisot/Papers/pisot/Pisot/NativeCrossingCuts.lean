/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraPacketFrequencies
public import Papers.pisot.Pisot.NativePhaseOffsets
public import Papers.pisot.Pisot.ExpansionPackets

public section

/-! # Crossing parents and common-grid registration of physical cuts -/

noncomputable section
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Papers.pisot.Pisot.Geometry

/-- A real tile start paired with the letter of the parent tile. -/
abbrev PositionedParent := ℝ × Letter

/-- The right endpoint obtained by adding the tile length to its start. -/
def parentRight (ℓ : Letter → ℝ) (q : PositionedParent) : ℝ := q.1 + ℓ q.2

/-- The parent to the immediate left of the first native vertex at or after
`a`. Its half-open convention for detecting the cut is `s < a ≤ s+ℓ i`. -/
@[expose] def crossingParent (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (row : CoverRow σ) (a : ℝ) : PositionedParent :=
  let k := firstNativeStart σ ℓ hℓ row a - 1
  (nativeVertex σ ℓ row k, row.1.val k)

theorem crossingParent_right (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (row : CoverRow σ) (a : ℝ) : parentRight ℓ (crossingParent σ ℓ hℓ row a) =
    nativeVertex σ ℓ row (firstNativeStart σ ℓ hℓ row a) := by
  let k := firstNativeStart σ ℓ hℓ row a
  change nativeVertex σ ℓ row (k-1) + ℓ (row.1.val (k-1)) = nativeVertex σ ℓ row k
  simpa only [sub_add_cancel, nativeVertexLabel_eq_symbol] using (nativeVertex_succ σ ℓ row
      (k-1)).symm

theorem crossingParent_eq_iff (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (row : CoverRow σ) (a s : ℝ) (i : Letter) :
    crossingParent σ ℓ hℓ row a = (s, i) ↔
      nativeTileAt σ ℓ (Quot.mk (roofRelation σ ℓ) row) s i ∧ s < a ∧ a ≤ s+ℓ i := by
  let k := firstNativeStart σ ℓ hℓ row a
  have hk (j : ℤ) : k ≤ j ↔ a ≤ nativeVertex σ ℓ row j := firstNativeStart_le_iff σ ℓ hℓ row a j
  have hvertex (j : ℤ) : nativeVertex σ ℓ row (j+1) =
      nativeVertex σ ℓ row j + ℓ (row.1.val j) := by rw [nativeVertex_succ,
          nativeVertexLabel_eq_symbol]
  have ht := (nativeTileAt_iff_hasNativeTile σ ℓ (Quot.mk (roofRelation σ ℓ) row) s i).trans
    (hasNativeTile_mk_iff σ ℓ hℓ row i s)
  rw [ht]
  constructor
  · intro he
    change (nativeVertex σ ℓ row (k-1), row.1.val (k-1)) = (s, i) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨⟨k-1, rfl, rfl⟩, lt_of_not_ge (fun h ↦ ?_), ?_⟩
    · have := (hk _).mpr h
      omega
    · rw [← hvertex, sub_add_cancel]
      exact (hk k).mp le_rfl
  · rintro ⟨⟨j, rfl, rfl⟩, hj, hnext⟩
    rw [← hvertex] at hnext
    have h1 : ¬ k ≤ j := fun h ↦ hj.not_ge ((hk _).mp h)
    have h2 := (hk _).mpr hnext
    have he : j = k-1 := by omega
    subst j
    rfl

/-- Native crossing-patch equality expressed by integer physical tile
multiplicities; repeated labelled parents count with their multiplicity. -/
@[expose] def CrossingMultiplicitiesEqual (σ : Substitution) (ℓ : Letter → ℝ) {c : ℕ}
    (P Q : Fin c → Suspension σ ℓ) (a : ℝ) : Prop :=
  ∀ s i, s < a → a ≤ s + ℓ i → packetNativeProfile σ ℓ P s i = packetNativeProfile σ ℓ Q s i

/-- A list containing every row index of a packet of size `c`. -/
@[expose] def packetIndices (c : ℕ) : List (Fin c) := Finset.univ.toList

omit [AlphabetSize alphabetCard] in
theorem packetIndices_countP {c : ℕ} (p : Fin c → Prop) [DecidablePred p] :
    (packetIndices c).countP (fun j ↦ decide (p j)) = (Finset.univ.filter p).card := by
  classical
  simpa [packetIndices] using ((Finset.univ : Finset (Fin c)).nodup_toList.card_eq_countP (P :=
      p)).symm

/-- Map each lifted packet row to its point in the suspension quotient. -/
@[expose] def representedRows (σ : Substitution) (ℓ : Letter → ℝ) {c : ℕ}
    (row : Fin c → CoverRow σ) (j : Fin c) : Suspension σ ℓ := Quot.mk (roofRelation σ ℓ) (row j)

theorem crossingParent_count {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (row : Fin c → CoverRow σ) (a s : ℝ) (i : Letter) :
    ((packetIndices c).map (fun j ↦ crossingParent σ ℓ hℓ (row j) a)).count (s, i) =
      if s<a ∧ a≤s+ℓ i then packetNativeProfile σ ℓ (representedRows σ ℓ row) s i else 0 := by
  classical
  rw [List.count_eq_countP, List.countP_map]
  change (packetIndices c).countP (fun j ↦ crossingParent σ ℓ hℓ (row j) a == (s, i)) = _
  simp_rw [beq_eq_decide, crossingParent_eq_iff]
  rw [packetIndices_countP]
  by_cases h : s<a ∧ a≤s+ℓ i
  · simp only [h, and_true, ite_true, packetNativeProfile, representedRows]
    congr 1
  · simp [h]

theorem crossingParents_perm {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (P Q : Fin c → CoverRow σ) (a : ℝ)
    (h : CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ P) (representedRows σ ℓ Q) a) :
    ((packetIndices c).map (fun j ↦ crossingParent σ ℓ hℓ (P j) a)).Perm
      ((packetIndices c).map (fun j ↦ crossingParent σ ℓ hℓ (Q j) a)) := by
  classical
  apply List.perm_iff_count.mpr
  rintro ⟨s, i⟩
  rw [crossingParent_count, crossingParent_count]
  split_ifs with hs
  · exact h s i hs.1 hs.2
  · rfl

/-- The scalar position belongs to the actual population grid at origin `o`. -/
@[expose] def OnPopulationGrid (ℓ : Letter → ℝ) (o s : ℝ) : Prop := ∃ z : Population, o +
    physicalHeight ℓ z = s

open Classical in
/-- Choose a population coordinate for a point on the grid and return zero off the grid. -/
def gridCoordinate (ℓ : Letter → ℝ) (o s : ℝ) : Population :=
  if h : OnPopulationGrid ℓ o s then h.choose else 0

theorem gridCoordinate_spec {ℓ : Letter → ℝ} {o s : ℝ} (h : OnPopulationGrid ℓ o s) :
    o + physicalHeight ℓ (gridCoordinate ℓ o s) = s := by
  simpa only [gridCoordinate, dite_eq_left h] using h.choose_spec

/-- Every labelled endpoint of two same-torus-phase rows is registered with
respect to the other one using the actual native population lattice. -/
theorem onPopulationGrid_of_same_phase {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) {U V : Suspension σ ℓ} {o s : ℝ} {i j : Letter}
    (hphase : d.phase U = d.phase V) (ho : nativeTileAt σ ℓ U o i) (hs : nativeTileAt σ ℓ V s j) :
    OnPopulationGrid ℓ o s := by
  obtain ⟨⟨x, t⟩, hx, ht, _⟩ := ho
  obtain ⟨⟨y, u⟩, hy, hu, _⟩ := hs
  obtain ⟨z, _, hz⟩ := d.same_phase_population x y t u ((congrArg d.phase hx).trans
    (hphase.trans (congrArg d.phase hy).symm))
  change -t=o at ht
  change -u=s at hu
  exact ⟨z, by linarith⟩

end Papers.pisot.Pisot.Native
