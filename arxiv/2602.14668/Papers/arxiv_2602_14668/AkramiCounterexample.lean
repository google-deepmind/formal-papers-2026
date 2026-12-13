/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Akrami et al. (2026) 8-Good Valuation Profile and Unconditional IMMX Proof

Formalizes the exact 3-agent, 8-good monotone valuation profile from Akrami et al.
(`arXiv:2604.18216v1`, `Val0.tex`–`Val2.tex`) and proves unconditionally (with zero smuggled
valuation or MMS hypotheses):
- `akramiVals_isMonotone`: all three valuations are monotone on `Fin 8`.
- `akramiVals_mms`: `MMS(v_0, 3) = 77`, `MMS(v_1, 3) = 75`, and `MMS(v_2, 3) = 73`.
- `claim_akrami_no_mms`: no MMS allocation exists for this instance (Section 1.1.1 / Appendix G).
- `claim_akrami_has_immx` (Claim G.3): the explicit allocation
  `({1, 2}, {3, 7}, {0, 4, 5, 6})` is an IMMX allocation.
-/

public section

namespace Papers.arxiv_2602_14668

section AkramiTables

/-- Published 256-entry valuation lookup for agent 0 of Akrami et al. (`arXiv:2604.18216v1`). -/
def akramiLookup0 (m : ℕ) : ℕ :=
  match m / 16 with
  | 0 => match m % 16 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 8 | 4 => 3 | 5 => 54 | 6 => 77 | 7 => 96
      | 8 => 4 | 9 => 10 | 10 => 37 | 11 => 55 | 12 => 29 | 13 => 57 | 14 => 80 | _ => 146
  | 1 => match m % 16 with
      | 0 => 5 | 1 => 9 | 2 => 15 | 3 => 16 | 4 => 40 | 5 => 61 | 6 => 87 | 7 => 129
      | 8 => 11 | 9 => 12 | 10 => 56 | 11 => 92 | 12 => 42 | 13 => 105 | 14 => 148 | _ => 168
  | 2 => match m % 16 with
      | 0 => 6 | 1 => 32 | 2 => 44 | 3 => 45 | 4 => 14 | 5 => 73 | 6 => 91 | 7 => 122
      | 8 => 23 | 9 => 79 | 10 => 64 | 11 => 108 | 12 => 46 | 13 => 110 | 14 => 131 | _ => 169
  | 3 => match m % 16 with
      | 0 => 68 | 1 => 69 | 2 => 71 | 3 => 136 | 4 => 70 | 5 => 114 | 6 => 138 | 7 => 170
      | 8 => 72 | 9 => 106 | 10 => 84 | 11 => 171 | 12 => 107 | 13 => 156 | 14 => 172 | _ => 219
  | 4 => match m % 16 with
      | 0 => 7 | 1 => 27 | 2 => 25 | 3 => 28 | 4 => 13 | 5 => 67 | 6 => 90 | 7 => 142
      | 8 => 63 | 9 => 76 | 10 => 81 | 11 => 98 | 12 => 88 | 13 => 99 | 14 => 123 | _ => 173
  | 5 => match m % 16 with
      | 0 => 50 | 1 => 78 | 2 => 52 | 3 => 82 | 4 => 58 | 5 => 94 | 6 => 140 | 7 => 174
      | 8 => 65 | 9 => 100 | 10 => 85 | 11 => 175 | 12 => 104 | 13 => 155 | 14 => 176 | _ => 220
  | 6 => match m % 16 with
      | 0 => 17 | 1 => 33 | 2 => 83 | 3 => 112 | 4 => 18 | 5 => 101 | 6 => 125 | 7 => 177
      | 8 => 75 | 9 => 109 | 10 => 117 | 11 => 167 | 12 => 102 | 13 => 127 | 14 => 178 | _ => 221
  | 7 => match m % 16 with
      | 0 => 74 | 1 => 115 | 2 => 116 | 3 => 179 | 4 => 103 | 5 => 159 | 6 => 180 | 7 => 222
      | 8 => 118 | 9 => 151 | 10 => 181 | 11 => 223 | 12 => 157 | 13 => 224 | 14 => 225 | _ => 247
  | 8 => match m % 16 with
      | 0 => 19 | 1 => 47 | 2 => 26 | 3 => 53 | 4 => 20 | 5 => 62 | 6 => 89 | 7 => 149
      | 8 => 38 | 9 => 48 | 10 => 97 | 11 => 163 | 12 => 43 | 13 => 126 | 14 => 152 | _ => 182
  | 9 => match m % 16 with
      | 0 => 21 | 1 => 59 | 2 => 30 | 3 => 161 | 4 => 41 | 5 => 144 | 6 => 145 | 7 => 183
      | 8 => 39 | 9 => 111 | 10 => 154 | 11 => 184 | 12 => 143 | 13 => 185 | 14 => 186 | _ => 226
  | 10 => match m % 16 with
      | 0 => 22 | 1 => 49 | 2 => 93 | 3 => 128 | 4 => 34 | 5 => 139 | 6 => 165 | 7 => 187
      | 8 => 95 | 9 => 135 | 10 => 147 | 11 => 188 | 12 => 150 | 13 => 189 | 14 => 190 | _ => 227
  | 11 => match m % 16 with
      | 0 => 86 | 1 => 137 | 2 => 191 | 3 => 192 | 4 => 124 | 5 => 193 | 6 => 194 | 7 => 228
      | 8 => 164 | 9 => 195 | 10 => 196 | 11 => 229 | 12 => 197 | 13 => 230 | 14 => 231 | _ => 248
  | 12 => match m % 16 with
      | 0 => 24 | 1 => 60 | 2 => 31 | 3 => 158 | 4 => 36 | 5 => 113 | 6 => 130 | 7 => 198
      | 8 => 66 | 9 => 132 | 10 => 134 | 11 => 199 | 12 => 133 | 13 => 200 | 14 => 201 | _ => 232
  | 13 => match m % 16 with
      | 0 => 51 | 1 => 160 | 2 => 153 | 3 => 202 | 4 => 119 | 5 => 203 | 6 => 207 | 7 => 233
      | 8 => 141 | 9 => 204 | 10 => 205 | 11 => 234 | 12 => 208 | 13 => 235 | 14 => 236 | _ => 249
  | 14 => match m % 16 with
      | 0 => 35 | 1 => 120 | 2 => 206 | 3 => 209 | 4 => 162 | 5 => 210 | 6 => 211 | 7 => 237
      | 8 => 166 | 9 => 212 | 10 => 213 | 11 => 238 | 12 => 214 | 13 => 239 | 14 => 240 | _ => 250
  | 15 => match m % 16 with
      | 0 => 121 | 1 => 215 | 2 => 216 | 3 => 241 | 4 => 217 | 5 => 242 | 6 => 243 | 7 => 251
      | 8 => 218 | 9 => 244 | 10 => 245 | 11 => 252 | 12 => 246 | 13 => 253 | 14 => 254 | _ => 255
  | _ => 0

/-- Published 256-entry valuation lookup for agent 1 of Akrami et al. (`arXiv:2604.18216v1`). -/
def akramiLookup1 (m : ℕ) : ℕ :=
  match m / 16 with
  | 0 => match m % 16 with
      | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 10 | 4 => 6 | 5 => 8 | 6 => 34 | 7 => 53
      | 8 => 14 | 9 => 16 | 10 => 40 | 11 => 54 | 12 => 44 | 13 => 46 | 14 => 51 | _ => 150
  | 1 => match m % 16 with
      | 0 => 1 | 1 => 12 | 2 => 9 | 3 => 13 | 4 => 64 | 5 => 67 | 6 => 69 | 7 => 112
      | 8 => 15 | 9 => 17 | 10 => 76 | 11 => 113 | 12 => 66 | 13 => 106 | 14 => 120 | _ => 180
  | 2 => match m % 16 with
      | 0 => 4 | 1 => 56 | 2 => 75 | 3 => 82 | 4 => 18 | 5 => 86 | 6 => 83 | 7 => 129
      | 8 => 29 | 9 => 63 | 10 => 79 | 11 => 114 | 12 => 78 | 13 => 133 | 14 => 151 | _ => 181
  | 3 => match m % 16 with
      | 0 => 30 | 1 => 57 | 2 => 81 | 3 => 145 | 4 => 68 | 5 => 97 | 6 => 161 | 7 => 182
      | 8 => 31 | 9 => 95 | 10 => 84 | 11 => 183 | 12 => 123 | 13 => 167 | 14 => 184 | _ => 219
  | 4 => match m % 16 with
      | 0 => 5 | 1 => 45 | 2 => 41 | 3 => 61 | 4 => 7 | 5 => 49 | 6 => 89 | 7 => 155
      | 8 => 27 | 9 => 48 | 10 => 80 | 11 => 99 | 12 => 85 | 13 => 102 | 14 => 93 | _ => 175
  | 5 => match m % 16 with
      | 0 => 24 | 1 => 47 | 2 => 42 | 3 => 119 | 4 => 65 | 5 => 107 | 6 => 157 | 7 => 185
      | 8 => 28 | 9 => 110 | 10 => 87 | 11 => 186 | 12 => 96 | 13 => 164 | 14 => 187 | _ => 220
  | 6 => match m % 16 with
      | 0 => 11 | 1 => 59 | 2 => 90 | 3 => 98 | 4 => 19 | 5 => 105 | 6 => 160 | 7 => 188
      | 8 => 33 | 9 => 117 | 10 => 137 | 11 => 174 | 12 => 124 | 13 => 163 | 14 => 189 | _ => 221
  | 7 => match m % 16 with
      | 0 => 32 | 1 => 108 | 2 => 127 | 3 => 190 | 4 => 94 | 5 => 168 | 6 => 191 | 7 => 222
      | 8 => 111 | 9 => 166 | 10 => 192 | 11 => 223 | 12 => 165 | 13 => 224 | 14 => 225 | _ => 247
  | 8 => match m % 16 with
      | 0 => 20 | 1 => 22 | 2 => 21 | 3 => 23 | 4 => 25 | 5 => 26 | 6 => 71 | 7 => 153
      | 8 => 62 | 9 => 74 | 10 => 104 | 11 => 134 | 12 => 72 | 13 => 126 | 14 => 162 | _ => 169
  | 9 => match m % 16 with
      | 0 => 50 | 1 => 77 | 2 => 52 | 3 => 121 | 4 => 70 | 5 => 132 | 6 => 148 | 7 => 193
      | 8 => 73 | 9 => 122 | 10 => 142 | 11 => 194 | 12 => 154 | 13 => 170 | 14 => 195 | _ => 226
  | 10 => match m % 16 with
      | 0 => 35 | 1 => 58 | 2 => 103 | 3 => 135 | 4 => 37 | 5 => 130 | 6 => 159 | 7 => 196
      | 8 => 91 | 9 => 125 | 10 => 139 | 11 => 197 | 12 => 115 | 13 => 198 | 14 => 199 | _ => 227
  | 11 => match m % 16 with
      | 0 => 88 | 1 => 109 | 2 => 200 | 3 => 201 | 4 => 141 | 5 => 202 | 6 => 203 | 7 => 228
      | 8 => 128 | 9 => 204 | 10 => 205 | 11 => 229 | 12 => 178 | 13 => 230 | 14 => 231 | _ => 248
  | 12 => match m % 16 with
      | 0 => 36 | 1 => 60 | 2 => 43 | 3 => 147 | 4 => 38 | 5 => 131 | 6 => 138 | 7 => 206
      | 8 => 92 | 9 => 116 | 10 => 149 | 11 => 207 | 12 => 118 | 13 => 156 | 14 => 208 | _ => 232
  | 13 => match m % 16 with
      | 0 => 55 | 1 => 146 | 2 => 144 | 3 => 209 | 4 => 101 | 5 => 179 | 6 => 210 | 7 => 233
      | 8 => 136 | 9 => 176 | 10 => 211 | 11 => 234 | 12 => 177 | 13 => 235 | 14 => 236 | _ => 249
  | 14 => match m % 16 with
      | 0 => 39 | 1 => 143 | 2 => 140 | 3 => 212 | 4 => 152 | 5 => 213 | 6 => 214 | 7 => 237
      | 8 => 158 | 9 => 172 | 10 => 215 | 11 => 238 | 12 => 216 | 13 => 239 | 14 => 240 | _ => 250
  | 15 => match m % 16 with
      | 0 => 100 | 1 => 171 | 2 => 217 | 3 => 241 | 4 => 218 | 5 => 242 | 6 => 243 | 7 => 251
      | 8 => 173 | 9 => 244 | 10 => 245 | 11 => 252 | 12 => 246 | 13 => 253 | 14 => 254 | _ => 255
  | _ => 0

/-- Published 256-entry valuation lookup for agent 2 of Akrami et al. (`arXiv:2604.18216v1`). -/
def akramiLookup2 (m : ℕ) : ℕ :=
  match m / 16 with
  | 0 => match m % 16 with
      | 0 => 0 | 1 => 12 | 2 => 22 | 3 => 25 | 4 => 2 | 5 => 20 | 6 => 30 | 7 => 69
      | 8 => 5 | 9 => 54 | 10 => 79 | 11 => 87 | 12 => 36 | 13 => 66 | 14 => 88 | _ => 112
  | 1 => match m % 16 with
      | 0 => 3 | 1 => 41 | 2 => 49 | 3 => 64 | 4 => 24 | 5 => 44 | 6 => 65 | 7 => 104
      | 8 => 6 | 9 => 58 | 10 => 82 | 11 => 95 | 12 => 37 | 13 => 115 | 14 => 117 | _ => 186
  | 2 => match m % 16 with
      | 0 => 9 | 1 => 18 | 2 => 40 | 3 => 60 | 4 => 53 | 5 => 61 | 6 => 71 | 7 => 157
      | 8 => 14 | 9 => 55 | 10 => 81 | 11 => 107 | 12 => 59 | 13 => 106 | 14 => 142 | _ => 183
  | 3 => match m % 16 with
      | 0 => 13 | 1 => 42 | 2 => 57 | 3 => 129 | 4 => 70 | 5 => 103 | 6 => 161 | 7 => 187
      | 8 => 15 | 9 => 102 | 10 => 105 | 11 => 164 | 12 => 98 | 13 => 168 | 14 => 181 | _ => 219
  | 4 => match m % 16 with
      | 0 => 1 | 1 => 16 | 2 => 34 | 3 => 35 | 4 => 63 | 5 => 73 | 6 => 85 | 7 => 127
      | 8 => 8 | 9 => 56 | 10 => 83 | 11 => 108 | 12 => 89 | 13 => 97 | 14 => 150 | _ => 171
  | 5 => match m % 16 with
      | 0 => 7 | 1 => 50 | 2 => 51 | 3 => 116 | 4 => 86 | 5 => 120 | 6 => 156 | 7 => 178
      | 8 => 10 | 9 => 72 | 10 => 111 | 11 => 177 | 12 => 121 | 13 => 163 | 14 => 180 | _ => 220
  | 6 => match m % 16 with
      | 0 => 27 | 1 => 31 | 2 => 80 | 3 => 109 | 4 => 74 | 5 => 134 | 6 => 159 | 7 => 188
      | 8 => 29 | 9 => 114 | 10 => 131 | 11 => 165 | 12 => 110 | 13 => 162 | 14 => 189 | _ => 221
  | 7 => match m % 16 with
      | 0 => 28 | 1 => 126 | 2 => 124 | 3 => 182 | 4 => 146 | 5 => 169 | 6 => 190 | 7 => 222
      | 8 => 99 | 9 => 167 | 10 => 191 | 11 => 223 | 12 => 166 | 13 => 224 | 14 => 225 | _ => 247
  | 8 => match m % 16 with
      | 0 => 4 | 1 => 19 | 2 => 23 | 3 => 26 | 4 => 11 | 5 => 21 | 6 => 90 | 7 => 144
      | 8 => 17 | 9 => 62 | 10 => 94 | 11 => 145 | 12 => 39 | 13 => 100 | 14 => 152 | _ => 192
  | 9 => match m % 16 with
      | 0 => 32 | 1 => 43 | 2 => 52 | 3 => 119 | 4 => 38 | 5 => 128 | 6 => 123 | 7 => 176
      | 8 => 33 | 9 => 139 | 10 => 160 | 11 => 193 | 12 => 149 | 13 => 173 | 14 => 194 | _ => 226
  | 10 => match m % 16 with
      | 0 => 67 | 1 => 68 | 2 => 75 | 3 => 148 | 4 => 76 | 5 => 130 | 6 => 158 | 7 => 195
      | 8 => 93 | 9 => 153 | 10 => 136 | 11 => 196 | 12 => 125 | 13 => 197 | 14 => 198 | _ => 227
  | 11 => match m % 16 with
      | 0 => 84 | 1 => 96 | 2 => 170 | 3 => 199 | 4 => 147 | 5 => 184 | 6 => 200 | 7 => 228
      | 8 => 135 | 9 => 201 | 10 => 202 | 11 => 229 | 12 => 203 | 13 => 230 | 14 => 231 | _ => 248
  | 12 => match m % 16 with
      | 0 => 45 | 1 => 91 | 2 => 47 | 3 => 141 | 4 => 77 | 5 => 118 | 6 => 151 | 7 => 204
      | 8 => 48 | 9 => 113 | 10 => 143 | 11 => 205 | 12 => 122 | 13 => 172 | 14 => 206 | _ => 232
  | 13 => match m % 16 with
      | 0 => 46 | 1 => 140 | 2 => 138 | 3 => 175 | 4 => 92 | 5 => 174 | 6 => 207 | 7 => 233
      | 8 => 132 | 9 => 185 | 10 => 208 | 11 => 234 | 12 => 179 | 13 => 235 | 14 => 236 | _ => 249
  | 14 => match m % 16 with
      | 0 => 78 | 1 => 154 | 2 => 137 | 3 => 209 | 4 => 101 | 5 => 210 | 6 => 211 | 7 => 237
      | 8 => 133 | 9 => 212 | 10 => 213 | 11 => 238 | 12 => 214 | 13 => 239 | 14 => 240 | _ => 250
  | 15 => match m % 16 with
      | 0 => 155 | 1 => 215 | 2 => 216 | 3 => 241 | 4 => 217 | 5 => 242 | 6 => 243 | 7 => 251
      | 8 => 218 | 9 => 244 | 10 => 245 | 11 => 252 | 12 => 246 | 13 => 253 | 14 => 254 | _ => 255
  | _ => 0

/-- Natural-number valuation lookup for agent `i : Fin 3` on bitmask `m : ℕ`. -/
def akramiNatVal (i : Fin 3) (m : ℕ) : ℕ :=
  match i with
  | 0 => akramiLookup0 m
  | 1 => akramiLookup1 m
  | 2 => akramiLookup2 m

/-- Bitmask encoding of the elements of `S : Set (Fin 8)` with index `< k`. -/
noncomputable def setMaskUpTo (S : Set (Fin 8)) : ℕ → ℕ
  | 0 => 0
  | g + 1 =>
      open scoped Classical in
      setMaskUpTo S g + if h : g < 8 then (if (⟨g, h⟩ : Fin 8) ∈ S then 2 ^ g else 0) else 0

/-- Full 8-bit mask encoding of a subset `S : Set (Fin 8)`. -/
noncomputable def setMask (S : Set (Fin 8)) : ℕ := setMaskUpTo S 8

/-- The concrete 3-agent, 8-good valuation profile of Akrami et al. (`arXiv:2604.18216v1`). -/
noncomputable def akramiVals (i : Fin 3) (S : Set (Fin 8)) : ℝ :=
  (akramiNatVal i (setMask S) : ℝ)

/-- The explicit IMMX allocation of Claim G.3: `({1, 2}, {3, 7}, {0, 4, 5, 6})`. -/
def akramiIMMXAlloc : Fin 3 → Set (Fin 8) :=
  tripleAlloc {1, 2} {3, 7} {0, 4, 5, 6}

end AkramiTables

section BitmaskLemmas

private lemma setMaskUpTo_lt (S : Set (Fin 8)) : ∀ k, setMaskUpTo S k < 2 ^ k
  | 0 => by simp [setMaskUpTo]
  | g + 1 => by
      have ih := setMaskUpTo_lt S g
      unfold setMaskUpTo
      split_ifs <;> simp only [Nat.pow_succ] <;> omega

private lemma setMask_lt (S : Set (Fin 8)) : setMask S < 256 :=
  setMaskUpTo_lt S 8

private lemma setMaskUpTo_bit (S : Set (Fin 8)) :
    ∀ (k : ℕ) {g : ℕ} (hg : g < 8), g < k →
      (setMaskUpTo S k / 2 ^ g) % 2 =
        open scoped Classical in if (⟨g, hg⟩ : Fin 8) ∈ S then 1 else 0
  | 0, _, _, hlt => by omega
  | j + 1, g, hg, hlt => by
      classical
      unfold setMaskUpTo
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hgj | rfl
      · have hdvd : 2 ^ (g + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hgj)
        have hstep : ∀ c : ℕ, (c = 0 ∨ c = 2 ^ j) →
            ((setMaskUpTo S j + c) / 2 ^ g) % 2 = (setMaskUpTo S j / 2 ^ g) % 2 := by
          rintro c (rfl | rfl)
          · simp
          · rcases hdvd with ⟨q, hq⟩
            have hq2 : 2 ^ j = 2 ^ g * (2 * q) := by
              rw [hq, Nat.pow_succ]; ring
            rw [hq2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos g), Nat.add_mul_mod_self_left]
        by_cases hj8 : j < 8
        · simp only [hj8, ↓reduceDIte]
          by_cases hmem : (⟨j, hj8⟩ : Fin 8) ∈ S
          · simp only [hmem, ↓reduceIte]
            rw [hstep _ (Or.inr rfl)]
            exact setMaskUpTo_bit S j hg hgj
          · simp only [hmem, ↓reduceIte]
            rw [hstep _ (Or.inl rfl)]
            exact setMaskUpTo_bit S j hg hgj
        · simp only [hj8, ↓reduceDIte]
          rw [hstep _ (Or.inl rfl)]
          exact setMaskUpTo_bit S j hg hgj
      · have hsmall : setMaskUpTo S g < 2 ^ g := setMaskUpTo_lt S g
        have hdiv0 : setMaskUpTo S g / 2 ^ g = 0 := Nat.div_eq_of_lt hsmall
        simp only [hg, ↓reduceDIte]
        by_cases hmem : (⟨g, hg⟩ : Fin 8) ∈ S
        · simp only [hmem, ↓reduceIte]
          rw [Nat.add_div_right _ (Nat.two_pow_pos g), hdiv0]
        · simp only [hmem, ↓reduceIte, Nat.add_zero, hdiv0, Nat.zero_mod]

private lemma setMaskUpTo_insert (S : Set (Fin 8)) {g : Fin 8} (hg : g ∉ S) :
    ∀ k, setMaskUpTo (insert g S) k =
      setMaskUpTo S k + if g.val < k then 2 ^ g.val else 0
  | 0 => by simp [setMaskUpTo]
  | j + 1 => by
      classical
      have ih := setMaskUpTo_insert S hg j
      unfold setMaskUpTo
      rw [ih]
      by_cases hgj : g.val = j
      · have hj8 : j < 8 := hgj ▸ g.isLt
        have hmem_ins : (⟨j, hj8⟩ : Fin 8) ∈ insert g S := by
          have : (⟨j, hj8⟩ : Fin 8) = g := Fin.ext hgj.symm
          rw [this]; exact Set.mem_insert g S
        have hmem_S : (⟨j, hj8⟩ : Fin 8) ∉ S := by
          have : (⟨j, hj8⟩ : Fin 8) = g := Fin.ext hgj.symm
          rw [this]; exact hg
        simp only [hj8, hmem_ins, hmem_S, hgj, Nat.lt_irrefl, Nat.lt_succ_self,
          ↓reduceIte, ↓reduceDIte]
      · have hiff : g.val < j + 1 ↔ g.val < j := by omega
        by_cases hj8 : j < 8
        · have hne : (⟨j, hj8⟩ : Fin 8) ≠ g := fun h ↦ hgj (congrArg Fin.val h).symm
          have hmem : (⟨j, hj8⟩ : Fin 8) ∈ insert g S ↔ (⟨j, hj8⟩ : Fin 8) ∈ S := by
            simp only [Set.mem_insert_iff, hne, false_or]
          simp only [hj8, hmem, hiff, ↓reduceDIte]
          omega
        · simp only [hj8, hiff, ↓reduceDIte]
          omega

private lemma setMaskUpTo_compl_sum (A : Set (Fin 8)) :
    ∀ k ≤ 8, setMaskUpTo A k + setMaskUpTo (Set.univ \ A) k = 2 ^ k - 1
  | 0, _ => by simp [setMaskUpTo]
  | j + 1, hj => by
      classical
      have ih := setMaskUpTo_compl_sum A j (Nat.le_of_succ_le hj)
      have hj8 : j < 8 := Nat.lt_of_succ_le hj
      unfold setMaskUpTo
      simp only [hj8, ↓reduceDIte, Set.mem_sdiff, Set.mem_univ, true_and]
      have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      by_cases hx : (⟨j, hj8⟩ : Fin 8) ∈ A
      · simp only [hx, not_true_eq_false, ↓reduceIte, Nat.pow_succ]; omega
      · simp only [hx, not_false_eq_true, ↓reduceIte, Nat.pow_succ]; omega

/-- Recursive checker over all 2-partitions `(b, c)` of the submask `rem`. -/
def checkSubmasks : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | 0, _, b, c, f => f b c
  | g + 1, rem, b, c, f =>
      if (rem / 2 ^ g) % 2 == 1 then
        checkSubmasks g rem (b + 2 ^ g) c f && checkSubmasks g rem b (c + 2 ^ g) f
      else
        checkSubmasks g rem b c f

private lemma checkSubmasks_sound {A B C : Set (Fin 8)}
    (hABC : GameTheory.IsAllocationOn Set.univ (tripleAlloc A B C))
    (f : ℕ → ℕ → Bool) :
    ∀ (k : ℕ), k ≤ 8 → ∀ b0 c0,
      checkSubmasks k (255 - setMask A) b0 c0 f = true →
      f (b0 + setMaskUpTo B k) (c0 + setMaskUpTo C k) = true
  | 0, _, b0, c0, h => by simpa [checkSubmasks, setMaskUpTo] using h
  | j + 1, hj, b0, c0, h => by
      classical
      obtain ⟨hU, hAB, hAC, hBC⟩ := isAllocationOn_tripleAlloc_iff.mp hABC
      have hj8 : j < 8 := Nat.lt_of_succ_le hj
      have hrem : 255 - setMask A = setMask (Set.univ \ A) := by
        have hs := setMaskUpTo_compl_sum A 8 le_rfl
        simp only [setMask] at hs ⊢; omega
      have hbit : ((255 - setMask A) / 2 ^ j) % 2 =
          if (⟨j, hj8⟩ : Fin 8) ∈ Set.univ \ A then 1 else 0 := by
        rw [hrem, setMask]; convert setMaskUpTo_bit (Set.univ \ A) 8 hj8 hj8
      unfold checkSubmasks at h
      unfold setMaskUpTo
      simp only [hj8, ↓reduceDIte]
      by_cases hxA : (⟨j, hj8⟩ : Fin 8) ∈ A
      · have hnB : (⟨j, hj8⟩ : Fin 8) ∉ B := Set.disjoint_left.mp hAB hxA
        have hnC : (⟨j, hj8⟩ : Fin 8) ∉ C := Set.disjoint_left.mp hAC hxA
        have hbit0 : ((255 - setMask A) / 2 ^ j) % 2 = 0 := by
          rw [hbit]; simp only [Set.mem_sdiff, Set.mem_univ, true_and, hxA, not_true_eq_false,
            ↓reduceIte]
        simp only [hbit0, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte] at h
        simp only [hnB, hnC, ↓reduceIte, Nat.add_zero]
        exact checkSubmasks_sound hABC f j (Nat.le_of_succ_le hj) b0 c0 h
      · have hbit1 : ((255 - setMask A) / 2 ^ j) % 2 = 1 := by
          rw [hbit]; simp only [Set.mem_sdiff, Set.mem_univ, true_and, hxA, not_false_eq_true,
            ↓reduceIte]
        simp only [hbit1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        have hxU : (⟨j, hj8⟩ : Fin 8) ∈ A ∪ B ∪ C := by rw [hU]; exact Set.mem_univ _
        rcases hxU with (hxA' | hxB) | hxC
        · exact (hxA hxA').elim
        · have hnC : (⟨j, hj8⟩ : Fin 8) ∉ C := Set.disjoint_left.mp hBC hxB
          simp only [hxB, hnC, ↓reduceIte, Nat.add_zero]
          have hres := checkSubmasks_sound hABC f j (Nat.le_of_succ_le hj) (b0 + 2 ^ j) c0 h.1
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
        · have hnB : (⟨j, hj8⟩ : Fin 8) ∉ B := Set.disjoint_right.mp hBC hxC
          simp only [hnB, hxC, ↓reduceIte, Nat.add_zero]
          have hres := checkSubmasks_sound hABC f j (Nat.le_of_succ_le hj) b0 (c0 + 2 ^ j) h.2
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private lemma akrami_mask_eval (i : Fin 3) (S : Set (Fin 8)) (m : ℕ) (hm : setMask S = m) :
    akramiVals i S = (akramiNatVal i m : ℝ) := by
  rw [akramiVals, hm]

private lemma setMask_eq_of_mem_iff (S : Set (Fin 8)) (m : ℕ) (hm : m < 256)
    (hbits : ∀ g : Fin 8, g ∈ S ↔ (m / 2 ^ g.val) % 2 = 1) :
    setMask S = m := by
  have aux : ∀ k ≤ 8, setMaskUpTo S k = m % 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp [setMaskUpTo, Nat.mod_one]
    | succ j ih =>
        classical
        have hj8 : j < 8 := Nat.lt_of_succ_le hk
        unfold setMaskUpTo
        simp only [hj8, ↓reduceDIte, ih (Nat.le_of_succ_le hk)]
        have hdiv : m % 2 ^ (j + 1) = m % 2 ^ j + 2 ^ j * ((m / 2 ^ j) % 2) := by
          have h1 : m % 2 ^ (j + 1) = 2 ^ j * (m % 2 ^ (j + 1) / 2 ^ j) +
              m % 2 ^ (j + 1) % 2 ^ j := (Nat.div_add_mod _ _).symm
          have h2 : m % 2 ^ (j + 1) % 2 ^ j = m % 2 ^ j :=
            Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 2 (Nat.le_succ j))
          have h3 : m % 2 ^ (j + 1) / 2 ^ j = (m / 2 ^ j) % 2 := by
            rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
          rw [h2, h3] at h1
          omega
        rw [hdiv]
        by_cases hx : (⟨j, hj8⟩ : Fin 8) ∈ S
        · have hb := (hbits ⟨j, hj8⟩).mp hx
          simp only [hx, hb, ↓reduceIte, Nat.mul_one]
        · have hb : (m / 2 ^ j) % 2 = 0 := by
            have hne : (m / 2 ^ j) % 2 ≠ 1 := fun h ↦ hx ((hbits ⟨j, hj8⟩).mpr h)
            omega
          simp only [hx, hb, ↓reduceIte, Nat.mul_zero]
  have h8 := aux 8 le_rfl
  have hm8 : m < 2 ^ 8 := hm
  rw [Nat.mod_eq_of_lt hm8] at h8
  exact h8

end BitmaskLemmas

section AkramiVerification

/-- Binary-tree universal checker over `[base, base + 2^k)` with recursion depth `k`. -/
def allBelow : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, f => f base
  | k + 1, base, f => allBelow k base f && allBelow k (base + 2 ^ k) f

private lemma allBelow_sound : ∀ (k base : ℕ) (f : ℕ → Bool),
    allBelow k base f = true → ∀ m, base ≤ m → m < base + 2 ^ k → f m = true
  | 0, base, f, h, m, hlo, hhi => by
      have : m = base := by omega
      subst this; exact h
  | k + 1, base, f, h, m, hlo, hhi => by
      simp only [allBelow, Bool.and_eq_true] at h
      by_cases hlt : m < base + 2 ^ k
      · exact allBelow_sound k base f h.1 m hlo hlt
      · refine allBelow_sound k (base + 2 ^ k) f h.2 m (by omega) ?_
        rw [Nat.pow_succ] at hhi; omega

/-- Boolean verifier for single-item monotonicity of `akramiNatVal i` on all 256 subsets. -/
def akramiMonoCheck (i : Fin 3) : Bool :=
  allBelow 8 0 fun m ↦
    allBelow 3 0 fun g ↦
      if (m / 2 ^ g) % 2 == 0 then
        decide (akramiNatVal i m ≤ akramiNatVal i (m + 2 ^ g))
      else true

/-- Boolean verifier for the MMS upper bound `MMS_3(v_i) ≤ bound`. -/
def akramiMmsLeCheck (i : Fin 3) (bound : ℕ) : Bool :=
  allBelow 8 0 fun a ↦
    if akramiNatVal i a ≤ bound then true
    else
      checkSubmasks 8 (255 - a) 0 0 fun b c ↦
        decide (min (akramiNatVal i a) (min (akramiNatVal i b) (akramiNatVal i c)) ≤ bound)

/-- Boolean verifier that no 3-partition simultaneously satisfies `(77, 75, 73)`. -/
def akramiNoMmsCheck : Bool :=
  allBelow 8 0 fun a ↦
    if akramiNatVal 0 a < 77 then true
    else
      checkSubmasks 8 (255 - a) 0 0 fun b c ↦
        decide (akramiNatVal 1 b < 75 ∨ akramiNatVal 2 c < 73)

private lemma akramiMonoCheck_true (i : Fin 3) : akramiMonoCheck i = true := by
  fin_cases i <;> decide

private lemma akramiMmsLeCheck_0 : akramiMmsLeCheck 0 77 = true := by decide
private lemma akramiMmsLeCheck_1 : akramiMmsLeCheck 1 75 = true := by decide
private lemma akramiMmsLeCheck_2 : akramiMmsLeCheck 2 73 = true := by decide
private lemma akramiNoMmsCheck_true : akramiNoMmsCheck = true := by decide

private lemma akramiVals_le_insert (i : Fin 3) (S : Set (Fin 8)) (g : Fin 8) :
    akramiVals i S ≤ akramiVals i (insert g S) := by
  classical
  by_cases hg : g ∈ S
  · rw [Set.insert_eq_of_mem hg]
  · have hcheck := allBelow_sound 8 0 _ (akramiMonoCheck_true i) (setMask S)
      (Nat.zero_le _) (setMask_lt S)
    have hstep := allBelow_sound 3 0 _ hcheck g.val (Nat.zero_le _) g.isLt
    have hbit0 : (setMask S / 2 ^ g.val) % 2 = 0 := by
      rw [setMask, setMaskUpTo_bit S 8 g.isLt g.isLt]
      simp only [Fin.eta, hg, ↓reduceIte]
    simp only [hbit0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hstep
    have hins : setMask (insert g S) = setMask S + 2 ^ g.val := by
      simpa [setMask, g.isLt] using setMaskUpTo_insert S hg 8
    rw [akramiVals, akramiVals, hins]
    exact_mod_cast hstep

/-- Every valuation in the Akrami et al. (2026) instance is monotone on `Fin 8`. -/
theorem akramiVals_isMonotone (i : Fin 3) :
    IsMonotoneOn (Set.univ : Set (Fin 8)) (akramiVals i) := by
  rw [isMonotoneOn_iff]
  intro S T hST _
  classical
  have haux : ∀ n : ℕ, ∀ A B : Set (Fin 8), A ⊆ B → (B \ A).toFinset.card = n →
      akramiVals i A ≤ akramiVals i B := by
    intro n
    induction n with
    | zero =>
        intro A B hAB hcard
        have hempty : (B \ A).toFinset = ∅ := Finset.card_eq_zero.mp hcard
        have hEq : A = B := Set.Subset.antisymm hAB fun x hxB ↦ by
          by_contra hxA
          have hmem : x ∈ (B \ A).toFinset := Set.mem_toFinset.mpr ⟨hxB, hxA⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty x hmem
        rw [hEq]
    | succ k ih =>
        intro A B hAB hcard
        have hne : (B \ A).toFinset.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨g, hg⟩ := hne
        have hgBA : g ∈ B \ A := Set.mem_toFinset.mp hg
        have hsub : insert g A ⊆ B := Set.insert_subset hgBA.1 hAB
        have hdiff : (B \ insert g A).toFinset = (B \ A).toFinset.erase g := by
          ext x
          simp only [Set.mem_toFinset, Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_erase, not_or]
          tauto
        have hcard' : (B \ insert g A).toFinset.card = k := by
          rw [hdiff, Finset.card_erase_of_mem hg, hcard]; omega
        exact (akramiVals_le_insert i A g).trans (ih (insert g A) B hsub (by convert hcard'))
  exact haux (T \ S).toFinset.card S T hST rfl

private lemma akramiVals_mms_le (i : Fin 3) (bound : ℕ) (hchk : akramiMmsLeCheck i bound = true) :
    mmsVal (Set.univ : Set (Fin 8)) 3 (akramiVals i) ≤ (bound : ℝ) := by
  obtain ⟨P, hP, hEq⟩ := exists_mms_partition (Set.finite_univ : (Set.univ : Set (Fin 8)).Finite)
    3 (akramiVals i)
  rw [hEq]
  have htri : GameTheory.IsAllocationOn Set.univ (tripleAlloc (P 0) (P 1) (P 2)) := by
    have hPeq : tripleAlloc (P 0) (P 1) (P 2) = P := by
      funext s; fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        tripleAlloc_zero, tripleAlloc_one, tripleAlloc_two]
    rwa [hPeq]
  have hmin_le : GameTheory.bundleMin P (akramiVals i) ≤
      min (akramiVals i (P 0)) (min (akramiVals i (P 1)) (akramiVals i (P 2))) :=
    le_min (GameTheory.bundleMin_le P _ 0)
      (le_min (GameTheory.bundleMin_le P _ 1) (GameTheory.bundleMin_le P _ 2))
  refine hmin_le.trans ?_
  have ha := allBelow_sound 8 0 _ hchk (setMask (P 0)) (Nat.zero_le _) (setMask_lt (P 0))
  by_cases hle0 : akramiNatVal i (setMask (P 0)) ≤ bound
  · exact (min_le_left _ _).trans (by rw [akramiVals]; exact_mod_cast hle0)
  · simp only [hle0, ↓reduceIte] at ha
    have hres := checkSubmasks_sound htri _ 8 le_rfl 0 0 ha
    simp only [Nat.zero_add, decide_eq_true_eq] at hres
    rw [akramiVals, akramiVals, akramiVals, setMask, setMask]
    exact_mod_cast hres

private lemma akramiVals_mms_ge (i : Fin 3) (bound : ℕ) (A B C : Set (Fin 8))
    (hABC : GameTheory.IsAllocationOn Set.univ (tripleAlloc A B C))
    (hA : (bound : ℝ) ≤ akramiVals i A) (hB : (bound : ℝ) ≤ akramiVals i B)
    (hC : (bound : ℝ) ≤ akramiVals i C) :
    (bound : ℝ) ≤ mmsVal (Set.univ : Set (Fin 8)) 3 (akramiVals i) := by
  have hbm : (bound : ℝ) ≤ GameTheory.bundleMin (tripleAlloc A B C) (akramiVals i) := by
    rw [bundleMin_tripleAlloc]
    exact le_min hA (le_min hB hC)
  exact hbm.trans (bundleMin_le_mmsVal Set.finite_univ hABC)

private lemma akrami_eval_le (i : Fin 3) (S : Set (Fin 8)) (m bound : ℕ)
    (hm : setMask S = m) (hle : akramiNatVal i m ≤ bound) :
    akramiVals i S ≤ (bound : ℝ) := by
  rw [akrami_mask_eval i S m hm]; exact_mod_cast hle

private lemma akrami_le_eval (i : Fin 3) (S : Set (Fin 8)) (m bound : ℕ)
    (hm : setMask S = m) (hle : bound ≤ akramiNatVal i m) :
    (bound : ℝ) ≤ akramiVals i S := by
  rw [akrami_mask_eval i S m hm]; exact_mod_cast hle

/-- Exact MMS values of the published Akrami et al. (2026) 8-good instance:
`MMS_0 = 77`, `MMS_1 = 75`, `MMS_2 = 73`. -/
theorem akramiVals_mms :
    mmsVal (Set.univ : Set (Fin 8)) 3 (akramiVals 0) = 77 ∧
    mmsVal (Set.univ : Set (Fin 8)) 3 (akramiVals 1) = 75 ∧
    mmsVal (Set.univ : Set (Fin 8)) 3 (akramiVals 2) = 73 := by
  have h0 : mmsVal (Set.univ : Set (Fin 8)) 3 (akramiVals 0) = 77 := by
    apply le_antisymm (by exact_mod_cast akramiVals_mms_le 0 77 akramiMmsLeCheck_0)
    refine akramiVals_mms_ge 0 77 {1, 2} {3, 5, 7} {0, 4, 6} ?_ ?_ ?_ ?_
    · rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨by ext x; fin_cases x <;> decide, ?_, ?_, ?_⟩ <;>
        (rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all)
    · exact akrami_le_eval 0 _ 6 77 (setMask_eq_of_mem_iff _ 6 (by decide) fun g ↦ by
        fin_cases g <;> decide) (by decide)
    · exact akrami_le_eval 0 _ 168 77 (setMask_eq_of_mem_iff _ 168 (by decide) fun g ↦ by
        fin_cases g <;> decide) (by decide)
    · exact akrami_le_eval 0 _ 81 77 (setMask_eq_of_mem_iff _ 81 (by decide) fun g ↦ by
        fin_cases g <;> decide) (by decide)
  have h1 : mmsVal (Set.univ : Set (Fin 8)) 3 (akramiVals 1) = 75 := by
    apply le_antisymm (by exact_mod_cast akramiVals_mms_le 1 75 akramiMmsLeCheck_1)
    refine akramiVals_mms_ge 1 75 {1, 5} {0, 4, 7} {2, 3, 6} ?_ ?_ ?_ ?_
    · rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨by ext x; fin_cases x <;> decide, ?_, ?_, ?_⟩ <;>
        (rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all)
    · exact akrami_le_eval 1 _ 34 75 (setMask_eq_of_mem_iff _ 34 (by decide) fun g ↦ by
        fin_cases g <;> decide) (by decide)
    · exact akrami_le_eval 1 _ 145 75 (setMask_eq_of_mem_iff _ 145 (by decide) fun g ↦ by
        fin_cases g <;> decide) (by decide)
    · exact akrami_le_eval 1 _ 76 75 (setMask_eq_of_mem_iff _ 76 (by decide) fun g ↦ by
        fin_cases g <;> decide) (by decide)
  have h2 : mmsVal (Set.univ : Set (Fin 8)) 3 (akramiVals 2) = 73 := by
    apply le_antisymm (by exact_mod_cast akramiVals_mms_le 2 73 akramiMmsLeCheck_2)
    refine akramiVals_mms_ge 2 73 {1, 3} {4, 5, 7} {0, 2, 6} ?_ ?_ ?_ ?_
    · rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨by ext x; fin_cases x <;> decide, ?_, ?_, ?_⟩ <;>
        (rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all)
    · exact akrami_le_eval 2 _ 10 73 (setMask_eq_of_mem_iff _ 10 (by decide) fun g ↦ by
        fin_cases g <;> decide) (by decide)
    · exact akrami_le_eval 2 _ 176 73 (setMask_eq_of_mem_iff _ 176 (by decide) fun g ↦ by
        fin_cases g <;> decide) (by decide)
    · exact akrami_le_eval 2 _ 69 73 (setMask_eq_of_mem_iff _ 69 (by decide) fun g ↦ by
        fin_cases g <;> decide) (by decide)
  exact ⟨h0, h1, h2⟩

/-- Section 1.1.1 / Appendix G: The Akrami et al. (2026) 8-good instance admits no MMS allocation
(proved exhaustively via kernel-checked bitmask verification). -/
theorem claim_akrami_no_mms :
    ¬ ∃ X : Fin 3 → Set (Fin 8), GameTheory.IsAllocationOn Set.univ X ∧
      ∀ i, mmsVal (Set.univ : Set (Fin 8)) 3 (akramiVals i) ≤ akramiVals i (X i) := by
  rintro ⟨X, hX, hmms⟩
  obtain ⟨hm0, hm1, hm2⟩ := akramiVals_mms
  have htri : GameTheory.IsAllocationOn Set.univ (tripleAlloc (X 0) (X 1) (X 2)) := by
    have hEq : tripleAlloc (X 0) (X 1) (X 2) = X := by
      funext s; fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        tripleAlloc_zero, tripleAlloc_one, tripleAlloc_two]
    rwa [hEq]
  have h0 : 77 ≤ akramiNatVal 0 (setMask (X 0)) := by
    have := hmms 0; rw [hm0, akramiVals] at this; exact_mod_cast this
  have h1 : 75 ≤ akramiNatVal 1 (setMaskUpTo (X 1) 8) := by
    have := hmms 1; rw [hm1, akramiVals, setMask] at this; exact_mod_cast this
  have h2 : 73 ≤ akramiNatVal 2 (setMaskUpTo (X 2) 8) := by
    have := hmms 2; rw [hm2, akramiVals, setMask] at this; exact_mod_cast this
  have ha := allBelow_sound 8 0 _ akramiNoMmsCheck_true (setMask (X 0))
    (Nat.zero_le _) (setMask_lt (X 0))
  have hnot0 : ¬ akramiNatVal 0 (setMask (X 0)) < 77 := by omega
  simp only [hnot0, ↓reduceIte] at ha
  have hres := checkSubmasks_sound htri _ 8 le_rfl 0 0 ha
  simp only [Nat.zero_add, decide_eq_true_eq] at hres
  omega

private lemma akramiIMMXAlloc_isAlloc :
    GameTheory.IsAllocationOn (Set.univ : Set (Fin 8)) akramiIMMXAlloc := by
  rw [akramiIMMXAlloc, isAllocationOn_tripleAlloc_iff]
  refine ⟨by ext x; fin_cases x <;> decide, ?_, ?_, ?_⟩ <;>
    (rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all)

private lemma akramiIMMXAlloc_efx1 :
    IsEFXSatisfied (akramiVals 1) akramiIMMXAlloc 1 := by
  have hv1_X1 : (62 : ℝ) ≤ akramiVals 1 ({3, 7} : Set (Fin 8)) :=
    akrami_le_eval 1 _ 136 62 (setMask_eq_of_mem_iff _ 136 (by decide) fun g ↦ by
      fin_cases g <;> decide) (by decide)
  rw [isEFXSatisfied_iff]
  intro k hk
  rw [efxDominates_iff]
  intro g hg
  fin_cases k
  · simp only [Fin.zero_eta, akramiIMMXAlloc, tripleAlloc_zero, tripleAlloc_one] at hg ⊢
    rcases hg with rfl | rfl
    · exact (akrami_eval_le 1 _ 4 62 (setMask_eq_of_mem_iff _ 4 (by decide) fun x ↦ by
        fin_cases x <;> decide) (by decide)).trans hv1_X1
    · exact (akrami_eval_le 1 _ 2 62 (setMask_eq_of_mem_iff _ 2 (by decide) fun x ↦ by
        fin_cases x <;> decide) (by decide)).trans hv1_X1
  · exact (hk rfl).elim
  · simp only [Fin.reduceFinMk, akramiIMMXAlloc, tripleAlloc_one, tripleAlloc_two] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl
    · exact (akrami_eval_le 1 _ 112 62 (setMask_eq_of_mem_iff _ 112 (by decide) fun x ↦ by
        fin_cases x <;> decide) (by decide)).trans hv1_X1
    · exact (akrami_eval_le 1 _ 97 62 (setMask_eq_of_mem_iff _ 97 (by decide) fun x ↦ by
        fin_cases x <;> decide) (by decide)).trans hv1_X1
    · exact (akrami_eval_le 1 _ 81 62 (setMask_eq_of_mem_iff _ 81 (by decide) fun x ↦ by
        fin_cases x <;> decide) (by decide)).trans hv1_X1
    · exact (akrami_eval_le 1 _ 49 62 (setMask_eq_of_mem_iff _ 49 (by decide) fun x ↦ by
        fin_cases x <;> decide) (by decide)).trans hv1_X1

/-- Claim G.3 (unconditional): The published Akrami et al. (2026) 8-good instance admits the
explicit IMMX allocation `({1, 2}, {3, 7}, {0, 4, 5, 6})`: agents 0 and 2 receive at least
their MMS values (`77 = 77` and `126 ≥ 73`), and agent 1 is EFX-satisfied (`62 > 2, 6, 32, 59,
47, 57`). -/
theorem claim_akrami_has_immx :
    GameTheory.IsAllocationOn (Set.univ : Set (Fin 8)) akramiIMMXAlloc ∧
    IsIMMX (Set.univ : Set (Fin 8)) 3 akramiVals akramiIMMXAlloc := by
  refine ⟨akramiIMMXAlloc_isAlloc, ?_⟩
  obtain ⟨hm0, _, hm2⟩ := akramiVals_mms
  rw [isIMMX_iff]
  intro i
  fin_cases i
  · left
    simp only [Fin.zero_eta, akramiIMMXAlloc, tripleAlloc_zero, hm0]
    exact akrami_le_eval 0 _ 6 77 (setMask_eq_of_mem_iff _ 6 (by decide) fun g ↦ by
      fin_cases g <;> decide) (by decide)
  · right
    exact akramiIMMXAlloc_efx1
  · left
    simp only [Fin.reduceFinMk, akramiIMMXAlloc, tripleAlloc_two, hm2]
    exact akrami_le_eval 2 _ 113 73 (setMask_eq_of_mem_iff _ 113 (by decide) fun g ↦ by
      fin_cases g <;> decide) (by decide)

end AkramiVerification

end Papers.arxiv_2602_14668
