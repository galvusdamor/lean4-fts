/-
# Regular expressions over `Fin K` as a denumerable (hence primcodable) type

A bijection `RegularExpression (Fin K) ≃ ℕ` (`encodeRE`, `decodeRE`), so that decision problems on
regular expressions can be stated with `ComputablePred`, and the constructors are primitive
recursive.
-/
import Mathlib.Computability.RegularExpressions
import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Equiv.Nat

namespace FTS.Undec

open RegularExpression

variable {K : ℕ}

/-- Encoding: `0`, `1`, letters `2 .. K+1`, then `star`, `plus`, `comp` by residue mod 3. -/
def encodeRE : RegularExpression (Fin K) → ℕ
  | .zero => 0
  | .epsilon => 1
  | .char a => 2 + a.val
  | .star r => K + 2 + 3 * encodeRE r
  | .plus r s => K + 2 + (3 * Nat.pair (encodeRE r) (encodeRE s) + 1)
  | .comp r s => K + 2 + (3 * Nat.pair (encodeRE r) (encodeRE s) + 2)

/-- Decoding (inverse of `encodeRE`). -/
def decodeRE (n : ℕ) : RegularExpression (Fin K) :=
  if h : n < 2 then (if n = 0 then zero else epsilon)
  else if h' : n < K + 2 then char ⟨n - 2, by omega⟩
  else
    let m := (n - (K + 2)) / 3
    if (n - (K + 2)) % 3 = 0 then star (decodeRE m)
    else if (n - (K + 2)) % 3 = 1 then plus (decodeRE m.unpair.1) (decodeRE m.unpair.2)
    else comp (decodeRE m.unpair.1) (decodeRE m.unpair.2)
termination_by n
decreasing_by
  all_goals first
    | omega
    | (have := Nat.unpair_left_le ((n - (K + 2)) / 3); omega)
    | (have := Nat.unpair_right_le ((n - (K + 2)) / 3); omega)

theorem decodeRE_zero : decodeRE (K := K) 0 = zero := by
  rw [decodeRE]; simp

theorem decodeRE_one : decodeRE (K := K) 1 = epsilon := by
  rw [decodeRE]; simp

theorem decodeRE_char (i : ℕ) (hi : i < K) : decodeRE (K := K) (2 + i) = char ⟨i, hi⟩ := by
  rw [decodeRE]
  split_ifs <;> first | omega | (congr 1; ext; simp)

theorem decodeRE_star (m : ℕ) : decodeRE (K := K) (K + 2 + 3 * m) = star (decodeRE m) := by
  have hq : (K + 2 + 3 * m - (K + 2)) / 3 = m := by omega
  rw [decodeRE]
  split_ifs with h1 h2 h3 <;> first | omega | simp only [hq]

theorem decodeRE_plus (m : ℕ) : decodeRE (K := K) (K + 2 + (3 * m + 1)) =
    plus (decodeRE m.unpair.1) (decodeRE m.unpair.2) := by
  have hq : (K + 2 + (3 * m + 1) - (K + 2)) / 3 = m := by omega
  rw [decodeRE]
  split_ifs with h1 h2 h3 h4 <;> first | omega | simp only [hq]

theorem decodeRE_comp (m : ℕ) : decodeRE (K := K) (K + 2 + (3 * m + 2)) =
    comp (decodeRE m.unpair.1) (decodeRE m.unpair.2) := by
  have hq : (K + 2 + (3 * m + 2) - (K + 2)) / 3 = m := by omega
  rw [decodeRE]
  split_ifs with h1 h2 h3 h4 <;> first | omega | simp only [hq]

theorem decode_encodeRE : ∀ r : RegularExpression (Fin K), decodeRE (encodeRE r) = r
  | .zero => decodeRE_zero
  | .epsilon => decodeRE_one
  | .char a => by
    show decodeRE (2 + a.val) = _
    rw [decodeRE_char a.val a.isLt]
  | .star r => by
    show decodeRE (K + 2 + 3 * encodeRE r) = _
    rw [decodeRE_star, decode_encodeRE r]
  | .plus r s => by
    show decodeRE (K + 2 + (3 * Nat.pair (encodeRE r) (encodeRE s) + 1)) = _
    rw [decodeRE_plus, Nat.unpair_pair, decode_encodeRE r, decode_encodeRE s]
  | .comp r s => by
    show decodeRE (K + 2 + (3 * Nat.pair (encodeRE r) (encodeRE s) + 2)) = _
    rw [decodeRE_comp, Nat.unpair_pair, decode_encodeRE r, decode_encodeRE s]

theorem encode_decodeRE (n : ℕ) : encodeRE (decodeRE (K := K) n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [decodeRE]
  by_cases h : n < 2
  · rw [dif_pos h]
    split_ifs with h0
    · simp [encodeRE, h0]
    · simp [encodeRE]; omega
  · rw [dif_neg h]
    by_cases h' : n < K + 2
    · rw [dif_pos h']
      simp [encodeRE]; omega
    · rw [dif_neg h']
      have hm : (n - (K + 2)) / 3 < n := by omega
      have h1 := Nat.unpair_left_le ((n - (K + 2)) / 3)
      have h2 := Nat.unpair_right_le ((n - (K + 2)) / 3)
      split_ifs with h3 h4
      · simp only [encodeRE]
        rw [ih _ hm]; omega
      · simp only [encodeRE]
        rw [ih _ (by omega), ih _ (by omega), Nat.pair_unpair]; omega
      · simp only [encodeRE]
        rw [ih _ (by omega), ih _ (by omega), Nat.pair_unpair]; omega

/-- The bijection with `ℕ`. -/
def equivRE : RegularExpression (Fin K) ≃ ℕ :=
  ⟨encodeRE, decodeRE, decode_encodeRE, encode_decodeRE⟩

instance : Denumerable (RegularExpression (Fin K)) := Denumerable.mk' equivRE

theorem encode_eq (r : RegularExpression (Fin K)) : Encodable.encode r = encodeRE r := rfl

theorem primrec_plus : Primrec₂ (fun r s : RegularExpression (Fin K) => r + s) := by
  rw [← Primrec₂.encode_iff]
  have : (fun r s : RegularExpression (Fin K) => Encodable.encode (r + s)) =
      fun (r s : RegularExpression (Fin K)) => K + 2 + (3 * Nat.pair (Encodable.encode r) (Encodable.encode s) + 1) := rfl
  rw [this]
  exact Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.const _) (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
      (Primrec.encode.comp Primrec.snd))) (Primrec.const _))

theorem primrec_mul : Primrec₂ (fun r s : RegularExpression (Fin K) => r * s) := by
  rw [← Primrec₂.encode_iff]
  have : (fun r s : RegularExpression (Fin K) => Encodable.encode (r * s)) =
      fun (r s : RegularExpression (Fin K)) => K + 2 + (3 * Nat.pair (Encodable.encode r) (Encodable.encode s) + 2) := rfl
  rw [this]
  exact Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.const _) (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
      (Primrec.encode.comp Primrec.snd))) (Primrec.const _))

theorem primrec_star : Primrec (fun r : RegularExpression (Fin K) => star r) := by
  rw [← Primrec.encode_iff]
  have : (fun r : RegularExpression (Fin K) => Encodable.encode (star r)) =
      fun (r : RegularExpression (Fin K)) => K + 2 + 3 * Encodable.encode r := rfl
  rw [this]
  exact Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const _)
    Primrec.encode)

theorem primrec_char : Primrec (fun a : Fin K => (char a : RegularExpression (Fin K))) :=
  Primrec.dom_finite _

end FTS.Undec
