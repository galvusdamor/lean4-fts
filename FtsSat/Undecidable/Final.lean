/-
# Undecidability of back-inference (`Rect`) for regular languages

**Theorem** (`rect_undecidable`).  There are an alphabet `Fin K` and a relevance structure with
two factors such that back-inference of regular expressions is not decidable:
`¬ ComputablePred (fun r : RegularExpression (Fin K) => Rect rel r.matches')`.

Proof: a computable many-one reduction from Mathlib's halting problem
(`ComputablePred.halting_problem`).  For a code `c` and the fixed input `n` the machine `M₀`
(`Machine.lean`) halts on `inp (pair (encode c) n)` iff `c` halts on `n`; `LRE M₀ R₀`
(`Lang.lean`) admits back-inference iff `M₀` does not halt on `R₀`; and only a small part of
`LRE M₀ R₀` depends on `R₀`, computably (`computable_reduction`).
-/
import FtsSat.Undecidable.Machine
import FtsSat.Undecidable.RECode

set_option linter.unusedSectionVars false

namespace FTS.Undec

open Turing Turing.PartrecToTM2 RegularExpression Sym

/-! ## Relabelling -/

section Relabel

variable {α β ι : Type*}

theorem projR_map (rel : α → ι → Bool) (e : α ≃ β) (j : ι) (w : List α) :
    projR (fun b => rel (e.symm b)) j (w.map e) = (projR rel j w).map e := by
  induction w with
  | nil => rfl
  | cons a w ih => by_cases h : rel a j <;> simp [projR_cons, h, ih]

/-- Back-inference is invariant under renaming the labels. -/
theorem rect_map_iff (rel : α → ι → Bool) (e : α ≃ β) (L : Language α) :
    Rect (fun b => rel (e.symm b)) (Language.map e L) ↔ Rect rel L := by
  have hmem : ∀ w, w ∈ Language.map e L ↔ ∃ v ∈ L, v.map e = w := fun w => Iff.rfl
  have hinj : Function.Injective (List.map e) := List.map_injective_iff.2 e.injective
  constructor
  · intro h f hf
    obtain ⟨w, hw, hp⟩ := h (fun j => (f j).map e) fun j => (hmem _).2 ⟨f j, hf j, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (hmem w).1 hw
    exact ⟨v, hv, fun j => hinj (by rw [← projR_map, ← projR_map]; exact hp j)⟩
  · intro h f hf
    choose g hg hge using fun j => (hmem (f j)).1 (hf j)
    obtain ⟨v, hv, hp⟩ := h g hg
    refine ⟨v.map e, (hmem _).2 ⟨v, hv, rfl⟩, fun j => ?_⟩
    rw [projR_map, ← hge j, projR_map, hp j]

end Relabel

/-! ## The alphabet -/

/-- Cells of histories of `M₀`. -/
abbrev Sm := Sym Γ₀ Q₀

noncomputable instance : Fintype Q₀ := inferInstance

/-- Decidable equality on the tape alphabet (classical; only its existence matters). -/
noncomputable instance instDecEqΓ₀ : DecidableEq Γ₀ := Classical.decEq _

instance : Fintype Γ₀ := TM2to1.Γ'.fintype

/-- The label alphabet: cells on factor `false` and on factor `true`. -/
abbrev Alph := Sm ⊕ Sm

/-- Its size. -/
noncomputable def KK : ℕ := Fintype.card Alph

/-- Labels as numbers. -/
noncomputable def eK : Alph ≃ Fin KK := Fintype.equivFin Alph

/-- Relevance on `Fin KK`. -/
noncomputable def relK : Fin KK → Bool → Bool := fun i => rel2 (eK.symm i)

noncomputable instance : Primcodable Γ₀ := Primcodable.ofEquiv _ (Fintype.equivFin Γ₀)
noncomputable instance : Primcodable Γ' := Primcodable.ofEquiv _ (Fintype.equivFin Γ')
noncomputable instance : Primcodable Sm := Primcodable.ofEquiv _ (Fintype.equivFin Sm)

/-- First-factor letters as numbers. -/
noncomputable def κ : Sm → Fin KK := fun s => eK (Sum.inl s)

/-! ## The input-dependent part of `LRE` -/

/-- The fixed parts. -/
noncomputable def P₁ : RegularExpression (Fin KK) := (L1RE M₀ + L2RE).map eK
noncomputable def P₂ : RegularExpression (Fin KK) := (inY (univRE : RegularExpression Sm)).map eK
noncomputable def Bad₀ : RegularExpression (Fin KK) :=
  (1 + univRE * anyOf (· ≠ (sep : Sm))).map κ
noncomputable def Bad₂ : RegularExpression (Fin KK) :=
  ((1 + univRE * char (sep : Sm)) * starOf (fun s : Sm => s ≠ sep ∧ ¬ HaltP M₀ s) *
    char sep).map κ
noncomputable def Cells : RegularExpression (Fin KK) := (starOf (· ≠ (sep : Sm))).map κ
noncomputable def NP₀ : RegularExpression (Fin KK) := (NotPre (pl default : Sm) []).map κ

/-- The letter-dependent pieces (finite domains). -/
noncomputable def Ax (x : Γ₀) : RegularExpression (Fin KK) :=
  (anyOf (fun s : Sm => s ≠ sep ∧ s ≠ pl default ∧ s ≠ hd default x)).map κ
noncomputable def Bx (a : Γ₀) : RegularExpression (Fin KK) :=
  (anyOf (fun s : Sm => s ≠ sep ∧ s ≠ pl a)).map κ

/-- One step of the fold. -/
noncomputable def npStep (p : Γ₀ × RegularExpression (Fin KK)) : RegularExpression (Fin KK) :=
  1 + Bx p.1 * Cells + char (κ (pl p.1)) * p.2

/-- `NotPre` as a fold. -/
noncomputable def NPf (t : List Γ₀) : RegularExpression (Fin KK) :=
  t.foldr (fun a acc => npStep (a, acc)) NP₀

theorem notPre_map (t : List Γ₀) :
    (NotPre (pl default : Sm) (t.map pl)).map κ = NPf t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, NotPre, NPf, List.foldr_cons] at ih ⊢
    rw [← ih]
    rfl

/-- `LRE M₀ R` relabelled, as a function of the head and tail of `R`. -/
noncomputable def Φ (x : Γ₀) (t : List Γ₀) : RegularExpression (Fin KK) :=
  P₁ + (Bad₀ + star (char (κ (pl default))) * (1 + Ax x * Cells + char (κ (hd default x)) * NPf t) *
    char (κ sep) * (univRE : RegularExpression Sm).map κ + Bad₂) * P₂

theorem lre_map (R : List Γ₀) : (LRE M₀ R).map eK = Φ R.headI R.tail := by
  simp only [Φ, LRE, P₁, P₂, BadRE, PN, ← notPre_map]
  simp only [RegularExpression.map, inX, RegularExpression.map_map]
  rfl

/-! ## Computability -/

theorem primrec_Φ : Primrec₂ Φ := by
  have hstep : Primrec npStep :=
    primrec_plus.comp (primrec_plus.comp (Primrec.const _)
      (primrec_mul.comp ((Primrec.dom_finite Bx).comp Primrec.fst) (Primrec.const _)))
      (primrec_mul.comp ((Primrec.dom_finite (fun a : Γ₀ => char (κ (pl a)))).comp Primrec.fst)
        Primrec.snd)
  have hNPf : Primrec NPf :=
    Primrec.list_foldr (f := fun t : List Γ₀ => t) (g := fun _ => NP₀)
      (h := fun _ p => npStep p) Primrec.id (Primrec.const _) (hstep.comp Primrec.snd)
  refine Primrec₂.mk ?_
  refine primrec_plus.comp (Primrec.const _) (primrec_mul.comp ?_ (Primrec.const _))
  refine primrec_plus.comp (primrec_plus.comp (Primrec.const _) ?_) (Primrec.const _)
  refine primrec_mul.comp (primrec_mul.comp (primrec_mul.comp (Primrec.const _) ?_)
    (Primrec.const _)) (Primrec.const _)
  refine primrec_plus.comp (primrec_plus.comp (Primrec.const _)
    (primrec_mul.comp ((Primrec.dom_finite Ax).comp Primrec.fst) (Primrec.const _)))
    (primrec_mul.comp ((Primrec.dom_finite (fun x : Γ₀ => char (κ (hd default x)))).comp
      Primrec.fst) (hNPf.comp Primrec.snd))

/-- Binary digits, as used by `trNat`. -/
def bitsL : ℕ → List Γ'
  | 0 => []
  | n + 1 => (if (n + 1) % 2 = 1 then Γ'.bit1 else Γ'.bit0) :: bitsL ((n + 1) / 2)
decreasing_by omega

theorem bitsL_eq (n : ℕ) : bitsL n =
    if n = 0 then [] else (if n % 2 = 1 then Γ'.bit1 else Γ'.bit0) :: bitsL (n / 2) := by
  rcases n with _ | n
  · simp [bitsL]
  · rw [bitsL]; simp

theorem trNum_bit (b : Bool) (k : Num) :
    trNum (Num.bit b k) = if k = 0 ∧ b = false then [] else
      (if b then Γ'.bit1 else Γ'.bit0) :: trNum k := by
  cases b <;> cases k <;> rfl

theorem trNat_eq_bitsL (n : ℕ) : trNat n = bitsL n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [bitsL_eq]
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨b, k, rfl⟩ : ∃ b k, n = Nat.bit b k := ⟨n.testBit 0, n / 2, (Nat.bit_testBit_zero_shiftRight_one n).symm.trans (by simp [Nat.shiftRight_one])⟩
    have hk : Nat.bit b k / 2 = k := by cases b <;> simp [Nat.bit] <;> omega
    rw [hk, ← ih k (by cases b <;> simp [Nat.bit] at h ⊢ <;> omega)]
    simp only [trNat, ← Num.ofNat'_eq, Num.ofNat'_bit]
    rw [show cond b Num.bit1 Num.bit0 (Num.ofNat' k) = Num.bit b (Num.ofNat' k) from rfl, trNum_bit]
    rw [if_neg]
    · cases b <;> simp [Nat.bit] <;> omega
    · rintro ⟨hk0, rfl⟩
      apply h
      rw [show Num.ofNat' k = (k : Num) from Num.ofNat'_eq k] at hk0
      have : k = 0 := by exact_mod_cast hk0
      simp [this, Nat.bit]

theorem primrec_bitsL : Primrec bitsL := by
  have := Primrec.nat_strong_rec (fun (_ : Unit) n => bitsL n)
    (g := fun _ (l : List (List Γ')) =>
      some (if l.length = 0 then [] else
        (if l.length % 2 = 1 then Γ'.bit1 else Γ'.bit0) :: (l[l.length / 2]?).getD []))
    ?_ ?_
  · exact this.comp (Primrec.const ()) Primrec.id
  · refine Primrec₂.mk (Primrec.option_some.comp ?_)
    refine Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const _) (Primrec.list_cons.comp ?_ ?_)
    · exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.list_length.comp
        Primrec.snd) (Primrec.const 2)) (Primrec.const 1)) (Primrec.const _) (Primrec.const _)
    · exact Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd
        (Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2)))
        (Primrec.const _)
  · intro _ n
    simp only [List.length_map, List.length_range]
    rw [bitsL_eq n]
    by_cases h : n = 0
    · simp [h]
    · simp only [h, if_false, Option.some.injEq]
      congr 1
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      rfl

/-- A tape cell holding `a` on the main stack. -/
def cellOf (a : Γ') : Γ₀ := (false, Function.update (fun _ => none) K'.main (some a))

/-- Mark a cell as the head position. -/
def headOf (x : Γ₀) : Γ₀ := (true, x.2)

theorem primrec_inp : Primrec inp := by
  have h1 : Primrec fun m : ℕ => trList [m] := by
    have : (fun m : ℕ => trList [m]) = fun m => bitsL m ++ [Γ'.cons] := by
      funext m; simp [trList, trNat_eq_bitsL]
    rw [this]
    exact Primrec.list_append.comp primrec_bitsL (Primrec.const _)
  have h2 : Primrec fun L : List Γ' => TM2to1.trInit (Γ := fun _ => Γ') K'.main L := by
    have e : (fun L : List Γ' => TM2to1.trInit (Γ := fun _ => Γ') K'.main L) =
        fun L => headOf ((L.reverse.map cellOf).headI) :: (L.reverse.map cellOf).tail := by
      funext L; rfl
    rw [e]
    have hL' : Primrec fun L : List Γ' => L.reverse.map cellOf :=
      Primrec.list_map Primrec.list_reverse ((Primrec.dom_finite cellOf).comp Primrec.snd)
    exact Primrec.list_cons.comp ((Primrec.dom_finite headOf).comp (Primrec.list_headI.comp hL'))
      (Primrec.list_tail.comp hL')
  exact h2.comp h1

theorem computable_reduction (n : ℕ) :
    Computable fun c : Nat.Partrec.Code => (LRE M₀ (inp (Nat.pair (Encodable.encode c) n))).map eK := by
  have : (fun c : Nat.Partrec.Code => (LRE M₀ (inp (Nat.pair (Encodable.encode c) n))).map eK) =
      fun c => Φ (inp (Nat.pair (Encodable.encode c) n)).headI
        (inp (Nat.pair (Encodable.encode c) n)).tail := by
    funext c; exact lre_map _
  rw [this]
  have hi : Primrec fun c : Nat.Partrec.Code => inp (Nat.pair (Encodable.encode c) n) :=
    primrec_inp.comp (Primrec₂.natPair.comp Primrec.encode (Primrec.const n))
  exact (primrec_Φ.comp (Primrec.list_headI.comp hi) (Primrec.list_tail.comp hi)).to_comp

/-! ## The theorem -/

theorem rect_reduction (c : Nat.Partrec.Code) (n : ℕ) :
    Rect relK ((LRE M₀ (inp (Nat.pair (Encodable.encode c) n))).map eK).matches' ↔
      ¬ (Nat.Partrec.Code.eval c n).Dom := by
  rw [matches'_map, show relK = fun i => rel2 (eK.symm i) from rfl, rect_map_iff,
    rect_iff_not_halts, halts_iff]
  simp

/-- **Back-inference (`Rect`) is undecidable for regular languages**, already for two factors. -/
theorem rect_undecidable :
    ∃ (K : ℕ) (rel : Fin K → Bool → Bool),
      ¬ ComputablePred fun r : RegularExpression (Fin K) => Rect rel r.matches' := by
  refine ⟨KK, relK, fun h => ?_⟩
  have h' : ComputablePred fun c : Nat.Partrec.Code => ¬ (Nat.Partrec.Code.eval c 0).Dom := by
    obtain ⟨f, hf, e⟩ := ComputablePred.computable_iff.1 h
    refine ComputablePred.computable_iff.2 ⟨fun c => f ((LRE M₀ (inp (Nat.pair
      (Encodable.encode c) 0))).map eK), hf.comp (computable_reduction 0), ?_⟩
    funext c
    rw [← rect_reduction c 0]
    exact congrFun e _
  exact ComputablePred.halting_problem 0 (by simpa using h'.not)

end FTS.Undec
