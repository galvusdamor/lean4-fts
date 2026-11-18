/-
# A regular language whose back-inference encodes halting

For a TM0 machine `M` with finite state and tape alphabets and an input `R₀` we build a regular
expression `LRE M R₀` over `Sym ⊕ Sym` (two factors: `inl` and `inr` letters) whose profile
relation is exactly the complement of the solution relation `Sol M R₀` of `History.lean`:

* `L1RE`: `z ≠ gW w` -- the shuffle of the common prefix followed by a tail on one side, or a
  shuffle with a bad window of the local rule;
* `L2RE`: `w = c₀ sep w'` and `z` is not `w'` followed by one block -- first block of `w` alone,
  then the shuffle of the common prefix of `w'` and `z`, then a difference;
* `L3RE`: `w` is not a good history -- `BadRE` (empty / not ending in a separator, first block
  not a padded initial block, last block without a halting head) followed by any `z`.

Main result: `rect_iff_not_halts`.
-/
import FtsSat.Undecidable.History
import FtsSat.Undecidable.Profile
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.TakeWhile

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FTS.Undec

open Turing RegularExpression

/-! ## Helpers -/

section Helpers

variable {α : Type*}

/-- Sum of a list of regular expressions. -/
def sumRE : List (RegularExpression α) → RegularExpression α
  | [] => 0
  | r :: rs => r + sumRE rs

theorem mem_sumRE {u : List α} :
    ∀ rs : List (RegularExpression α), u ∈ (sumRE rs).matches' ↔ ∃ r ∈ rs, u ∈ r.matches'
  | [] => by simp [sumRE, matches'_zero, Language.notMem_zero]
  | r :: rs => by
    simp only [sumRE, matches'_add, Language.mem_add, mem_sumRE rs, List.mem_cons]
    constructor
    · rintro (h | ⟨r', hr', h⟩)
      · exact ⟨r, Or.inl rfl, h⟩
      · exact ⟨r', Or.inr hr', h⟩
    · rintro ⟨r', rfl | hr', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨r', hr', h⟩

theorem mem_mul_re {r s : RegularExpression α} {u : List α} :
    u ∈ (r * s).matches' ↔ ∃ a ∈ r.matches', ∃ b ∈ s.matches', a ++ b = u := by
  rw [matches'_mul, Language.mem_mul]

theorem mem_add_re {r s : RegularExpression α} {u : List α} :
    u ∈ (r + s).matches' ↔ u ∈ r.matches' ∨ u ∈ s.matches' := by
  rw [matches'_add, Language.mem_add]

theorem mem_one_re {u : List α} : u ∈ (1 : RegularExpression α).matches' ↔ u = [] := by
  rw [matches'_epsilon, Language.mem_one]

theorem mem_char_re {a : α} {u : List α} : u ∈ (char a).matches' ↔ u = [a] := by
  rw [matches'_char]; rfl

variable [Fintype α]

/-- All letters satisfying `P`. -/
noncomputable def anyOf (P : α → Prop) [DecidablePred P] : RegularExpression α :=
  sumRE ((Finset.univ.filter P).toList.map char)

theorem mem_anyOf {P : α → Prop} [DecidablePred P] {u : List α} :
    u ∈ (anyOf P).matches' ↔ ∃ a, P a ∧ u = [a] := by
  simp only [anyOf, mem_sumRE, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ha, mem_char_re.1 h⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨char a, ⟨a, ha, rfl⟩, mem_char_re.2 rfl⟩

/-- All words whose letters satisfy `P`. -/
noncomputable def starOf (P : α → Prop) [DecidablePred P] : RegularExpression α := star (anyOf P)

theorem mem_starOf {P : α → Prop} [DecidablePred P] {u : List α} :
    u ∈ (starOf P).matches' ↔ ∀ a ∈ u, P a := by
  simp only [starOf, matches'_star, Language.mem_kstar]
  constructor
  · rintro ⟨S, rfl, hS⟩ a ha
    obtain ⟨y, hy, hay⟩ := List.mem_flatten.1 ha
    obtain ⟨b, hb, rfl⟩ := mem_anyOf.1 (hS y hy)
    rw [List.mem_singleton.1 hay]; exact hb
  · intro h
    refine ⟨u.map (fun a => [a]), ?_, fun y hy => ?_⟩
    · induction u with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, List.flatten_cons, List.singleton_append]
        exact congrArg (a :: ·) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact mem_anyOf.2 ⟨a, h a ha, rfl⟩

/-- All words. -/
noncomputable def univRE : RegularExpression α := starOf (fun _ => True)

theorem mem_univRE (u : List α) : u ∈ (univRE : RegularExpression α).matches' :=
  mem_starOf.2 fun _ _ => trivial

end Helpers

/-! ## Shuffles and one-sided words -/

section Shuffle

variable {A : Type*}

/-- Perfect shuffle of a list of pairs. -/
def sh (p : List (A × A)) : List (A ⊕ A) := p.flatMap fun q => [Sum.inl q.1, Sum.inr q.2]

@[simp] theorem sh_nil : sh ([] : List (A × A)) = [] := rfl
@[simp] theorem sh_cons (q : A × A) (p : List (A × A)) :
    sh (q :: p) = Sum.inl q.1 :: Sum.inr q.2 :: sh p := rfl
@[simp] theorem sh_append (p p' : List (A × A)) : sh (p ++ p') = sh p ++ sh p' := by
  simp [sh]
@[simp] theorem xs_sh (p : List (A × A)) : xs (sh p) = p.map Prod.fst := by
  induction p <;> simp_all
@[simp] theorem ys_sh (p : List (A × A)) : ys (sh p) = p.map Prod.snd := by
  induction p <;> simp_all

/-- Regular expressions over pairs, read as shuffles. -/
def shRE : RegularExpression (A × A) → RegularExpression (A ⊕ A)
  | 0 => 0
  | 1 => 1
  | char q => char (Sum.inl q.1) * char (Sum.inr q.2)
  | r + s => shRE r + shRE s
  | r * s => shRE r * shRE s
  | RegularExpression.star r => RegularExpression.star (shRE r)

theorem mem_shRE {u : List (A ⊕ A)} :
    ∀ r : RegularExpression (A × A), u ∈ (shRE r).matches' ↔ ∃ p ∈ r.matches', u = sh p
  | 0 => by simp [shRE, matches'_zero, Language.notMem_zero]
  | 1 => by
    simp only [shRE, matches'_epsilon, Language.mem_one]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨p, rfl, rfl⟩; rfl
  | char q => by
    simp only [shRE, mem_mul_re, mem_char_re, matches'_char]
    constructor
    · rintro ⟨a, rfl, b, rfl, rfl⟩; exact ⟨[q], rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rw [show p = [q] from hp]
      exact ⟨_, rfl, _, rfl, rfl⟩
  | r + s => by
    simp only [shRE, mem_add_re, mem_shRE r, mem_shRE s]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, Or.inl hp, rfl⟩
      · exact ⟨p, Or.inr hp, rfl⟩
    · rintro ⟨p, hp | hp, rfl⟩
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨p, hp, rfl⟩
  | r * s => by
    simp only [shRE, mem_mul_re, mem_shRE r, mem_shRE s]
    constructor
    · rintro ⟨a, ⟨p, hp, rfl⟩, b, ⟨p', hp', rfl⟩, rfl⟩
      exact ⟨p ++ p', ⟨p, hp, p', hp', rfl⟩, by simp⟩
    · rintro ⟨_, ⟨p, hp, p', hp', rfl⟩, rfl⟩
      exact ⟨sh p, ⟨p, hp, rfl⟩, sh p', ⟨p', hp', rfl⟩, by simp⟩
  | RegularExpression.star r => by
    simp only [shRE, matches'_star, Language.mem_kstar]
    constructor
    · rintro ⟨S, rfl, hS⟩
      induction S with
      | nil => exact ⟨[], ⟨[], rfl, by simp⟩, rfl⟩
      | cons y S ih =>
        obtain ⟨p, hp, rfl⟩ := (mem_shRE r).1 (hS y (List.mem_cons_self ..))
        obtain ⟨p', ⟨P, rfl, hP⟩, e⟩ := ih fun y hy => hS y (List.mem_cons_of_mem _ hy)
        refine ⟨p ++ P.flatten, ⟨p :: P, rfl, ?_⟩, by simp [e]⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hp
        · exact hP y hy
    · rintro ⟨_, ⟨P, rfl, hP⟩, rfl⟩
      refine ⟨P.map sh, ?_, ?_⟩
      · induction P with
        | nil => rfl
        | cons p P ih => simp [ih fun y hy => hP y (List.mem_cons_of_mem _ hy)]
      · intro y hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact (mem_shRE r).2 ⟨p, hP p hp, rfl⟩

/-- A regular expression on the first factor. -/
def inX (r : RegularExpression A) : RegularExpression (A ⊕ A) := r.map Sum.inl

/-- A regular expression on the second factor. -/
def inY (r : RegularExpression A) : RegularExpression (A ⊕ A) := r.map Sum.inr

theorem mem_inX {r : RegularExpression A} {u : List (A ⊕ A)} :
    u ∈ (inX r).matches' ↔ ∃ w ∈ r.matches', u = w.map Sum.inl := by
  rw [inX, matches'_map]
  exact ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩, fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩⟩

theorem mem_inY {r : RegularExpression A} {u : List (A ⊕ A)} :
    u ∈ (inY r).matches' ↔ ∃ w ∈ r.matches', u = w.map Sum.inr := by
  rw [inY, matches'_map]
  exact ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩, fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩⟩

end Shuffle

/-! ## The machine-dependent languages -/

open Sym

instance {Γ Λ : Type*} : Inhabited (Sym Γ Λ) := ⟨sep⟩

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] [Fintype Γ] [Fintype Λ] [DecidableEq Γ]
  [DecidableEq Λ]

instance : Fintype (Sym Γ Λ) :=
  Fintype.ofEquiv (Γ ⊕ (Λ × Γ) ⊕ Unit)
    { toFun := fun x => match x with
        | Sum.inl a => pl a
        | Sum.inr (Sum.inl (q, a)) => hd q a
        | Sum.inr (Sum.inr ()) => sep
      invFun := fun s => match s with
        | pl a => Sum.inl a
        | hd q a => Sum.inr (Sum.inl (q, a))
        | sep => Sum.inr (Sum.inr ())
      left_inv := fun x => by rcases x with a | (⟨q, a⟩ | ⟨⟩) <;> rfl
      right_inv := fun s => by cases s <;> rfl }

variable (M : TM0.Machine Γ Λ)

/-! ### `z ≠ gW w` -/

section L1

variable {M}

/-- The local rule holds at every position of a pair word (left neighbour `o`). -/
def okFrom (o : Option (Sym Γ Λ)) : List (Sym Γ Λ × Sym Γ Λ) → Prop
  | [] => True
  | [q] => q.2 = rule M o q.1 none
  | q :: q' :: r => q.2 = rule M o q.1 (some q'.1) ∧ okFrom (some q.1) (q' :: r)

theorem okFrom_iff : ∀ (o : Option (Sym Γ Λ)) (p : List (Sym Γ Λ × Sym Γ Λ)),
    okFrom (M := M) o p ↔ p.map Prod.snd = slide M o (p.map Prod.fst) none
  | o, [] => by simp [okFrom, slide]
  | o, [q] => by simp [okFrom, slide]
  | o, q :: q' :: r => by
    rw [okFrom, okFrom_iff (some q.1) (q' :: r)]
    simp [slide]

theorem okFrom_tail {o : Option (Sym Γ Λ)} {q : Sym Γ Λ × Sym Γ Λ}
    {v : List (Sym Γ Λ × Sym Γ Λ)} (h : okFrom (M := M) o (q :: v)) : okFrom (M := M) (some q.1) v := by
  cases v with
  | nil => trivial
  | cons q' v => exact h.2

variable (M)

/-- Bad first window (left neighbour `o`). -/
noncomputable def W (o : Option (Sym Γ Λ)) : RegularExpression (Sym Γ Λ × Sym Γ Λ) :=
  anyOf (fun q : Sym Γ Λ × Sym Γ Λ => q.2 ≠ rule M o q.1 none) +
    sumRE ((Finset.univ.filter (fun q : (Sym Γ Λ × Sym Γ Λ) × (Sym Γ Λ × Sym Γ Λ) =>
      q.1.2 ≠ rule M o q.1.1 (some q.2.1))).toList.map
        (fun q => char q.1 * char q.2 * univRE))

variable {M}

theorem mem_W {o : Option (Sym Γ Λ)} {v : List (Sym Γ Λ × Sym Γ Λ)} :
    v ∈ (W M o).matches' ↔ (∃ q, v = [q] ∧ q.2 ≠ rule M o q.1 none) ∨
      (∃ q q' r, v = q :: q' :: r ∧ q.2 ≠ rule M o q.1 (some q'.1)) := by
  simp only [W, mem_add_re, mem_anyOf, mem_sumRE, List.mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨_, ⟨⟨q, q'⟩, hq, rfl⟩, h⟩)
    · exact Or.inl ⟨q, rfl, hq⟩
    · obtain ⟨a, ha, r, -, rfl⟩ := mem_mul_re.1 h
      obtain ⟨a, ha', b, hb, rfl⟩ := mem_mul_re.1 ha
      rw [mem_char_re.1 ha', mem_char_re.1 hb]
      exact Or.inr ⟨q, q', r, rfl, hq⟩
  · rintro (⟨q, rfl, hq⟩ | ⟨q, q', r, rfl, hq⟩)
    · exact Or.inl ⟨q, hq, rfl⟩
    · refine Or.inr ⟨_, ⟨(q, q'), hq, rfl⟩, ?_⟩
      exact mem_mul_re.2 ⟨[q, q'], mem_mul_re.2 ⟨[q], rfl, [q'], rfl, rfl⟩, r, mem_univRE r, rfl⟩

theorem not_okFrom_of_mem_W {o : Option (Sym Γ Λ)} {v : List (Sym Γ Λ × Sym Γ Λ)}
    (h : v ∈ (W M o).matches') : ¬ okFrom (M := M) o v := by
  rcases mem_W.1 h with ⟨q, rfl, hq⟩ | ⟨q, q', r, rfl, hq⟩
  · exact hq
  · exact fun h' => hq h'.1

variable (M)

/-- Some window is bad. -/
noncomputable def MisRE : RegularExpression (Sym Γ Λ × Sym Γ Λ) :=
  W M none + univRE * sumRE ((Finset.univ : Finset (Sym Γ Λ × Sym Γ Λ)).toList.map
    (fun q₀ => char q₀ * W M (some q₀.1)))

variable {M}

theorem mem_MisRE {p : List (Sym Γ Λ × Sym Γ Λ)} :
    p ∈ (MisRE M).matches' ↔ p ∈ (W M none).matches' ∨
      ∃ s q₀ v, p = s ++ q₀ :: v ∧ v ∈ (W M (some q₀.1)).matches' := by
  simp only [MisRE, mem_add_re, mem_mul_re, mem_sumRE, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨s, -, _, ⟨_, ⟨q₀, rfl⟩, h⟩, rfl⟩)
    · exact Or.inl h
    · obtain ⟨a, ha, v, hv, rfl⟩ := mem_mul_re.1 h
      rw [mem_char_re.1 ha]
      exact Or.inr ⟨s, q₀, v, rfl, hv⟩
  · rintro (h | ⟨s, q₀, v, rfl, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, mem_univRE s, _, ⟨_, ⟨q₀, rfl⟩, mem_mul_re.2 ⟨[q₀], rfl, v, hv, rfl⟩⟩, rfl⟩

theorem not_okFrom_iff : ∀ (o : Option (Sym Γ Λ)) (p : List (Sym Γ Λ × Sym Γ Λ)),
    ¬ okFrom (M := M) o p ↔ p ∈ (W M o).matches' ∨
      ∃ s q₀ v, p = s ++ q₀ :: v ∧ v ∈ (W M (some q₀.1)).matches'
  | o, [] => by
    simp only [okFrom, not_true_eq_false, false_iff, not_or]
    refine ⟨fun h => by rcases mem_W.1 h with ⟨q, h, -⟩ | ⟨q, q', r, h, -⟩ <;> simp at h, ?_⟩
    rintro ⟨s, q₀, v, h, -⟩; simp at h
  | o, [q] => by
    constructor
    · intro h; exact Or.inl (mem_W.2 (Or.inl ⟨q, rfl, h⟩))
    · rintro (h | ⟨s, q₀, v, e, hv⟩)
      · exact not_okFrom_of_mem_W h
      · intro _
        cases s with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rcases mem_W.1 hv with ⟨q, h, -⟩ | ⟨q, q', r, h, -⟩ <;> simp at h
        | cons a s => simp at e
  | o, q :: q' :: r => by
    constructor
    · intro h
      by_cases h1 : q.2 = rule M o q.1 (some q'.1)
      · have h2 : ¬ okFrom (M := M) (some q.1) (q' :: r) := fun h2 => h ⟨h1, h2⟩
        rcases (not_okFrom_iff (some q.1) (q' :: r)).1 h2 with h3 | ⟨s, q₀, v, e, hv⟩
        · exact Or.inr ⟨[], q, q' :: r, rfl, h3⟩
        · exact Or.inr ⟨q :: s, q₀, v, by rw [e]; rfl, hv⟩
      · exact Or.inl (mem_W.2 (Or.inr ⟨q, q', r, rfl, h1⟩))
    · rintro (h | ⟨s, q₀, v, e, hv⟩)
      · exact not_okFrom_of_mem_W h
      · intro hok
        have key : ∀ (s : List (Sym Γ Λ × Sym Γ Λ)) (o : Option (Sym Γ Λ)),
            okFrom (M := M) o (s ++ q₀ :: v) → okFrom (M := M) (some q₀.1) v := by
          intro s
          induction s with
          | nil => intro o h; exact okFrom_tail h
          | cons a s ih => intro o h; exact ih _ (okFrom_tail h)
        exact not_okFrom_of_mem_W hv (key s o (e ▸ hok))

variable (M)

/-- Pairs `(w, z)` with `z ≠ gW w`. -/
noncomputable def L1RE : RegularExpression (Sym Γ Λ ⊕ Sym Γ Λ) :=
  shRE univRE * (inX (anyOf (fun _ => True) * univRE) + inY (anyOf (fun _ => True) * univRE)) +
    shRE (MisRE M)

variable {M}

theorem mem_nonempty_univ {t : List (Sym Γ Λ)} :
    t ∈ (anyOf (fun _ : Sym Γ Λ => True) * univRE).matches' ↔ t ≠ [] := by
  rw [mem_mul_re]
  constructor
  · rintro ⟨a, ha, b, -, rfl⟩
    obtain ⟨x, -, rfl⟩ := mem_anyOf.1 ha
    simp
  · intro h
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h
    exact ⟨[x], mem_anyOf.2 ⟨x, trivial, rfl⟩, t, mem_univRE t, rfl⟩

theorem prof_L1 (w z : List (Sym Γ Λ)) :
    (∃ u ∈ (L1RE M).matches', xs u = w ∧ ys u = z) ↔ z ≠ gW M w := by
  constructor
  · rintro ⟨u, hu, rfl, rfl⟩
    rcases mem_add_re.1 hu with hu | hu
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul_re.1 hu
      obtain ⟨p, -, rfl⟩ := (mem_shRE _).1 ha
      intro e
      have hl := congrArg List.length e
      rw [gW, length_slide] at hl
      rcases mem_add_re.1 hb with hb | hb
      · obtain ⟨t, ht, rfl⟩ := mem_inX.1 hb
        have := mem_nonempty_univ.1 ht
        apply this
        simp at hl
        first | exact hl | exact List.length_eq_zero_iff.1 (by omega) | simpa using hl
      · obtain ⟨t, ht, rfl⟩ := mem_inY.1 hb
        have := mem_nonempty_univ.1 ht
        apply this
        simp at hl
        first | exact hl | exact List.length_eq_zero_iff.1 (by omega) | simpa using hl
    · obtain ⟨p, hp, rfl⟩ := (mem_shRE _).1 hu
      rw [xs_sh, ys_sh]
      intro e
      exact (not_okFrom_iff none p).2 (mem_MisRE.1 hp) ((okFrom_iff none p).2 e)
  · intro hne
    rcases lt_trichotomy z.length w.length with hlt | heq | hgt
    · refine ⟨sh (List.zip (w.take z.length) z) ++ (w.drop z.length).map Sum.inl, ?_, ?_, ?_⟩
      · refine mem_add_re.2 (Or.inl (mem_mul_re.2 ⟨_, (mem_shRE _).2 ⟨_, mem_univRE _, rfl⟩, _,
          mem_add_re.2 (Or.inl (mem_inX.2 ⟨_, mem_nonempty_univ.2 ?_, rfl⟩)), rfl⟩))
        simp; omega
      · rw [xs_append, xs_sh, xs_map_inl, List.map_fst_zip (by simp only [List.length_take]; omega), List.take_append_drop]
      · rw [ys_append, ys_sh, ys_map_inl, List.map_snd_zip (by simp only [List.length_take]; omega), List.append_nil]
    · refine ⟨sh (List.zip w z), mem_add_re.2 (Or.inr ((mem_shRE _).2 ⟨_, ?_, rfl⟩)), ?_, ?_⟩
      · refine mem_MisRE.2 ((not_okFrom_iff none _).1 fun h => hne ?_)
        have := (okFrom_iff none _).1 h
        rwa [List.map_snd_zip (by omega), List.map_fst_zip (by omega)] at this
      · simp [List.map_fst_zip (by omega : w.length ≤ z.length)]
      · simp [List.map_snd_zip (by omega : z.length ≤ w.length)]
    · refine ⟨sh (List.zip w (z.take w.length)) ++ (z.drop w.length).map Sum.inr, ?_, ?_, ?_⟩
      · refine mem_add_re.2 (Or.inl (mem_mul_re.2 ⟨_, (mem_shRE _).2 ⟨_, mem_univRE _, rfl⟩, _,
          mem_add_re.2 (Or.inr (mem_inY.2 ⟨_, mem_nonempty_univ.2 ?_, rfl⟩)), rfl⟩))
        simp; omega
      · rw [xs_append, xs_sh, xs_map_inr, List.map_fst_zip (by simp only [List.length_take]; omega), List.append_nil]
      · rw [ys_append, ys_sh, ys_map_inr, List.map_snd_zip (by simp only [List.length_take]; omega), List.take_append_drop]

end L1

/-! ### `z` is not `w'` followed by one block -/

section L2

/-- Nonempty words ending with the only separator. -/
noncomputable def NotBlock : RegularExpression (Sym Γ Λ) :=
  1 + univRE * anyOf (· ≠ sep) + univRE * char sep * anyOf (fun _ => True) * univRE

theorem mem_NotBlock {v : List (Sym Γ Λ)} :
    v ∈ (NotBlock (Γ := Γ) (Λ := Λ)).matches' ↔ ¬ ∃ u, sep ∉ u ∧ v = u ++ [sep] := by
  simp only [NotBlock, mem_add_re, mem_one_re, mem_mul_re, mem_anyOf, mem_char_re]
  constructor
  · rintro ((rfl | ⟨s, -, _, ⟨a, ha, rfl⟩, rfl⟩) | ⟨_, ⟨_, ⟨s, -, _, rfl, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩,
      t, -, rfl⟩) ⟨u, hu, e⟩
    · simp at e
    · have := congrArg List.getLast? e
      simp at this
      exact ha this
    · -- the separator inside cannot be the last letter
      have e' : s ++ sep :: (b :: t) = u ++ [sep] := by first | simpa using e | simpa using e.symm
      have hdl := congrArg List.dropLast e'
      rw [List.dropLast_concat] at hdl
      apply hu
      rw [← hdl, List.dropLast_append_of_ne_nil (by simp)]
      simp
  · intro h
    rcases List.eq_nil_or_concat v with rfl | ⟨v', a, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · by_cases ha : a = sep
      · subst ha
        have : sep ∈ v' := by
          by_contra hv
          exact h ⟨v', hv, List.concat_eq_append ..⟩
        obtain ⟨s, t, rfl⟩ := List.append_of_mem this
        refine Or.inr ⟨s ++ [sep] ++ [(t ++ [sep]).headI], ⟨s ++ [sep], ⟨s, mem_univRE s, [sep], rfl, rfl⟩,
          [(t ++ [sep]).headI], ⟨(t ++ [sep]).headI, trivial, rfl⟩, rfl⟩, (t ++ [sep]).tail,
          mem_univRE _, ?_⟩
        cases t with
        | nil => simp
        | cons x t => simp
      · exact Or.inl (Or.inr ⟨v', mem_univRE _, [a], ⟨a, ha, rfl⟩, (List.concat_eq_append ..).symm⟩)

/-- Pairs `(c₀ sep w', z)` where `z` is not `w'` followed by one block. -/
noncomputable def L2RE : RegularExpression (Sym Γ Λ ⊕ Sym Γ Λ) :=
  inX (starOf (· ≠ sep)) * inX (char sep) * shRE (starOf (fun q : Sym Γ Λ × Sym Γ Λ => q.1 = q.2)) *
    (shRE (anyOf (fun q : Sym Γ Λ × Sym Γ Λ => q.1 ≠ q.2)) * inX univRE * inY univRE +
      inX (anyOf (fun _ => True) * univRE) + inY NotBlock)

/-- Longest common prefix decomposition. -/
theorem exists_common_prefix {A : Type*} : ∀ (w z : List A), ∃ e w' z', w = e ++ w' ∧ z = e ++ z' ∧
    (w' = [] ∨ z' = [] ∨ w'.head? ≠ z'.head?)
  | [], z => ⟨[], [], z, rfl, rfl, Or.inl rfl⟩
  | a :: w, [] => ⟨[], a :: w, [], rfl, rfl, Or.inr (Or.inl rfl)⟩
  | a :: w, b :: z => by
    by_cases h : a = b
    · subst h
      obtain ⟨e, w', z', rfl, rfl, h⟩ := exists_common_prefix w z
      exact ⟨a :: e, w', z', rfl, rfl, h⟩
    · exact ⟨[], a :: w, b :: z, rfl, rfl, Or.inr (Or.inr (by simpa using h))⟩

theorem mem_eq_pairs {p : List (Sym Γ Λ × Sym Γ Λ)} :
    p ∈ (starOf (fun q : Sym Γ Λ × Sym Γ Λ => q.1 = q.2)).matches' ↔
      p.map Prod.fst = p.map Prod.snd := by
  rw [mem_starOf]
  constructor
  · intro h
    induction p with
    | nil => rfl
    | cons q p ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨h q (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  · intro h
    induction p with
    | nil => intro _ h; simp at h
    | cons q p ih =>
      simp only [List.map_cons, List.cons.injEq] at h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact ih h.2 x hx

theorem prof_L2 (w z : List (Sym Γ Λ)) :
    (∃ u ∈ (L2RE (Γ := Γ) (Λ := Λ)).matches', xs u = w ∧ ys u = z) ↔
      ∃ c₀ w', sep ∉ c₀ ∧ w = c₀ ++ sep :: w' ∧ ¬ ∃ u, sep ∉ u ∧ z = w' ++ u ++ [sep] := by
  constructor
  · rintro ⟨u, hu, rfl, rfl⟩
    obtain ⟨u₁, hu₁, rest, hrest, rfl⟩ := mem_mul_re.1 hu
    obtain ⟨u₂, hu₂, ue, hue, rfl⟩ := mem_mul_re.1 hu₁
    obtain ⟨uc, huc, us, hus, rfl⟩ := mem_mul_re.1 hu₂
    obtain ⟨c₀, hc₀, rfl⟩ := mem_inX.1 huc
    obtain ⟨_, hs, rfl⟩ := mem_inX.1 hus
    rw [mem_char_re.1 hs]
    obtain ⟨e, he, rfl⟩ := (mem_shRE _).1 hue
    have he' := mem_eq_pairs.1 he
    refine ⟨c₀, e.map Prod.fst ++ xs rest, fun h => ?_, by simp, ?_⟩
    · exact (mem_starOf.1 hc₀) sep h rfl
    · rintro ⟨v, hv, e'⟩
      simp only [ys_append, ys_map_inl, ys_sh, List.nil_append, ← he', List.append_assoc]
        at e'
      have e'' := List.append_cancel_left e'
      rcases mem_add_re.1 hrest with hr | hr
      · rcases mem_add_re.1 hr with hr | hr
        · obtain ⟨a₁, ha₁, t, ht, rfl⟩ := mem_mul_re.1 hr
          obtain ⟨a₂, ha₂, s, hs, rfl⟩ := mem_mul_re.1 ha₁
          obtain ⟨_, hq, rfl⟩ := (mem_shRE _).1 ha₂
          obtain ⟨q, hq', rfl⟩ := mem_anyOf.1 hq
          obtain ⟨s, -, rfl⟩ := mem_inX.1 hs
          obtain ⟨t, -, rfl⟩ := mem_inY.1 ht
          simp at e''
          exact hq' e''.1.symm
        · obtain ⟨s, hs, rfl⟩ := mem_inX.1 hr
          have hne := mem_nonempty_univ.1 hs
          simp at e''
      · obtain ⟨v', hv', rfl⟩ := mem_inY.1 hr
        simp at e''
        exact (mem_NotBlock.1 hv') ⟨v, hv, by rw [e'']⟩
  · rintro ⟨c₀, w', hc₀, rfl, hnot⟩
    obtain ⟨e, w'', z', rfl, rfl, hd⟩ := exists_common_prefix w' z
    let pre : List (Sym Γ Λ ⊕ Sym Γ Λ) := c₀.map Sum.inl ++ [Sum.inl sep] ++ sh (e.map fun a => (a, a))
    have hpre : ∀ rest ∈ (shRE (anyOf (fun q : Sym Γ Λ × Sym Γ Λ => q.1 ≠ q.2)) * inX univRE *
        inY univRE + inX (anyOf (fun _ => True) * univRE) + inY NotBlock).matches',
        pre ++ rest ∈ (L2RE (Γ := Γ) (Λ := Λ)).matches' := by
      intro rest hrest
      refine mem_mul_re.2 ⟨pre, ?_, rest, hrest, rfl⟩
      exact mem_mul_re.2 ⟨c₀.map Sum.inl ++ [Sum.inl sep],
        mem_mul_re.2 ⟨c₀.map Sum.inl, mem_inX.2 ⟨c₀, mem_starOf.2 fun a ha h => hc₀ (h ▸ ha), rfl⟩,
          [Sum.inl sep], mem_inX.2 ⟨[sep], mem_char_re.2 rfl, rfl⟩, rfl⟩,
        sh (e.map fun a => (a, a)), (mem_shRE _).2 ⟨_, mem_eq_pairs.2 (by simp [Function.comp_def]), rfl⟩,
        rfl⟩
    by_cases hw'' : w'' = []
    · -- `w'` is a prefix of `z`
      subst hw''
      refine ⟨pre ++ z'.map Sum.inr, hpre _ (mem_add_re.2 (Or.inr (mem_inY.2 ⟨z', ?_, rfl⟩))),
        by simp [pre, Function.comp_def], by simp [pre, Function.comp_def]⟩
      exact mem_NotBlock.2 fun ⟨v, hv, e'⟩ => hnot ⟨v, hv, by simp [e']⟩
    by_cases hz' : z' = []
    · -- `z` is a proper prefix of `w'`
      subst hz'
      exact ⟨pre ++ w''.map Sum.inl, hpre _ (mem_add_re.2 (Or.inl (mem_add_re.2 (Or.inr
        (mem_inX.2 ⟨w'', mem_nonempty_univ.2 hw'', rfl⟩))))), by simp [pre, Function.comp_def],
        by simp [pre, Function.comp_def]⟩
    obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil hw''
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hz'
    have hab : a ≠ b := by
      rcases hd with h | h | h
      · exact absurd h hw''
      · exact absurd h hz'
      · simpa using h
    refine ⟨pre ++ (sh [(a, b)] ++ s.map Sum.inl ++ t.map Sum.inr), hpre _ (mem_add_re.2
      (Or.inl (mem_add_re.2 (Or.inl (mem_mul_re.2 ⟨_, mem_mul_re.2 ⟨_, (mem_shRE _).2
        ⟨[(a, b)], mem_anyOf.2 ⟨(a, b), hab, rfl⟩, rfl⟩, _, mem_inX.2 ⟨s, mem_univRE s, rfl⟩,
        rfl⟩, _, mem_inY.2 ⟨t, mem_univRE t, rfl⟩, rfl⟩))))), by simp [pre, Function.comp_def],
      by simp [pre, Function.comp_def]⟩

end L2

/-! ### Bad histories -/

section Bad


/-- The cell under the head is a halting one. -/
def HaltP : Sym Γ Λ → Prop
  | hd q a => M q a = none
  | _ => False

instance : DecidablePred (HaltP M) := fun s => by
  cases s <;> unfold HaltP <;> infer_instance

/-- Words that are not of the form `b^p x v b^r` (over the cells). -/
noncomputable def NotPre (b : Sym Γ Λ) : List (Sym Γ Λ) → RegularExpression (Sym Γ Λ)
  | [] => starOf (· ≠ sep) * anyOf (fun s => s ≠ sep ∧ s ≠ b) * starOf (· ≠ sep)
  | a :: as => 1 + anyOf (fun s => s ≠ sep ∧ s ≠ a) * starOf (· ≠ sep) + char a * NotPre b as

/-- Cell words that are not padded initial blocks. -/
noncomputable def PN (b x : Sym Γ Λ) (v : List (Sym Γ Λ)) : RegularExpression (Sym Γ Λ) :=
  star (char b) * (1 + anyOf (fun s => s ≠ sep ∧ s ≠ b ∧ s ≠ x) * starOf (· ≠ sep) +
    char x * NotPre b v)

variable {M}

theorem mem_star_char {b : Sym Γ Λ} {u : List (Sym Γ Λ)} :
    u ∈ (star (char b)).matches' ↔ ∃ p, u = List.replicate p b := by
  simp only [matches'_star, Language.mem_kstar, matches'_char]
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.length, ?_⟩
    induction S with
    | nil => rfl
    | cons y S ih =>
      rw [show y = [b] from hS y (List.mem_cons_self ..)]
      simp [ih fun y hy => hS y (List.mem_cons_of_mem _ hy), List.replicate_succ]
  · rintro ⟨p, rfl⟩
    refine ⟨List.replicate p [b], by simp, fun y hy => ?_⟩
    rw [(List.mem_replicate.1 hy).2]; rfl

theorem mem_NotPre {b : Sym Γ Λ} (hb : b ≠ sep) :
    ∀ (v : List (Sym Γ Λ)) (c : List (Sym Γ Λ)), (∀ s ∈ v, s ≠ sep) →
      (c ∈ (NotPre b v).matches' ↔ (∀ s ∈ c, s ≠ sep) ∧ ¬ ∃ r, c = v ++ List.replicate r b)
  | [], c, _ => by
    simp only [NotPre, mem_mul_re, mem_starOf, mem_anyOf, List.nil_append]
    constructor
    · rintro ⟨_, ⟨s, hs, _, ⟨a, ha, rfl⟩, rfl⟩, t, ht, rfl⟩
      refine ⟨fun x hx => ?_, fun ⟨r, e⟩ => ha.2 ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact hs x hx
        · exact ha.1
        · exact ht x hx
      · have : a ∈ List.replicate r b := e ▸ by simp
        exact (List.mem_replicate.1 this).2
    · rintro ⟨hc, hnot⟩
      have : ∃ a ∈ c, a ≠ b := by
        by_contra h
        push_neg at h
        exact hnot ⟨c.length, List.eq_replicate_iff.2 ⟨rfl, h⟩⟩
      obtain ⟨a, ha, hab⟩ := this
      obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      refine ⟨s ++ [a], ⟨s, fun x hx => hc x (by simp [hx]), [a], ⟨a, ⟨hc a (by simp), hab⟩, rfl⟩,
        rfl⟩, t, fun x hx => hc x (by simp [hx]), by simp⟩
  | a :: as, c, hv => by
    have ha : a ≠ sep := hv a (List.mem_cons_self ..)
    have ih := mem_NotPre hb as
    simp only [NotPre, mem_add_re, mem_one_re, mem_mul_re, mem_anyOf, mem_starOf, mem_char_re]
    constructor
    · rintro ((rfl | ⟨_, ⟨d, hd, rfl⟩, t, ht, rfl⟩) | ⟨_, rfl, c', hc', rfl⟩)
      · exact ⟨by simp, fun ⟨r, e⟩ => by simp at e⟩
      · refine ⟨fun x hx => ?_, fun ⟨r, e⟩ => hd.2 (by simp at e; exact e.1)⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hd.1
        · exact ht x hx
      · obtain ⟨h1, h2⟩ := (ih c' fun s hs => hv s (List.mem_cons_of_mem _ hs)).1 hc'
        refine ⟨fun x hx => ?_, fun ⟨r, e⟩ => h2 ⟨r, by simpa using e⟩⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha
        · exact h1 x hx
    · rintro ⟨hc, hnot⟩
      cases c with
      | nil => exact Or.inl (Or.inl rfl)
      | cons d c' =>
        by_cases hd : d = a
        · subst hd
          refine Or.inr ⟨[d], rfl, c', (ih c' fun s hs => hv s (List.mem_cons_of_mem _ hs)).2
            ⟨fun x hx => hc x (List.mem_cons_of_mem _ hx), fun ⟨r, e⟩ => hnot ⟨r, by simp [e]⟩⟩,
            rfl⟩
        · exact Or.inl (Or.inr ⟨[d], ⟨d, ⟨hc d (List.mem_cons_self ..), hd⟩, rfl⟩, c',
            fun x hx => hc x (List.mem_cons_of_mem _ hx), rfl⟩)

theorem replicate_append_cons_inj {b d e : Sym Γ Λ} (hd : d ≠ b) (he : e ≠ b) :
    ∀ (p p' : ℕ) (t t' : List (Sym Γ Λ)),
      List.replicate p b ++ d :: t = List.replicate p' b ++ e :: t' → p = p' ∧ d = e ∧ t = t'
  | 0, 0, t, t', h => by simpa using h
  | 0, p' + 1, t, t', h => by simp [List.replicate_succ] at h; exact absurd h.1 hd
  | p + 1, 0, t, t', h => by simp [List.replicate_succ] at h; exact absurd h.1.symm he
  | p + 1, p' + 1, t, t', h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2, h3⟩ := replicate_append_cons_inj hd he p p' t t' h
    exact ⟨by rw [h1], h2, h3⟩

theorem replicate_ne_append_cons {b e : Sym Γ Λ} (he : e ≠ b) :
    ∀ (p p' : ℕ) (t' : List (Sym Γ Λ)), List.replicate p b ≠ List.replicate p' b ++ e :: t'
  | 0, p', t', h => by simp at h
  | p + 1, 0, t', h => by simp [List.replicate_succ] at h; exact he h.1.symm
  | p + 1, p' + 1, t', h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    exact replicate_ne_append_cons he p p' t' h

theorem mem_PN {b x : Sym Γ Λ} (hb : b ≠ sep) (hx : x ≠ sep) (hxb : x ≠ b)
    {v : List (Sym Γ Λ)} (hv : ∀ s ∈ v, s ≠ sep) (c : List (Sym Γ Λ)) :
    c ∈ (PN b x v).matches' ↔
      (∀ s ∈ c, s ≠ sep) ∧ ¬ ∃ p r, c = List.replicate p b ++ x :: v ++ List.replicate r b := by
  simp only [PN, mem_mul_re, mem_add_re, mem_one_re, mem_anyOf, mem_starOf, mem_char_re,
    mem_star_char]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, c', hc', rfl⟩
    rcases hc' with (rfl | ⟨_, ⟨d, hd, rfl⟩, t, ht, rfl⟩) | ⟨_, rfl, t, ht, rfl⟩
    · refine ⟨fun s hs => ?_, fun ⟨p', r, e⟩ => ?_⟩
      · rw [List.append_nil] at hs; rw [(List.mem_replicate.1 hs).2]; exact hb
      · rw [List.append_nil, List.append_assoc, List.cons_append] at e
        exact replicate_ne_append_cons hxb p p' _ e
    · refine ⟨fun s hs => ?_, fun ⟨p', r, e⟩ => ?_⟩
      · simp only [List.mem_append, List.mem_replicate, List.singleton_append, List.mem_cons] at hs
        rcases hs with ⟨-, rfl⟩ | rfl | hs
        · exact hb
        · exact hd.1
        · exact ht s hs
      · have e' : List.replicate p b ++ d :: t = List.replicate p' b ++ x :: (v ++ List.replicate r b) := by
          simpa using e
        exact hd.2.2 (replicate_append_cons_inj hd.2.1 hxb p p' t _ e').2.1
    · have := (mem_NotPre hb v t hv).1 ht
      refine ⟨fun s hs => ?_, fun ⟨p', r, e⟩ => ?_⟩
      · simp only [List.mem_append, List.mem_replicate, List.singleton_append, List.mem_cons] at hs
        rcases hs with ⟨-, rfl⟩ | rfl | hs
        · exact hb
        · exact hx
        · exact this.1 s hs
      · have e' : List.replicate p b ++ x :: t = List.replicate p' b ++ x :: (v ++ List.replicate r b) := by
          simpa using e
        exact this.2 ⟨r, (replicate_append_cons_inj hxb hxb p p' t _ e').2.2⟩
  · rintro ⟨hc, hnot⟩
    -- split off the maximal prefix of `b`s
    obtain ⟨p, c', rfl, hc'⟩ : ∃ p c', c = List.replicate p b ++ c' ∧ c'.head? ≠ some b := by
      refine ⟨(c.takeWhile (· = b)).length, c.dropWhile (· = b), ?_, ?_⟩
      · conv_lhs => rw [← List.takeWhile_append_dropWhile (p := fun s => decide (s = b)) (l := c)]
        congr 1
        exact List.eq_replicate_iff.2 ⟨rfl, fun s hs => by simpa using List.mem_takeWhile_imp hs⟩
      · intro h
        have := List.head?_dropWhile_not (fun s => decide (s = b)) c
        rw [h] at this
        simp at this
    refine ⟨_, ⟨p, rfl⟩, c', ?_, rfl⟩
    cases c' with
    | nil => exact Or.inl (Or.inl rfl)
    | cons d t =>
      have hdb : d ≠ b := fun e => hc' (by simp [e])
      have hcells : ∀ s ∈ d :: t, s ≠ sep := fun s hs => hc s (by simp [hs])
      by_cases hdx : d = x
      · subst hdx
        refine Or.inr ⟨[d], rfl, t, (mem_NotPre hb v t hv).2 ⟨fun s hs => hcells s
          (List.mem_cons_of_mem _ hs), fun ⟨r, e⟩ => hnot ⟨p, r, by simp [e]⟩⟩, rfl⟩
      · exact Or.inl (Or.inr ⟨[d], ⟨d, ⟨hcells d (List.mem_cons_self ..), hdb, hdx⟩, rfl⟩, t,
          fun s hs => hcells s (List.mem_cons_of_mem _ hs), rfl⟩)

variable (M)

/-- Words that are not good histories. -/
noncomputable def BadRE (R₀ : List Γ) : RegularExpression (Sym Γ Λ) :=
  (1 + univRE * anyOf (· ≠ sep)) +
  PN (pl default) (hd default R₀.headI) (R₀.tail.map pl) * char sep * univRE +
  (1 + univRE * char sep) * starOf (fun s => s ≠ sep ∧ ¬ HaltP M s) * char sep

variable {M}

theorem initPad_eq (R₀ : List Γ) (c : List (Sym Γ Λ)) :
    c ∈ InitPad (Λ := Λ) R₀ ↔ ∃ p r, c = List.replicate p (pl default) ++
      hd default R₀.headI :: R₀.tail.map pl ++ List.replicate r (pl default) := by
  simp only [InitPad, Set.mem_setOf_eq, blk, List.reverse_replicate, List.map_replicate,
    List.map_append]
  simp

/-- Decomposition of words ending with a separator into blocks. -/
theorem exists_hist : ∀ (n : ℕ) (w : List (Sym Γ Λ)), w.length ≤ n → w ≠ [] →
    w.getLast? = some sep → ∃ c₀ cs, w = hist (c₀ :: cs) ∧ ∀ c ∈ c₀ :: cs, sep ∉ c
  | 0, w, hl, hne, _ => by
    exact absurd (List.length_eq_zero_iff.1 (by omega)) hne
  | n + 1, w, hl, hne, hlast => by
    have hmem : sep ∈ w := List.mem_of_getLast? hlast
    obtain ⟨c₀, r, rfl, hc₀⟩ : ∃ c₀ r, w = c₀ ++ sep :: r ∧ sep ∉ c₀ := by
      refine ⟨w.takeWhile (· ≠ sep), (w.dropWhile (· ≠ sep)).tail, ?_, ?_⟩
      · have hd : w.dropWhile (· ≠ sep) = sep :: (w.dropWhile (· ≠ sep)).tail := by
          have hne' : w.dropWhile (· ≠ sep) ≠ [] := by
            intro h
            rw [List.dropWhile_eq_nil_iff] at h
            simpa using h sep hmem
          have hh : (w.dropWhile (· ≠ sep)).head hne' = sep := by
            have := List.head_dropWhile_not (fun s => decide (s ≠ sep)) hne'
            simpa using this
          calc w.dropWhile (· ≠ sep)
              = (w.dropWhile (· ≠ sep)).head hne' :: (w.dropWhile (· ≠ sep)).tail :=
                (List.cons_head_tail hne').symm
            _ = sep :: (w.dropWhile (· ≠ sep)).tail := by rw [hh]
        conv_lhs => rw [← List.takeWhile_append_dropWhile (p := fun s => decide (s ≠ sep)) (l := w)]
        rw [hd]
        rfl
      · intro h
        have := List.mem_takeWhile_imp h
        simp at this
    cases r with
    | nil => exact ⟨c₀, [], by simp [hist], by simpa using hc₀⟩
    | cons y r =>
      have hl' : (y :: r).length ≤ n := by simp at hl ⊢; omega
      have hlast' : (y :: r).getLast? = some sep := by
        rw [← hlast, List.getLast?_append_of_ne_nil _ (by simp)]
        simp
      obtain ⟨c₁, cs, e, hcs⟩ := exists_hist n (y :: r) hl' (by simp) hlast'
      refine ⟨c₀, c₁ :: cs, by rw [e]; simp only [hist_cons], fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hc₀
      · exact hcs c hc

theorem hist_getLast (c₀ : List (Sym Γ Λ)) (cs : List (List (Sym Γ Λ))) :
    (hist (c₀ :: cs)).getLast? = some sep := by
  induction cs generalizing c₀ with
  | nil => simp [hist]
  | cons c cs ih =>
    rw [hist_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons, ih c]
    rfl

theorem first_block_unique {c₀ c : List (Sym Γ Λ)} {x y : List (Sym Γ Λ)} (h₀ : sep ∉ c₀)
    (h : sep ∉ c) (e : c₀ ++ sep :: x = c ++ sep :: y) : c₀ = c := by
  induction c₀ generalizing c with
  | nil =>
    cases c with
    | nil => rfl
    | cons d c =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      exact absurd (e.1 ▸ List.mem_cons_self ..) h
  | cons a c₀ ih =>
    cases c with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      exact absurd (e.1 ▸ List.mem_cons_self ..) h₀
    | cons d c =>
      simp only [List.cons_append, List.cons.injEq] at e
      rw [e.1, ih (fun hh => h₀ (List.mem_cons_of_mem _ hh)) (fun hh => h (List.mem_cons_of_mem _ hh))
        e.2]

/-- The part after the last separator before the end. -/
theorem last_block_unique {s₁ s₂ d₁ d₂ : List (Sym Γ Λ)} (h₁ : sep ∉ d₁) (h₂ : sep ∉ d₂)
    (hs₁ : s₁ = [] ∨ s₁.getLast? = some sep) (hs₂ : s₂ = [] ∨ s₂.getLast? = some sep)
    (e : s₁ ++ d₁ = s₂ ++ d₂) : d₁ = d₂ := by
  have key : ∀ (s d : List (Sym Γ Λ)), sep ∉ d → (s = [] ∨ s.getLast? = some sep) →
      ((s ++ d).reverse.takeWhile (· ≠ sep)) = d.reverse := by
    intro s d hd hs
    rw [List.reverse_append]
    rcases hs with rfl | hs
    · simp only [List.reverse_nil, List.append_nil]
      exact List.takeWhile_eq_self_iff.2 fun x hx => by
        have : x ≠ sep := fun h => hd (by rw [← h]; exact List.mem_reverse.1 hx)
        simpa using this
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' ++ [sep] := by
        obtain ⟨s', a, rfl⟩ := (List.eq_nil_or_concat s).resolve_left (by rintro rfl; simp at hs)
        simp at hs; exact ⟨s', by rw [hs, List.concat_eq_append]⟩
      rw [List.reverse_append, List.takeWhile_append]
      have : (d.reverse.takeWhile fun x => decide (x ≠ sep)) = d.reverse :=
        List.takeWhile_eq_self_iff.2 fun x hx => by
        have : x ≠ sep := fun h => hd (by rw [← h]; exact List.mem_reverse.1 hx)
        simpa using this
      rw [this, if_pos (by simp)]
      simp
  have := key s₁ d₁ h₁ hs₁
  rw [e, key s₂ d₂ h₂ hs₂] at this
  exact (List.reverse_inj.1 this).symm

theorem hist_split_last (c₀ : List (Sym Γ Λ)) (cs : List (List (Sym Γ Λ))) :
    ∃ s, hist (c₀ :: cs) = s ++ (c₀ :: cs).getLast (List.cons_ne_nil _ _) ++ [sep] ∧
      (s = [] ∨ s.getLast? = some sep) := by
  induction cs generalizing c₀ with
  | nil => exact ⟨[], by simp [hist], Or.inl rfl⟩
  | cons c cs ih =>
    obtain ⟨s, e, hs⟩ := ih c
    refine ⟨c₀ ++ sep :: s, ?_, Or.inr ?_⟩
    · rw [hist_cons, e, List.getLast_cons_cons]; simp
    · rcases hs with rfl | hs
      · simp
      · rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons, hs]; rfl

theorem mem_BadRE (R₀ : List Γ) (w : List (Sym Γ Λ)) :
    w ∈ (BadRE M R₀).matches' ↔ ¬ Good M R₀ w := by
  have hb : (pl default : Sym Γ Λ) ≠ sep := by simp
  have hx : (hd default R₀.headI : Sym Γ Λ) ≠ sep := by simp
  have hxb : (hd default R₀.headI : Sym Γ Λ) ≠ pl default := by simp
  have hv : ∀ s ∈ R₀.tail.map (pl (Λ := Λ)), s ≠ sep := fun s hs => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hs; simp
  simp only [BadRE, mem_add_re, mem_one_re, mem_mul_re, mem_anyOf, mem_char_re, mem_starOf]
  constructor
  · rintro (((rfl | ⟨s, -, _, ⟨a, ha, rfl⟩, rfl⟩) | ⟨_, ⟨c, hc, _, rfl, rfl⟩, r, -, rfl⟩) |
      ⟨_, ⟨s, hs, d, hd, rfl⟩, _, rfl, rfl⟩) ⟨c₀, cs, e, hsep, hinit, hhalt⟩
    · simp [hist_cons] at e
    · have := hist_getLast c₀ cs
      rw [← e] at this
      simp at this
      exact ha this
    · obtain ⟨hcells, hnot⟩ := (mem_PN hb hx hxb hv c).1 hc
      rw [hist_cons, List.append_assoc, List.singleton_append] at e
      have := first_block_unique (hsep c₀ (List.mem_cons_self ..)) (fun h => hcells sep h rfl)
        (by rw [← e])
      subst this
      exact hnot ((initPad_eq R₀ _).1 hinit)
    · obtain ⟨s', e', hs'⟩ := hist_split_last c₀ cs
      have hs : s = [] ∨ s.getLast? = some sep := by
        rcases hs with rfl | ⟨s'', -, _, rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (by simp)
      have e'' : s ++ d = s' ++ (c₀ :: cs).getLast (List.cons_ne_nil _ _) := by
        exact List.append_cancel_right (e.trans e')
      have hdl := last_block_unique (fun h => (hd sep h).1 rfl)
        (hsep _ (List.getLast_mem _)) hs hs' e''
      obtain ⟨q, a, hm, hM⟩ := hhalt
      rw [← hdl] at hm
      exact (hd _ hm).2 hM
  · intro hnot
    by_cases hw : w = [] ∨ w.getLast? ≠ some sep
    · rcases List.eq_nil_or_concat w with rfl | ⟨w', a, rfl⟩
      · exact Or.inl (Or.inl (Or.inl rfl))
      · have ha : a ≠ sep := by
          rcases hw with hw | hw
          · simp at hw
          · simpa using hw
        exact Or.inl (Or.inl (Or.inr ⟨w', mem_univRE _, [a], ⟨a, ha, rfl⟩,
          (List.concat_eq_append ..).symm⟩))
    · push_neg at hw
      obtain ⟨c₀, cs, rfl, hsep⟩ := exists_hist _ w le_rfl hw.1 hw.2
      by_cases hinit : c₀ ∈ InitPad (Λ := Λ) R₀
      · -- the last block has no halting head
        have hh : ¬ HaltHead M ((c₀ :: cs).getLast (List.cons_ne_nil _ _)) :=
          fun hh => hnot ⟨c₀, cs, rfl, hsep, hinit, hh⟩
        obtain ⟨s, e, hs⟩ := hist_split_last c₀ cs
        refine Or.inr ⟨_, ⟨s, ?_, _, fun x hx => ⟨fun h => hsep _ (List.getLast_mem _) (h ▸ hx),
          fun hx' => ?_⟩, rfl⟩, [sep], rfl, e.symm⟩
        · rcases hs with rfl | hs
          · exact Or.inl rfl
          · obtain ⟨s', a, rfl⟩ := (List.eq_nil_or_concat s).resolve_left
              (by rintro rfl; simp at hs)
            simp at hs
            exact Or.inr ⟨s', mem_univRE _, [sep], rfl, by rw [hs, List.concat_eq_append]⟩
        · cases x with
          | hd q a => exact hh ⟨q, a, hx, hx'⟩
          | _ => exact hx'
      · refine Or.inl (Or.inr ⟨c₀ ++ [sep], ⟨c₀, (mem_PN hb hx hxb hv c₀).2 ⟨fun s hs e =>
          hsep c₀ (List.mem_cons_self ..) (e ▸ hs), fun h => hinit ((initPad_eq R₀ _).2 h)⟩,
          [sep], rfl, rfl⟩, hist cs, mem_univRE _, by rw [hist_cons]; simp⟩)

end Bad

/-! ## The language and the main theorem -/


/-- The language whose back-inference fails iff `M` halts on `R₀`. -/
noncomputable def LRE (R₀ : List Γ) : RegularExpression (Sym Γ Λ ⊕ Sym Γ Λ) :=
  L1RE M + L2RE + inX (BadRE M R₀) * inY univRE

variable {M}

theorem prof_LRE (R₀ : List Γ) (w z : List (Sym Γ Λ)) :
    (∃ u ∈ (LRE M R₀).matches', xs u = w ∧ ys u = z) ↔ ¬ Sol M R₀ w z := by
  constructor
  · rintro ⟨u, hu, hw, hz⟩ ⟨hgood, hgz, v, hv, hzv⟩
    rcases mem_add_re.1 hu with hu | hu
    · rcases mem_add_re.1 hu with hu | hu
      · exact (prof_L1 w z).1 ⟨u, hu, hw, hz⟩ hgz
      · obtain ⟨c₀, w', hc₀, rfl, hnot⟩ := (prof_L2 _ _).1 ⟨u, hu, hw, hz⟩
        exact hnot ⟨v, hv, by rw [hzv, tailSep_append hc₀]⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul_re.1 hu
      obtain ⟨w', hw', rfl⟩ := mem_inX.1 ha
      obtain ⟨z', -, rfl⟩ := mem_inY.1 hb
      simp at hw
      subst hw
      exact (mem_BadRE R₀ w').1 hw' hgood
  · intro hs
    by_cases hg : Good M R₀ w
    · by_cases hz : z = gW M w
      · -- the shift condition fails
        obtain ⟨c₀, cs, rfl, hsep, -, -⟩ := id hg
        have hc₀ := hsep c₀ (List.mem_cons_self ..)
        obtain ⟨u, hu, h1, h2⟩ := (prof_L2 (hist (c₀ :: cs)) z).2 ⟨c₀, hist cs, hc₀,
          by rw [hist_cons], fun ⟨v, hv, e⟩ => hs ⟨hg, hz, v, hv, by
            rw [tailSep_hist hc₀]; exact e⟩⟩
        exact ⟨u, mem_add_re.2 (Or.inl (mem_add_re.2 (Or.inr hu))), h1, h2⟩
      · obtain ⟨u, hu, h1, h2⟩ := (prof_L1 w z).2 hz
        exact ⟨u, mem_add_re.2 (Or.inl (mem_add_re.2 (Or.inl hu))), h1, h2⟩
    · refine ⟨w.map Sum.inl ++ z.map Sum.inr, mem_add_re.2 (Or.inr (mem_mul_re.2 ⟨_,
        mem_inX.2 ⟨w, (mem_BadRE R₀ w).2 hg, rfl⟩, _, mem_inY.2 ⟨z, mem_univRE z, rfl⟩, rfl⟩)),
        by simp, by simp⟩

/-- **Back-inference of `LRE M R₀` fails iff `M` halts on `R₀`.** -/
theorem rect_iff_not_halts (R₀ : List Γ) :
    Rect rel2 (LRE M R₀).matches' ↔ ¬ (StateTransition.eval (TM0.step M) (TM0.init R₀)).Dom := by
  rw [rect_iff_not_sol _ (Sol M R₀) (prof_LRE R₀) (fun _ _ _ => sol_functional) [] not_sol_nil,
    ← exists_sol_iff_halts]
  push_neg
  rfl

end FTS.Undec
