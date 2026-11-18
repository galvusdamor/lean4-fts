/-
# Computation histories of Turing machines (TM0) as words

Towards undecidability of back-inference (`Rect`).  A configuration of a TM0 machine is
written as a block of cells `L.reverse ++ [⟨q, h⟩] ++ R` (`blk`); a computation history is a
word of blocks, each followed by a separator (`hist`).  One step of the machine is a *sliding
local rule* (`rule`, `slide`): the new content of a cell depends only on the cell and its two
neighbours.  Hence the step map `gW` on whole histories is length-preserving and letter-to-letter.

`Sol w z` says that `w` is a well-formed history from a padded initial configuration ending in a
halting configuration, `z = gW w`, and `z` is `w` without its first block followed by one more
block.  Main result: `exists_sol_iff_halts` -- a solution exists iff the machine halts.
-/
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.List.Chain

set_option linter.unusedSectionVars false

namespace FTS.Undec

open Turing

/-- Cells of a history: plain tape cells, the cell under the head (with the machine state), and
the block separator. -/
inductive Sym (Γ Λ : Type*)
  | pl : Γ → Sym Γ Λ
  | hd : Λ → Γ → Sym Γ Λ
  | sep : Sym Γ Λ
  deriving DecidableEq

open Sym

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)

/-! ## The local rule -/

/-- The state brought into a cell by a head on its left that moves right. -/
def fromLeft : Option (Sym Γ Λ) → Option Λ
  | some (hd q a) => match M q a with
    | some (q', TM0.Stmt.move Dir.right) => some q'
    | _ => none
  | _ => none

/-- The state brought into a cell by a head on its right that moves left. -/
def fromRight : Option (Sym Γ Λ) → Option Λ
  | some (hd q a) => match M q a with
    | some (q', TM0.Stmt.move Dir.left) => some q'
    | _ => none
  | _ => none

/-- New content of a cell from its left neighbour, itself and its right neighbour. -/
def rule (p : Option (Sym Γ Λ)) (x : Sym Γ Λ) (n : Option (Sym Γ Λ)) : Sym Γ Λ :=
  match x with
  | sep => sep
  | hd q a => match M q a with
    | none => hd q a
    | some (q', TM0.Stmt.write b) => hd q' b
    | some (_, TM0.Stmt.move _) => pl a
  | pl a => match fromLeft M p with
    | some q' => hd q' a
    | none => match fromRight M n with
      | some q' => hd q' a
      | none => pl a

/-- Apply the rule to every cell; `p` and `n` are the outer neighbours. -/
def slide (p : Option (Sym Γ Λ)) : List (Sym Γ Λ) → Option (Sym Γ Λ) → List (Sym Γ Λ)
  | [], _ => []
  | [a], n => [rule M p a n]
  | a :: b :: r, n => rule M p a (some b) :: slide (some a) (b :: r) n

/-- The step map on histories. -/
def gW (w : List (Sym Γ Λ)) : List (Sym Γ Λ) := slide M none w none

/-- The step map on a block. -/
def gB (c : List (Sym Γ Λ)) : List (Sym Γ Λ) := slide M none c none

variable {M}

theorem length_slide (p : Option (Sym Γ Λ)) :
    ∀ (w : List (Sym Γ Λ)) (n : Option (Sym Γ Λ)), (slide M p w n).length = w.length
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: r, n => by simp [slide, length_slide (some a) (b :: r) n]

theorem slide_append (p : Option (Sym Γ Λ)) (u : List (Sym Γ Λ)) (a : Sym Γ Λ)
    (v : List (Sym Γ Λ)) (n : Option (Sym Γ Λ)) :
    slide M p (u ++ a :: v) n =
      slide M p u (some a) ++ rule M (u.getLast?.or p) a (v.head?.or n) :: slide M (some a) v n := by
  induction u generalizing p with
  | nil =>
    cases v with
    | nil => simp [slide]
    | cons b r => simp [slide]
  | cons x u ih =>
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons_append]
      rw [show slide M p (x :: a :: v) n = rule M p x (some a) :: slide M (some x) (a :: v) n
        from rfl]
      have := ih (some x)
      simp only [List.nil_append] at this
      rw [this]
      simp [slide]
    | cons y u =>
      rw [show slide M p (x :: y :: u ++ a :: v) n =
          rule M p x (some y) :: slide M (some x) (y :: u ++ a :: v) n from rfl, ih (some x)]
      cases h : (y :: u).getLast? with
      | none => simp at h
      | some z => simp [slide, List.getLast?_cons_cons, h, Option.or]

theorem rule_congr {p p' n n' : Option (Sym Γ Λ)} (hp : fromLeft M p = fromLeft M p')
    (hn : fromRight M n = fromRight M n') (x : Sym Γ Λ) : rule M p x n = rule M p' x n' := by
  cases x <;> simp only [rule, hp, hn]

theorem slide_congr {p p' n n' : Option (Sym Γ Λ)} (hp : fromLeft M p = fromLeft M p')
    (hn : fromRight M n = fromRight M n') :
    ∀ w : List (Sym Γ Λ), slide M p w n = slide M p' w n'
  | [] => rfl
  | [a] => by simp [slide, rule_congr hp hn]
  | a :: b :: r => by
    simp only [slide]
    rw [rule_congr hp rfl, slide_congr rfl hn (b :: r)]

@[simp] theorem fromLeft_none : fromLeft M (none : Option (Sym Γ Λ)) = none := rfl
@[simp] theorem fromRight_none : fromRight M (none : Option (Sym Γ Λ)) = none := rfl
@[simp] theorem fromLeft_sep : fromLeft M (some (sep : Sym Γ Λ)) = none := rfl
@[simp] theorem fromRight_sep : fromRight M (some (sep : Sym Γ Λ)) = none := rfl
@[simp] theorem fromLeft_pl (a : Γ) : fromLeft M (some (pl a : Sym Γ Λ)) = none := rfl
@[simp] theorem fromRight_pl (a : Γ) : fromRight M (some (pl a : Sym Γ Λ)) = none := rfl

/-! ## Histories -/

/-- A history: blocks, each followed by a separator. -/
def hist (cs : List (List (Sym Γ Λ))) : List (Sym Γ Λ) := (cs.map (· ++ [sep])).flatten

@[simp] theorem hist_nil : hist ([] : List (List (Sym Γ Λ))) = [] := rfl

theorem hist_cons (c : List (Sym Γ Λ)) (cs : List (List (Sym Γ Λ))) :
    hist (c :: cs) = c ++ sep :: hist cs := by simp [hist]

theorem hist_append (cs ds : List (List (Sym Γ Λ))) : hist (cs ++ ds) = hist cs ++ hist ds := by
  simp [hist]

theorem slide_hist {p n : Option (Sym Γ Λ)} (hp : fromLeft M p = none) :
    ∀ cs : List (List (Sym Γ Λ)), slide M p (hist cs) n = hist (cs.map (gB M))
  | [] => rfl
  | c :: cs => by
    rw [hist_cons, slide_append, slide_hist (p := some sep) rfl cs]
    simp only [rule, List.map_cons, hist_cons, gB]
    congr 1
    exact slide_congr (n := some sep) (p' := none) (n' := none) hp rfl c

theorem gW_hist (cs : List (List (Sym Γ Λ))) : gW M (hist cs) = hist (cs.map (gB M)) :=
  slide_hist rfl cs

theorem hist_inj : ∀ {cs ds : List (List (Sym Γ Λ))}, (∀ c ∈ cs, sep ∉ c) → (∀ d ∈ ds, sep ∉ d) →
    hist cs = hist ds → cs = ds
  | [], [], _, _, _ => rfl
  | [], d :: ds, _, _, h => by simp [hist_cons] at h
  | c :: cs, [], _, _, h => by simp [hist_cons] at h
  | c :: cs, d :: ds, hc, hdd, h => by
    rw [hist_cons, hist_cons] at h
    have hc0 := hc c (List.mem_cons_self ..)
    have hd0 := hdd d (List.mem_cons_self ..)
    -- the first separator determines the first block
    have key : ∀ (u v : List (Sym Γ Λ)) (x y : List (Sym Γ Λ)), sep ∉ u → sep ∉ v →
        u ++ sep :: x = v ++ sep :: y → u = v ∧ x = y := by
      intro u
      induction u with
      | nil =>
        intro v x y _ hv e
        cases v with
        | nil => exact ⟨rfl, by simpa using e⟩
        | cons b v => simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
                      exact absurd (e.1 ▸ List.mem_cons_self ..) hv
      | cons a u ih =>
        intro v x y hu hv e
        cases v with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
          exact absurd (e.1 ▸ List.mem_cons_self ..) hu
        | cons b v =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, e⟩ := e
          obtain ⟨h1, h2⟩ := ih v x y (fun h => hu (List.mem_cons_of_mem _ h))
            (fun h => hv (List.mem_cons_of_mem _ h)) e
          exact ⟨h1 ▸ rfl, h2⟩
    obtain ⟨rfl, h'⟩ := key c d _ _ hc0 hd0 h
    rw [hist_inj (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      (fun x hx => hdd x (List.mem_cons_of_mem _ hx)) h']

theorem sep_not_mem_slide {p n : Option (Sym Γ Λ)} :
    ∀ {c : List (Sym Γ Λ)}, sep ∉ c → sep ∉ slide M p c n
  | [], _ => by simp [slide]
  | [a], h => by
    cases a <;> simp_all [slide, rule] <;> split <;> (try split) <;> simp_all
  | a :: b :: r, h => by
    simp only [slide, List.mem_cons, not_or] at h ⊢
    refine ⟨?_, sep_not_mem_slide (by simpa using h.2)⟩
    cases a <;> simp_all [rule] <;> split <;> (try split) <;> simp_all

/-! ## Blocks and configurations -/

/-- The block of the configuration with left part `L` (nearest cell first), state `q`, head
symbol `h` and right part `R`. -/
def blk (L : List Γ) (q : Λ) (h : Γ) (R : List Γ) : List (Sym Γ Λ) :=
  (L.reverse.map pl) ++ hd q h :: R.map pl

/-- `c` encodes the configuration `C`. -/
def Enc (c : List (Sym Γ Λ)) (C : TM0.Cfg Γ Λ) : Prop :=
  ∃ L h R, c = blk L C.q h R ∧ C.Tape = ⟨h, ListBlank.mk L, ListBlank.mk R⟩

theorem sep_not_mem_blk (L : List Γ) (q : Λ) (h : Γ) (R : List Γ) : sep ∉ blk L q h R := by
  simp [blk]

/-- On plain cells with inert outer neighbours the rule is the identity. -/
theorem slide_plain {p n : Option (Sym Γ Λ)} (hp : fromLeft M p = none)
    (hn : fromRight M n = none) : ∀ P : List Γ, slide M p (P.map pl) n = P.map pl
  | [] => rfl
  | [a] => by simp [slide, rule, hp, hn]
  | a :: b :: r => by
    simp only [List.map_cons, slide]
    rw [show rule M p (pl a) (some (pl b)) = pl a by simp [rule, hp]]
    have := slide_plain (p := some (pl a)) rfl hn (b :: r)
    simp only [List.map_cons] at this
    rw [this]

theorem slide_plain_last {p n : Option (Sym Γ Λ)} (hp : fromLeft M p = none) {q' : Λ}
    (hn : fromRight M n = some q') (P : List Γ) (x : Γ) :
    slide M p ((P ++ [x]).map pl) n = P.map pl ++ [hd q' x] := by
  rw [List.map_append, List.map_singleton, slide_append]
  rw [slide_plain hp rfl]
  congr 1
  cases h : P.getLast? with
  | none => simp [h, Option.or, rule, hp, hn, slide]
  | some y => simp [h, Option.or, rule, hn, slide, fromLeft]

theorem slide_plain_first {p n : Option (Sym Γ Λ)} {q' : Λ} (hp : fromLeft M p = some q')
    (hn : fromRight M n = none) (x : Γ) (P : List Γ) :
    slide M p ((x :: P).map pl) n = hd q' x :: P.map pl := by
  rw [List.map_cons, show pl x :: P.map pl = [] ++ pl x :: P.map pl from rfl, slide_append]
  simp only [List.nil_append, slide, List.getLast?_nil, Option.or]
  rw [slide_plain rfl hn]
  congr 1
  simp [rule, hp]

/-- The step of a single block, by cases on the machine instruction. -/
theorem gB_blk_none {L : List Γ} {q : Λ} {h : Γ} {R : List Γ} (hM : M q h = none) :
    gB M (blk L q h R) = blk L q h R := by
  unfold gB blk
  rw [slide_append, slide_plain rfl (by simp [fromRight, hM]),
    slide_plain (by simp [fromLeft, hM]) rfl]
  simp [rule, hM]

theorem gB_blk_write {L : List Γ} {q q' : Λ} {h b : Γ} {R : List Γ}
    (hM : M q h = some (q', TM0.Stmt.write b)) : gB M (blk L q h R) = blk L q' b R := by
  unfold gB blk
  rw [slide_append, slide_plain rfl (by simp [fromRight, hM]),
    slide_plain (by simp [fromLeft, hM]) rfl]
  simp [rule, hM]

theorem gB_blk_right {L : List Γ} {q q' : Λ} {h r : Γ} {R : List Γ}
    (hM : M q h = some (q', TM0.Stmt.move Dir.right)) :
    gB M (blk L q h (r :: R)) = blk (h :: L) q' r R := by
  unfold gB blk
  rw [slide_append, slide_plain rfl (by simp [fromRight, hM]),
    slide_plain_first (q' := q') (by simp [fromLeft, hM]) rfl]
  simp [rule, hM]

theorem gB_blk_right_nil {L : List Γ} {q q' : Λ} {h : Γ}
    (hM : M q h = some (q', TM0.Stmt.move Dir.right)) :
    gB M (blk L q h []) = (L.reverse.map pl) ++ [pl h] := by
  unfold gB blk
  rw [slide_append, slide_plain rfl (by simp [fromRight, hM])]
  simp [rule, hM, slide]

theorem gB_blk_left {L : List Γ} {q q' : Λ} {h l : Γ} {R : List Γ}
    (hM : M q h = some (q', TM0.Stmt.move Dir.left)) :
    gB M (blk (l :: L) q h R) = blk L q' l (h :: R) := by
  unfold gB blk
  rw [List.reverse_cons, slide_append, slide_plain_last rfl (q' := q') (by simp [fromRight, hM]),
    slide_plain (by simp [fromLeft, hM]) rfl]
  simp [rule, hM]

theorem gB_blk_left_nil {q q' : Λ} {h : Γ} {R : List Γ}
    (hM : M q h = some (q', TM0.Stmt.move Dir.left)) :
    gB M (blk [] q h R) = pl h :: R.map pl := by
  unfold gB blk
  rw [show ([] : List Γ).reverse.map (pl (Λ := Λ)) ++ hd q h :: R.map pl =
    [] ++ hd q h :: R.map pl from rfl, slide_append, slide_plain (by simp [fromLeft, hM]) rfl]
  simp [rule, hM, slide]

/-! ## Head-free blocks stay head-free -/

/-- No head cell. -/
def Headless (c : List (Sym Γ Λ)) : Prop := ∀ q a, hd q a ∉ c

theorem headless_slide {p n : Option (Sym Γ Λ)} (hp : fromLeft M p = none)
    (hn : fromRight M n = none) : ∀ {c : List (Sym Γ Λ)}, Headless c → Headless (slide M p c n)
  | [], _ => by simp [Headless, slide]
  | [a], h => by
    intro q b hm
    simp only [slide, List.mem_singleton] at hm
    cases a with
    | sep => simp [rule] at hm
    | hd q₀ a₀ => exact h q₀ a₀ (List.mem_singleton_self _)
    | pl a₀ => simp [rule, hp, hn] at hm
  | a :: b :: r, h => by
    intro q x hm
    simp only [slide, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases a with
      | sep => simp [rule] at hm
      | hd q₀ a₀ => exact h q₀ a₀ (List.mem_cons_self ..)
      | pl a₀ =>
        have hb : fromRight M (some b) = none := by
          cases b with
          | hd q₁ b₁ => exact absurd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (h q₁ b₁)
          | _ => rfl
        simp [rule, hp, hb] at hm
    · have := headless_slide (p := some a) (n := n)
        (by cases a with
          | hd q₀ a₀ => exact absurd (List.mem_cons_self ..) (h q₀ a₀)
          | _ => rfl) hn
        (c := b :: r) (fun q y hy => h q y (List.mem_cons_of_mem _ hy))
      exact this q x (by simpa [slide] using hm)

theorem headless_gB {c : List (Sym Γ Λ)} (h : Headless c) : Headless (gB M c) :=
  headless_slide rfl rfl h

/-! ## Solutions -/

variable (M)

/-- A cell under the head on which the machine halts. -/
def HaltHead (c : List (Sym Γ Λ)) : Prop := ∃ q a, hd q a ∈ c ∧ M q a = none

/-- Padded initial blocks for the input `R₀`. -/
def InitPad (R₀ : List Γ) : Set (List (Sym Γ Λ)) :=
  {c | ∃ p r, c = blk (List.replicate p default) default R₀.headI (R₀.tail ++ List.replicate r default)}

/-- Well-formed histories from a padded initial configuration ending in a halting one. -/
def Good (R₀ : List Γ) (w : List (Sym Γ Λ)) : Prop :=
  ∃ c₀ cs, w = hist (c₀ :: cs) ∧ (∀ c ∈ c₀ :: cs, sep ∉ c) ∧ c₀ ∈ InitPad R₀ ∧
    HaltHead M ((c₀ :: cs).getLast (List.cons_ne_nil _ _))

/-- Everything after the first separator. -/
def tailSep : List (Sym Γ Λ) → List (Sym Γ Λ)
  | [] => []
  | sep :: r => r
  | _ :: r => tailSep r

/-- Solutions: `w` a good history, `z = gW w`, and `z` is `w` shifted by one block. -/
def Sol (R₀ : List Γ) (w z : List (Sym Γ Λ)) : Prop :=
  Good M R₀ w ∧ z = gW M w ∧ ∃ u, sep ∉ u ∧ z = tailSep w ++ u ++ [sep]

variable {M}

theorem tailSep_append {c : List (Sym Γ Λ)} (hc : sep ∉ c) (x : List (Sym Γ Λ)) :
    tailSep (c ++ sep :: x) = x := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    have ih' := ih (fun h => hc (List.mem_cons_of_mem _ h))
    cases a with
    | sep => exact absurd (List.mem_cons_self ..) hc
    | pl a => simpa [tailSep] using ih'
    | hd q a => simpa [tailSep] using ih'

theorem tailSep_hist {c : List (Sym Γ Λ)} (hc : sep ∉ c) (cs : List (List (Sym Γ Λ))) :
    tailSep (hist (c :: cs)) = hist cs := by
  rw [hist_cons, tailSep_append hc]

/-! ### Solutions give halting runs -/

theorem enc_halt {c : List (Sym Γ Λ)} {C : TM0.Cfg Γ Λ} (hc : Enc c C) (hh : HaltHead M c) :
    TM0.step M C = none := by
  obtain ⟨L, h, R, rfl, hT⟩ := hc
  obtain ⟨q, a, hm, hM⟩ := hh
  simp only [blk, List.mem_append, List.mem_map, List.mem_cons] at hm
  rcases hm with ⟨_, _, e⟩ | e | ⟨_, _, e⟩
  · exact absurd e (by simp)
  · obtain ⟨rfl, rfl⟩ := Sym.hd.inj e
    obtain ⟨q₀, T⟩ := C
    simp only at hT
    subst hT
    simp [TM0.step, hM]
  · exact absurd e (by simp)

theorem headless_of_haltHead_not {c : List (Sym Γ Λ)} (h : Headless c) : ¬ HaltHead M c :=
  fun ⟨q, a, hm, _⟩ => h q a hm

theorem eval_dom_of_step {C C' : TM0.Cfg Γ Λ} (h : TM0.step M C = some C')
    (h' : (StateTransition.eval (TM0.step M) C').Dom) :
    (StateTransition.eval (TM0.step M) C).Dom := by
  rw [StateTransition.reaches_eval (b := C') (Relation.ReflTransGen.single (by simp [h]))]
  exact h'

theorem eval_dom_of_halt {C : TM0.Cfg Γ Λ} (h : TM0.step M C = none) :
    (StateTransition.eval (TM0.step M) C).Dom :=
  Part.dom_iff_mem.2 ⟨C, StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, h⟩⟩

/-- Successive blocks related by `gB` and ending in a halting head give a halting run from
any configuration encoded by the first block. -/
theorem halts_of_chain :
    ∀ (cs : List (List (Sym Γ Λ))) (c : List (Sym Γ Λ)) (C : TM0.Cfg Γ Λ), Enc c C →
      List.IsChain (fun a b => gB M a = b) (c :: cs) →
      HaltHead M ((c :: cs).getLast (List.cons_ne_nil _ _)) →
      (StateTransition.eval (TM0.step M) C).Dom
  | [], c, C, hc, _, hh => eval_dom_of_halt (enc_halt hc (by simpa using hh))
  | c' :: cs, c, C, hc, hch, hh => by
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hgc, hch⟩ := hch
    have hh' : HaltHead M ((c' :: cs).getLast (List.cons_ne_nil _ _)) := by
      simpa [List.getLast_cons_cons] using hh
    -- headless blocks stay headless, so the head cannot fall off
    have chain_headless : ∀ (ds : List (List (Sym Γ Λ))) (d : List (Sym Γ Λ)), Headless d →
        List.IsChain (fun a b => gB M a = b) (d :: ds) →
        Headless ((d :: ds).getLast (List.cons_ne_nil _ _)) := by
      intro ds
      induction ds with
      | nil => intro d hd _; simpa using hd
      | cons e ds ih =>
        intro d hd hch
        rw [List.isChain_cons_cons] at hch
        rw [List.getLast_cons_cons]
        exact ih e (hch.1 ▸ headless_gB hd) hch.2
    obtain ⟨q, T⟩ := C
    obtain ⟨L, h, R, hcL, hT⟩ := hc
    simp only at hT hcL
    subst hT hcL
    cases hM : M q h with
    | none => exact eval_dom_of_halt (by simp [TM0.step, hM])
    | some x =>
      obtain ⟨q', st⟩ := x
      have hstep : ∀ T', TM0.step M ⟨q, ⟨h, ListBlank.mk L, ListBlank.mk R⟩⟩ = some ⟨q', T'⟩ →
          Enc c' ⟨q', T'⟩ → (StateTransition.eval (TM0.step M) ⟨q, ⟨h, ListBlank.mk L,
            ListBlank.mk R⟩⟩).Dom :=
        fun T' hs he => eval_dom_of_step hs (halts_of_chain cs c' _ he hch hh')
      cases st with
      | write b =>
        exact hstep ⟨b, ListBlank.mk L, ListBlank.mk R⟩ (by simp [TM0.step, hM, Tape.write])
          ⟨L, b, R, by rw [← hgc, gB_blk_write hM], rfl⟩
      | move d =>
        cases d with
        | right =>
          cases R with
          | nil =>
            exfalso
            refine headless_of_haltHead_not (chain_headless cs c' ?_ hch) hh'
            rw [← hgc, gB_blk_right_nil hM]
            intro q₀ a₀ hm
            simp at hm
          | cons r R =>
            exact hstep ⟨r, ListBlank.mk (h :: L), ListBlank.mk R⟩
              (by simp [TM0.step, hM, Tape.move, ListBlank.cons_mk])
              ⟨h :: L, r, R, by rw [← hgc, gB_blk_right hM], rfl⟩
        | left =>
          cases L with
          | nil =>
            exfalso
            refine headless_of_haltHead_not (chain_headless cs c' ?_ hch) hh'
            rw [← hgc, gB_blk_left_nil hM]
            intro q₀ a₀ hm
            simp at hm
          | cons l L =>
            exact hstep ⟨l, ListBlank.mk L, ListBlank.mk (h :: R)⟩
              (by simp [TM0.step, hM, Tape.move, ListBlank.cons_mk])
              ⟨L, l, h :: R, by rw [← hgc, gB_blk_left hM], rfl⟩

theorem mk_replicate (n : ℕ) : ListBlank.mk (List.replicate n (default : Γ)) = ListBlank.mk [] :=
  Quotient.sound' (Or.inr ⟨n, by simp⟩)

theorem mk_append_replicate (l : List Γ) (n : ℕ) :
    ListBlank.mk (l ++ List.replicate n (default : Γ)) = ListBlank.mk l :=
  Quotient.sound' (Or.inr ⟨n, rfl⟩)

theorem enc_init {R₀ : List Γ} {c : List (Sym Γ Λ)} (hc : c ∈ InitPad (Λ := Λ) R₀) :
    Enc c (TM0.init R₀) := by
  obtain ⟨p, r, rfl⟩ := hc
  refine ⟨_, _, _, rfl, ?_⟩
  simp only [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', ListBlank.head_mk, ListBlank.tail_mk]
  rw [mk_replicate, mk_append_replicate]

theorem halts_of_sol {R₀ : List Γ} {w z : List (Sym Γ Λ)} (h : Sol M R₀ w z) :
    (StateTransition.eval (TM0.step M) (TM0.init R₀)).Dom := by
  obtain ⟨⟨c₀, cs, rfl, hsep, hinit, hhalt⟩, rfl, u, hu, hz⟩ := h
  rw [gW_hist, tailSep_hist (hsep c₀ (List.mem_cons_self ..)), List.append_assoc,
    show u ++ [sep] = hist [u] by simp [hist], ← hist_append] at hz
  have hsep' : ∀ d ∈ (c₀ :: cs).map (gB M), sep ∉ d := by
    intro d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
    exact sep_not_mem_slide (hsep c hc)
  have hsep'' : ∀ d ∈ cs ++ [u], sep ∉ d := by
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact hsep d (List.mem_cons_of_mem _ hd)
    · rw [List.mem_singleton.1 hd]; exact hu
  have e := hist_inj hsep' hsep'' hz
  -- consecutive blocks are related by `gB`
  have chain : ∀ (cs : List (List (Sym Γ Λ))) (c : List (Sym Γ Λ)) (u : List (Sym Γ Λ)),
      (c :: cs).map (gB M) = cs ++ [u] → List.IsChain (fun a b => gB M a = b) (c :: cs) := by
    intro cs
    induction cs with
    | nil => intro _ _ _; exact List.isChain_singleton _
    | cons d cs ih =>
      intro c u e
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at e
      rw [List.isChain_cons_cons]
      exact ⟨e.1, ih d u (by simpa using e.2)⟩
  exact halts_of_chain cs c₀ _ (enc_init hinit) (chain cs c₀ u e) hhalt

/-! ### Halting runs give solutions -/

/-- A halting run of `n` steps from a configuration encoded with room `n` on both sides gives a
chain of blocks ending in a halting head. -/
theorem chain_of_run :
    ∀ (l : List (TM0.Cfg Γ Λ)) (L : List Γ) (q : Λ) (h : Γ) (R : List Γ) (T : Tape Γ),
      T = (⟨h, ListBlank.mk L, ListBlank.mk R⟩ : Tape Γ) → l.length ≤ L.length →
      l.length ≤ R.length →
      List.IsChain (fun a b => b ∈ TM0.step M a) (⟨q, T⟩ :: l) →
      TM0.step M ((⟨q, T⟩ :: l).getLast (List.cons_ne_nil _ _)) = none →
      ∃ cs : List (List (Sym Γ Λ)), List.IsChain (fun a b => gB M a = b) (blk L q h R :: cs) ∧
        (∀ c ∈ cs, sep ∉ c) ∧ HaltHead M ((blk L q h R :: cs).getLast (List.cons_ne_nil _ _))
  | [], L, q, h, R, T, hT, _, _, _, hlast => by
    refine ⟨[], List.isChain_singleton _, by simp, ?_⟩
    subst hT
    simp only [List.getLast_singleton] at hlast ⊢
    cases hM : M q h with
    | none => exact ⟨q, h, by simp [blk], hM⟩
    | some x => simp [TM0.step, hM] at hlast
  | C' :: l, L, q, h, R, T, hT, hL, hR, hch, hlast => by
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hC', hch⟩ := hch
    rw [List.getLast_cons_cons] at hlast
    subst hT
    cases hM : M q h with
    | none => simp [TM0.step, hM] at hC'
    | some x =>
      obtain ⟨q', st⟩ := x
      simp only [TM0.step, hM, Option.map_some, Option.mem_def, Option.some.injEq] at hC'
      subst hC'
      simp only [List.length_cons] at hL hR
      cases st with
      | write b =>
        obtain ⟨cs, h1, h2, h3⟩ := chain_of_run l L q' b R _ rfl (by omega) (by omega) hch hlast
        refine ⟨blk L q' b R :: cs, ?_, ?_, ?_⟩
        · rw [List.isChain_cons_cons]; exact ⟨gB_blk_write hM, h1⟩
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact sep_not_mem_blk _ _ _ _
          · exact h2 c hc
        · simpa [List.getLast_cons_cons] using h3
      | move d =>
        cases d with
        | right =>
          obtain ⟨r, R', rfl⟩ : ∃ r R', R = r :: R' := by
            cases R with
            | nil => simp at hR
            | cons r R' => exact ⟨r, R', rfl⟩
          obtain ⟨cs, h1, h2, h3⟩ := chain_of_run l (h :: L) q' r R' _
            (by simp [Tape.move, ListBlank.cons_mk]) (by simp; omega) (by simp at hR; omega)
            hch hlast
          refine ⟨blk (h :: L) q' r R' :: cs, ?_, ?_, ?_⟩
          · rw [List.isChain_cons_cons]; exact ⟨gB_blk_right hM, h1⟩
          · intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact sep_not_mem_blk _ _ _ _
            · exact h2 c hc
          · simpa [List.getLast_cons_cons] using h3
        | left =>
          obtain ⟨a, L', rfl⟩ : ∃ a L', L = a :: L' := by
            cases L with
            | nil => simp at hL
            | cons a L' => exact ⟨a, L', rfl⟩
          obtain ⟨cs, h1, h2, h3⟩ := chain_of_run l L' q' a (h :: R) _
            (by simp [Tape.move, ListBlank.cons_mk]) (by simp at hL; omega) (by simp; omega)
            hch hlast
          refine ⟨blk L' q' a (h :: R) :: cs, ?_, ?_, ?_⟩
          · rw [List.isChain_cons_cons]; exact ⟨gB_blk_left hM, h1⟩
          · intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact sep_not_mem_blk _ _ _ _
            · exact h2 c hc
          · simpa [List.getLast_cons_cons] using h3

theorem chain_gB_map : ∀ (cs : List (List (Sym Γ Λ))) (c : List (Sym Γ Λ)),
    List.IsChain (fun a b => gB M a = b) (c :: cs) →
    (c :: cs).map (gB M) = cs ++ [gB M ((c :: cs).getLast (List.cons_ne_nil _ _))]
  | [], c, _ => by simp
  | d :: cs, c, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.map_cons, chain_gB_map cs d h.2, h.1, List.getLast_cons_cons]
    rfl

theorem gB_of_haltHead_blk {c : List (Sym Γ Λ)} (hc : ∃ L q h R, c = blk L q h R)
    (hh : HaltHead M c) : gB M c = c := by
  obtain ⟨L, q, h, R, rfl⟩ := hc
  obtain ⟨q₀, a, hm, hM⟩ := hh
  simp only [blk, List.mem_append, List.mem_map, List.mem_cons] at hm
  rcases hm with ⟨_, _, e⟩ | e | ⟨_, _, e⟩
  · exact absurd e (by simp)
  · obtain ⟨rfl, rfl⟩ := Sym.hd.inj e
    exact gB_blk_none hM
  · exact absurd e (by simp)

/-- Blocks of a chain from a block are blocks. -/
theorem chain_blk : ∀ (cs : List (List (Sym Γ Λ))) (c : List (Sym Γ Λ)),
    List.IsChain (fun a b => gB M a = b) (c :: cs) →
    HaltHead M ((c :: cs).getLast (List.cons_ne_nil _ _)) → (∃ L q h R, c = blk L q h R) →
    ∃ L q h R, (c :: cs).getLast (List.cons_ne_nil _ _) = blk L q h R
  | [], c, _, _, hc => by simpa using hc
  | d :: cs, c, hch, hh, hc => by
    rw [List.isChain_cons_cons] at hch
    rw [List.getLast_cons_cons] at hh ⊢
    refine chain_blk cs d hch.2 hh ?_
    obtain ⟨L, q, h, R, rfl⟩ := hc
    rw [← hch.1]
    cases hM : M q h with
    | none => exact ⟨L, q, h, R, gB_blk_none hM⟩
    | some x =>
      obtain ⟨q', st⟩ := x
      cases st with
      | write b => exact ⟨L, q', b, R, gB_blk_write hM⟩
      | move dir =>
        -- if the head falls off, everything afterwards is headless: impossible
        have chain_headless : ∀ (ds : List (List (Sym Γ Λ))) (e : List (Sym Γ Λ)), Headless e →
            List.IsChain (fun a b => gB M a = b) (e :: ds) →
            Headless ((e :: ds).getLast (List.cons_ne_nil _ _)) := by
          intro ds
          induction ds with
          | nil => intro e he _; simpa using he
          | cons e' ds ih =>
            intro e he hch
            rw [List.isChain_cons_cons] at hch
            rw [List.getLast_cons_cons]
            exact ih e' (hch.1 ▸ headless_gB he) hch.2
        cases dir with
        | right =>
          cases R with
          | cons r R => exact ⟨h :: L, q', r, R, gB_blk_right hM⟩
          | nil =>
            exfalso
            refine headless_of_haltHead_not (chain_headless cs d ?_ (hch.1 ▸ hch.2)) hh
            rw [← hch.1, gB_blk_right_nil hM]
            intro q₀ a₀ hm; simp at hm
        | left =>
          cases L with
          | cons l L => exact ⟨L, q', l, h :: R, gB_blk_left hM⟩
          | nil =>
            exfalso
            refine headless_of_haltHead_not (chain_headless cs d ?_ (hch.1 ▸ hch.2)) hh
            rw [← hch.1, gB_blk_left_nil hM]
            intro q₀ a₀ hm; simp at hm

theorem sol_of_halts {R₀ : List Γ} (h : (StateTransition.eval (TM0.step M) (TM0.init R₀)).Dom) :
    ∃ w z, Sol M R₀ w z := by
  obtain ⟨C, hC⟩ := Part.dom_iff_mem.1 h
  obtain ⟨hreach, hhalt⟩ := StateTransition.mem_eval.1 hC
  obtain ⟨l, hch, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hreach
  set n := l.length
  let c₀ : List (Sym Γ Λ) := blk (List.replicate n default) default R₀.headI
    (R₀.tail ++ List.replicate n default)
  have hT : (TM0.init R₀ : TM0.Cfg Γ Λ).Tape =
      ⟨R₀.headI, ListBlank.mk (List.replicate n default),
        ListBlank.mk (R₀.tail ++ List.replicate n default)⟩ := by
    simp only [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', ListBlank.head_mk, ListBlank.tail_mk]
    rw [mk_replicate, mk_append_replicate]
  obtain ⟨cs, h1, h2, h3⟩ := chain_of_run l (List.replicate n default) default R₀.headI
    (R₀.tail ++ List.replicate n default) _ hT (by simp [n]) (by simp [n])
    hch (by rw [show (⟨default, (TM0.init R₀).Tape⟩ : TM0.Cfg Γ Λ) = TM0.init R₀ from rfl, hlast]
            exact hhalt)
  have hsep : ∀ c ∈ c₀ :: cs, sep ∉ c := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact sep_not_mem_blk _ _ _ _
    · exact h2 c hc
  have hlastBlk := chain_blk cs c₀ h1 h3 ⟨_, _, _, _, rfl⟩
  refine ⟨hist (c₀ :: cs), gW M (hist (c₀ :: cs)),
    ⟨⟨c₀, cs, rfl, hsep, ⟨n, n, rfl⟩, h3⟩, rfl, ?_⟩⟩
  refine ⟨gB M ((c₀ :: cs).getLast (List.cons_ne_nil _ _)), ?_, ?_⟩
  · exact sep_not_mem_slide (hsep _ (List.getLast_mem _))
  · rw [gW_hist, chain_gB_map cs c₀ h1, tailSep_hist (sep_not_mem_blk _ _ _ _), hist_append]
    simp [hist]

/-- **Solutions exist iff the machine halts** (from the initial configuration of `R₀`). -/
theorem exists_sol_iff_halts {R₀ : List Γ} :
    (∃ w z, Sol M R₀ w z) ↔ (StateTransition.eval (TM0.step M) (TM0.init R₀)).Dom :=
  ⟨fun ⟨_, _, h⟩ => halts_of_sol h, sol_of_halts⟩

theorem sol_functional {R₀ : List Γ} {w z z' : List (Sym Γ Λ)} (h : Sol M R₀ w z)
    (h' : Sol M R₀ w z') : z = z' := h.2.1.trans h'.2.1.symm

theorem not_sol_nil {R₀ : List Γ} (z : List (Sym Γ Λ)) : ¬ Sol M R₀ [] z := by
  rintro ⟨⟨c₀, cs, e, -⟩, -⟩
  simp [hist_cons] at e

end FTS.Undec
