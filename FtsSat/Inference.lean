/-
# Back-inference: an exact structural characterisation

Each label `a` has a set of *relevant* factors `rel a j = true`; in all other factors it is a
τ-label (`RelTau`).  (Single-home labels are the case `rel a j ↔ home a = j`, but labels relevant
in several factors are allowed.)  In factor `j` a word behaves like its projection
`projR rel j w` onto the labels relevant in `j` (`reach_projR`).

A macro `L` admits **back-inference** (`Rect`) if for every choice of words `f j ∈ L`, one per
factor, there is `w ∈ L` with the same projection onto every factor as the word chosen there:
the factors' observations can be reassembled into a single underlying label sequence.

* `combinable_of_rect` : `Rect` ⇒ `L` is synchronisable in every FTS with this relevance
  structure.
* `rect_of_synchronisable_free` : conversely, synchronisability in the *free* FTS (each factor
  records its projection, `freeFTS`) implies `Rect`.  Hence (`rect_iff_free`) back-inference is
  exactly synchronisability for all FTS with the given relevance structure.
* `Rect.mul` : back-inference is closed under concatenation.
* `not_rect_kstar` : not under Kleene star: `(l₀ l₁)∗` for labels relevant in different factors.
* `not_rect_optional` : `{ε, l}` for a label relevant in two factors.
-/
import FtsSat.PerFactor

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {σ : ι → Type*}

section Rel

variable (rel : α → ι → Bool)

/-- Projection onto the labels relevant in factor `j`. -/
def projR (j : ι) (w : List α) : List α := w.filter fun a => rel a j

/-- Every label of `A` is τ in all factors in which it is not relevant. -/
def RelTau (F : FTS ι α σ) (A : Set α) : Prop := ∀ a ∈ A, ∀ j, rel a j = false → F.IsTau j a

/-- **Back-inference.** -/
def Rect (L : Language α) : Prop :=
  ∀ f : ι → List α, (∀ j, f j ∈ L) → ∃ w ∈ L, ∀ j, projR rel j w = projR rel j (f j)

variable {rel}

theorem projR_cons (j : ι) (a : α) (w : List α) :
    projR rel j (a :: w) = if rel a j then a :: projR rel j w else projR rel j w := by
  unfold projR; cases h : rel a j <;> simp [h]

theorem projR_append (j : ι) (u v : List α) :
    projR rel j (u ++ v) = projR rel j u ++ projR rel j v := List.filter_append ..

theorem reach_projR {F : FTS ι α σ} {A : Set α} (h : RelTau rel F A) {w : List α}
    (hw : Over A w) {j : ι} {s t : σ j} :
    F.Reach j s w t ↔ F.Reach j s (projR rel j w) t := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [over_cons] at hw
    rw [projR_cons]
    cases hr : rel a j
    · simp only [Bool.false_eq_true, ite_false]
      rw [reach_cons_of_tau (h a hw.1 j hr), ih hw.2]
    · simp only [ite_true, reach_cons]
      simp only [ih hw.2]

/-- **Back-inference implies synchronisability** in every FTS with this relevance structure. -/
theorem combinable_of_rect {F : FTS ι α σ} {A : Set α} (h : RelTau rel F A) {L : Language α}
    (hL : ∀ w ∈ L, Over A w) (hR : Rect rel L) : F.Combinable L := by
  intro f hf
  obtain ⟨w, hw, hproj⟩ := hR f hf
  refine ⟨w, hw, fun j s t hr => ?_⟩
  rw [reach_projR h (hL _ (hf j))] at hr
  rw [reach_projR h (hL w hw), hproj j]
  exact hr

theorem synchronisable_of_rect {F : FTS ι α σ} {A : Set α} (h : RelTau rel F A)
    {L : Language α} (hL : ∀ w ∈ L, Over A w) (hR : Rect rel L) : F.Synchronisable L :=
  (combinable_of_rect h hL hR).synchronisable

variable (rel) in
/-- The free FTS of a relevance structure: factor `j` records the projection of the word onto
the labels relevant in `j`. -/
def freeFTS : FTS ι α (fun _ => List α) where
  factor j :=
    { step := fun s a => {t | t = if rel a j then s ++ [a] else s}
      start := {[]}
      accept := Set.univ }

theorem reach_freeFTS {j : ι} {s t : List α} {w : List α} :
    (freeFTS rel).Reach j s w t ↔ t = s ++ projR rel j w := by
  induction w generalizing s with
  | nil => simp [projR]
  | cons a w ih =>
    rw [reach_cons, projR_cons]
    constructor
    · rintro ⟨m, hm, hr⟩
      rw [ih] at hr
      change m = _ at hm
      subst hm; subst hr
      cases rel a j <;> simp
    · intro ht
      refine ⟨if rel a j then s ++ [a] else s, rfl, ?_⟩
      rw [ih, ht]
      cases rel a j <;> simp

theorem relTau_freeFTS : RelTau rel (freeFTS rel) Set.univ := by
  intro a _ j hr s t
  change t = (if rel a j then s ++ [a] else s) ↔ t = s
  simp [hr]

/-- **Necessity**: synchronisability in the free FTS implies back-inference. -/
theorem rect_of_synchronisable_free {L : Language α} (h : (freeFTS rel).Synchronisable L) :
    Rect rel L := by
  intro f hf
  obtain ⟨w, hw, hr⟩ := h (fun _ => []) (fun j => projR rel j (f j)) fun j =>
    ⟨f j, hf j, reach_freeFTS.2 (by simp)⟩
  exact ⟨w, hw, fun j => by simpa using (reach_freeFTS.1 (hr j)).symm⟩

/-- **Exact characterisation of back-inference.** -/
theorem rect_iff_free {L : Language α} : Rect rel L ↔ (freeFTS rel).Synchronisable L :=
  ⟨fun h => synchronisable_of_rect relTau_freeFTS (fun _ _ _ _ => trivial) h,
   rect_of_synchronisable_free⟩

/-- Back-inference is closed under concatenation. -/
theorem Rect.mul {L K : Language α} (hL : Rect rel L) (hK : Rect rel K) : Rect rel (L * K) :=
  rect_iff_free.2 ((rect_iff_free.1 hL).mul (rect_iff_free.1 hK))

theorem rect_singleton (w : List α) : Rect rel {w} :=
  fun f hf => ⟨w, rfl, fun j => by rw [show f j = w from hf j]⟩

/-! ### Partial-order macros -/

variable (rel) in
/-- The trace class of `u` (over `A`): all words over `A` with the same projection onto every
factor as `u`, i.e. all linearisations of the partial order induced by `u` (labels without a
common relevant factor commute). -/
def traceClass (A : Set α) (u : List α) : Language α :=
  {w | Over A w ∧ ∀ j, projR rel j w = projR rel j u}

/-- **Partial-order macros admit back-inference**, also for labels relevant in several
factors. -/
theorem rect_traceClass {A : Set α} {u : List α} (hu : Over A u) :
    Rect rel (traceClass rel A u) := by
  intro f hf
  exact ⟨u, ⟨hu, fun _ => rfl⟩, fun j => ((hf j).2 j).symm⟩

theorem synchronisable_traceClass {F : FTS ι α σ} {A : Set α} (h : RelTau rel F A) {u : List α}
    (hu : Over A u) : F.Synchronisable (traceClass rel A u) :=
  synchronisable_of_rect h (fun _ hw => hw.1) (rect_traceClass hu)

/-! ### Non-examples -/

/-- `{ε, l}` does not admit back-inference if `l` is relevant in two different factors: one
factor may observe `l` while the other does not. -/
theorem not_rect_optional {l : α} {j₁ j₂ : ι} (hne : j₁ ≠ j₂) (h₁ : rel l j₁ = true)
    (h₂ : rel l j₂ = true) : ¬ Rect rel ({[], [l]} : Language α) := by
  classical
  intro h
  obtain ⟨w, hw, hp⟩ := h (fun j => if j = j₂ then [l] else []) fun j => by
    by_cases hj : j = j₂
    · simp only [hj, ite_true]; exact Or.inr rfl
    · simp only [hj, ite_false]; exact Or.inl rfl
  rcases hw with rfl | rfl
  · have := hp j₂; simp [projR, h₂] at this
  · have := hp j₁; simp [projR, h₁, hne] at this

/-- The relevance structure "label `b` is relevant exactly in factor `b`" on `Bool`. -/
def boolRel : Bool → Bool → Bool := fun a j => a == j

theorem projR_flatten_pair (Ws : List (List Bool)) (hW : ∀ y ∈ Ws, y = [false, true]) (j : Bool) :
    (projR boolRel j Ws.flatten).length = Ws.length := by
  induction Ws with
  | nil => rfl
  | cons y Ws ih =>
    rw [List.flatten_cons, projR_append, List.length_append,
      ih fun z hz => hW z (by simp [hz]), hW y (by simp)]
    cases j <;> simp [projR, boolRel, List.length_cons] <;> omega

/-- **Back-inference is not closed under Kleene star**: `(l₀ l₁)∗` for labels relevant in
different factors – factor `0` may observe `l₀ l₀` while factor `1` observes only `l₁`. -/
theorem not_rect_kstar : ¬ Rect boolRel (({[false, true]} : Language Bool)∗) := by
  intro h
  have hmem : ∀ n : ℕ, (List.replicate n [false, true]).flatten ∈
      (({[false, true]} : Language Bool)∗) := fun n =>
    Language.join_mem_kstar fun y hy => (List.eq_of_mem_replicate hy : y = _)
  obtain ⟨w, hw, hp⟩ := h (fun j => if j then (List.replicate 1 [false, true]).flatten
      else (List.replicate 2 [false, true]).flatten) fun j => by cases j <;> exact hmem _
  obtain ⟨Ws, rfl, hW⟩ := Language.mem_kstar.1 hw
  have hW' : ∀ y ∈ Ws, y = [false, true] := hW
  have e0 := congrArg List.length (hp false)
  have e1 := congrArg List.length (hp true)
  rw [projR_flatten_pair Ws hW'] at e0 e1
  simp [projR, boolRel] at e0 e1
  omega

/-! ### Consequences for labels relevant in several factors -/

theorem count_projR {c : α} [DecidableEq α] {j : ι} (hc : rel c j = true) (w : List α) :
    (projR rel j w).count c = w.count c :=
  List.count_filter (by simpa using hc)

/-- **Multi-factor labels are mandatory.**  If `L` admits back-inference and `c` is relevant in
two different factors, then all words of `L` contain `c` equally often. -/
theorem Rect.count_eq [DecidableEq α] {L : Language α} (hR : Rect rel L) {c : α} {j₁ j₂ : ι}
    (hne : j₁ ≠ j₂) (h₁ : rel c j₁ = true) (h₂ : rel c j₂ = true) {w w' : List α} (hw : w ∈ L)
    (hw' : w' ∈ L) : w.count c = w'.count c := by
  classical
  obtain ⟨v, -, hp⟩ := hR (fun j => if j = j₁ then w else w') fun j => by
    by_cases hj : j = j₁
    · simp only [hj, ite_true]; exact hw
    · simp only [hj, ite_false]; exact hw'
  have e1 := congrArg (List.count c) (hp j₁)
  have e2 := congrArg (List.count c) (hp j₂)
  simp only [ite_true, Ne.symm hne, ite_false, count_projR h₁, count_projR h₂] at e1 e2
  rw [← e1, e2]

theorem projR_pair (j : ι) (c₁ c₂ : α) :
    projR rel j [c₁, c₂] = (if rel c₁ j then [c₁] else []) ++ (if rel c₂ j then [c₂] else []) := by
  rw [projR_cons, projR_cons]
  cases rel c₁ j <;> cases rel c₂ j <;> rfl

/-- **Swapping two mandatory labels.**  `{c₁ c₂, c₂ c₁}` admits back-inference iff at most one
factor observes both labels (only that factor can tell the order). -/
theorem rect_pair_perm_iff {c₁ c₂ : α} (hne : c₁ ≠ c₂) :
    Rect rel ({[c₁, c₂], [c₂, c₁]} : Language α) ↔
      ∀ j k, rel c₁ j = true → rel c₂ j = true → rel c₁ k = true → rel c₂ k = true → j = k := by
  classical
  have hmem : ∀ w, w ∈ ({[c₁, c₂], [c₂, c₁]} : Language α) ↔ w = [c₁, c₂] ∨ w = [c₂, c₁] :=
    fun _ => Iff.rfl
  constructor
  · intro hR j k hj1 hj2 hk1 hk2
    by_contra hjk
    obtain ⟨w, hw, hp⟩ := hR (fun i => if i = j then [c₁, c₂] else [c₂, c₁]) fun i => by
      by_cases hi : i = j
      · simp only [hi, ite_true]; exact (hmem _).2 (Or.inl rfl)
      · simp only [hi, ite_false]; exact (hmem _).2 (Or.inr rfl)
    have ej := hp j
    have ek := hp k
    simp only [ite_true, Ne.symm hjk, ite_false] at ej ek
    rcases (hmem w).1 hw with rfl | rfl
    · rw [projR_pair, projR_pair] at ek; simp [hk1, hk2] at ek; exact hne ek.1
    · rw [projR_pair, projR_pair] at ej; simp [hj1, hj2] at ej; exact hne ej.2
  · intro h f hf
    -- the order observed by a factor seeing both labels (if any) is the order of the word
    by_cases hex : ∃ k, rel c₁ k = true ∧ rel c₂ k = true
    · obtain ⟨k, hk1, hk2⟩ := hex
      refine ⟨f k, hf k, fun j => ?_⟩
      by_cases hboth : rel c₁ j = true ∧ rel c₂ j = true
      · rw [h j k hboth.1 hboth.2 hk1 hk2]
      · rcases (hmem _).1 (hf k) with e | e <;> rcases (hmem _).1 (hf j) with e' | e' <;>
          rw [e, e']
        all_goals
          rw [projR_pair, projR_pair]
          cases h1 : rel c₁ j <;> cases h2 : rel c₂ j <;> simp_all
    · push Not at hex
      refine ⟨[c₁, c₂], (hmem _).2 (Or.inl rfl), fun j => ?_⟩
      rcases (hmem _).1 (hf j) with e | e
      · rw [e]
      · rw [e, projR_pair, projR_pair]
        cases h1 : rel c₁ j <;> cases h2 : rel c₂ j <;> simp_all

end Rel

/-! ### Two concrete non-examples -/

/-- `{ε, l₀, l₁}` (union without the combined words) is not synchronisable in `flipFTS`. -/
theorem not_synchronisable_flip_eps :
    ¬ flipFTS.Synchronisable ({[], [true], [false]} : Language Bool) := by
  intro h
  obtain ⟨w, hw, hr⟩ := h (fun _ => false) (fun _ => true) (fun i =>
    ⟨[i], by cases i; exacts [Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)], flip_reach i⟩)
  rcases hw with rfl | hw
  · exact absurd (reach_nil.1 (hr false)) (by decide)
  · exact flip_no_word hw hr

/-- Two factors with states `Bool` and one label: in factor `false` the label is a self-loop on
state `false` only (a precondition), in factor `true` it always leads to `true` (an effect
without precondition).  The label is idempotent in both factors. -/
def idemFTS : FTS Bool Unit (fun _ => Bool) where
  factor i :=
    { step := fun s _ => if i then {true} else (if s then ∅ else {false})
      start := Set.univ
      accept := Set.univ }

theorem isIdem_idemFTS (j : Bool) : idemFTS.IsIdem j () := by
  cases j
  · exact isIdem_of_loopOnly fun s t h => by
      cases s
      · simpa [idemFTS, FTS.T] using h
      · simp [idemFTS, FTS.T] at h
  · exact isIdem_of_const fun s s' t h => by simpa [idemFTS, FTS.T] using h

/-- **`l∗` is not synchronisable for idempotent non-τ labels** (whereas `l⁺` is,
`synchronisable_plus_of_idem`): factor `false` may stay with `l⁰` in a state where `l` is not
applicable, while factor `true` needs `l¹`. -/
theorem not_synchronisable_kstar_idem :
    ¬ idemFTS.Synchronisable (({[()]} : Language Unit)∗) := by
  intro h
  obtain ⟨w, -, hr⟩ := h (fun i => !i) (fun _ => true) fun i => by
    cases i
    · exact ⟨[], Language.nil_mem_kstar _, reach_nil.2 rfl⟩
    · exact ⟨[()], Language.join_mem_kstar (L := [[()]]) (fun y hy => by
          rw [List.mem_singleton.1 hy]; rfl),
        reach_singleton.2 (by simp [idemFTS, FTS.T])⟩
  cases w with
  | nil => exact absurd (reach_nil.1 (hr true)) (by decide)
  | cons a w =>
    obtain ⟨m, hm, -⟩ := reach_cons.1 (hr false)
    simp [idemFTS, FTS.T] at hm

end FTS
