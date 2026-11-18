/-
# Trace languages: union, parallel steps, and collapsing local labels

Assume every label `a ∈ A` is relevant in a single *home* factor `home a`, i.e. τ in all other
factors.  Then in factor `j` a word over `A` behaves exactly like its *projection*
`proj j w` onto the labels with home `j` (`reach_proj`): which labels occurred in which order
*within* factor `j` can be read off the state change of factor `j`, and labels of different
factors commute.

**Trace languages.**  For constraints `P j` on the projections, the language
`traceLang A P = {w over A | ∀ j, proj j w ∈ P j}` is synchronisable whenever there are finitely
many factors (`synchronisable_traceLang`): for words chosen by the individual factors, the
concatenation of their projections is a common word.

Instances:
* **Union** (`unionLang`, `mem_unionLang_iff`): for labels `l`, `l'` with different homes, the
  language `{ε, l, l', l l', l' l}` (`P (home l) = {ε, l}`, `P (home l') = {ε, l'}`).  Adding it
  and dropping `l` and `l'` gives a plan correspondence (`union_correspondence`).
* **Parallel steps** (`parStep`): all words over `A` using, per factor, at most one label of that
  factor once – a parallel step of labels of pairwise different factors, as one label.
* **Collapsing all local labels** (`synchronisable_kstar_local`): the set of *all* words over
  `A` – any sequence of single-factor labels is one macro label.
* the general correspondence `trace_correspondence`.

**Optional labels in general** (`synchronisable_optional_iff`): for a label `l` relevant in
several factors, `{ε, l}` is synchronisable iff a mixed product transition (some factors stay
without applying `l`, others apply `l`) never exists – i.e. whether `l` was applied must be
inferable from the global state change.
-/
import FtsSat.Catalogue

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {σ : ι → Type*}

theorem reach_cons_of_tau {F : FTS ι α σ} {j : ι} {a : α} (ha : F.IsTau j a) {w : List α}
    {s t : σ j} : F.Reach j s (a :: w) t ↔ F.Reach j s w t := by
  rw [reach_cons]
  constructor
  · rintro ⟨m, h1, h2⟩; rw [ha] at h1; subst h1; exact h2
  · intro h; exact ⟨s, (ha s s).2 rfl, h⟩

/-! ## Projections -/

section Proj

variable [DecidableEq ι] (home : α → ι)

/-- The projection of a word onto the labels with home `j`. -/
def proj (j : ι) (w : List α) : List α := w.filter fun a => decide (home a = j)

variable {home}

@[simp] theorem proj_nil (j : ι) : proj home j [] = [] := rfl

theorem proj_cons_of_eq {j : ι} {a : α} (h : home a = j) (w : List α) :
    proj home j (a :: w) = a :: proj home j w := by
  simp [proj, h]

theorem proj_cons_of_ne {j : ι} {a : α} (h : home a ≠ j) (w : List α) :
    proj home j (a :: w) = proj home j w := by
  simp [proj, h]

theorem proj_append (j : ι) (u v : List α) :
    proj home j (u ++ v) = proj home j u ++ proj home j v := List.filter_append ..

theorem proj_proj (j k : ι) (w : List α) :
    proj home j (proj home k w) = if k = j then proj home j w else [] := by
  induction w with
  | nil => split_ifs <;> rfl
  | cons a w ih =>
    by_cases hk : home a = k
    · rw [proj_cons_of_eq hk]
      by_cases hj : home a = j
      · rw [proj_cons_of_eq hj, proj_cons_of_eq hj, ih]
        subst hk; simp [hj]
      · rw [proj_cons_of_ne hj, proj_cons_of_ne hj, ih]
    · rw [proj_cons_of_ne hk, ih]
      split_ifs with hkj
      · subst hkj; rw [proj_cons_of_ne hk]
      · rfl

/-- Projecting a concatenation of projections along a duplicate-free list of factors. -/
theorem proj_flatMap {ks : List ι} (hks : ks.Nodup) (x : ι → List α) (j : ι) :
    proj home j (ks.flatMap fun k => proj home k (x k)) =
      if j ∈ ks then proj home j (x j) else [] := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hks
    rw [List.flatMap_cons, proj_append, proj_proj, ih hks.2]
    by_cases hkj : k = j
    · subst hkj; simp [hks.1]
    · simp [hkj, Ne.symm hkj]

theorem proj_sublist (j : ι) (w : List α) : (proj home j w).Sublist w := List.filter_sublist

variable {F : FTS ι α σ} {A : Set α}

/-- Every label of `A` is τ outside its home factor. -/
def HomeTau (F : FTS ι α σ) (home : α → ι) (A : Set α) : Prop :=
  ∀ a ∈ A, ∀ j ≠ home a, F.IsTau j a

/-- **In factor `j`, a word over `A` behaves like its projection onto factor `j`.** -/
theorem reach_proj (h : F.HomeTau home A) {w : List α} (hw : Over A w) {j : ι} {s t : σ j} :
    F.Reach j s w t ↔ F.Reach j s (proj home j w) t := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [over_cons] at hw
    by_cases ha : home a = j
    · rw [proj_cons_of_eq ha, reach_cons, reach_cons]
      simp only [ih hw.2]
    · rw [proj_cons_of_ne ha, reach_cons_of_tau (h a hw.1 j (Ne.symm ha)), ih hw.2]

end Proj

/-! ## Trace languages -/

section TraceLang

variable [DecidableEq ι] {home : α → ι} {F : FTS ι α σ} {A : Set α}

variable (home) in
/-- Words over `A` whose projection onto every factor `j` satisfies the constraint `P j`. -/
def traceLang (A : Set α) (P : ι → Language α) : Language α :=
  {w | Over A w ∧ ∀ j, proj home j w ∈ P j}

/-- **Trace languages are synchronisable** (finitely many factors). -/
theorem combinable_traceLang [Fintype ι] (h : F.HomeTau home A) (P : ι → Language α) :
    F.Combinable (traceLang home A P) := by
  intro f hf
  let ks : List ι := Finset.univ.toList
  have hks : ks.Nodup := Finset.nodup_toList _
  let w := ks.flatMap fun k => proj home k (f k)
  have hproj : ∀ j, proj home j w = proj home j (f j) := by
    intro j
    rw [proj_flatMap hks]
    simp [ks]
  have hwA : Over A w := by
    intro a ha
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 ha
    exact (hf k).1 a ((proj_sublist k (f k)).subset hk)
  refine ⟨w, ⟨hwA, fun j => (hproj j) ▸ (hf j).2 j⟩, fun j s t hr => ?_⟩
  rw [reach_proj h (hf j).1] at hr
  rw [reach_proj h hwA, hproj j]
  exact hr

theorem synchronisable_traceLang [Fintype ι] (h : F.HomeTau home A) (P : ι → Language α) :
    F.Synchronisable (traceLang home A P) :=
  (combinable_traceLang h P).synchronisable

theorem singleton_mem_traceLang {P : ι → Language α} {a : α} (ha : a ∈ A)
    (hP : [a] ∈ P (home a)) (hP0 : ∀ j ≠ home a, [] ∈ P j) : [a] ∈ traceLang home A P := by
  refine ⟨by simpa [Over] using ha, fun j => ?_⟩
  by_cases hj : home a = j
  · subst hj; rw [proj_cons_of_eq rfl]; exact hP
  · rw [proj_cons_of_ne hj]; exact hP0 j (Ne.symm hj)

/-- **Trace transformation, then drop**: add a trace language and drop original labels whose
one-letter words belong to it.  Plans correspond. -/
theorem trace_correspondence [Fintype ι] (h : F.HomeTau home A) (P : ι → Language α)
    (D : Set α) (hD : ∀ d ∈ D, [d] ∈ traceLang home A P) :
    let L : Unit → Language α := fun _ => traceLang home A P
    (∀ π', ((F.extend L).restrict (keepNot D)).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot D)).IsPlan π' ∧
      π ∈ expand L π') :=
  extend_drop_correspondence (fun _ => synchronisable_traceLang h P) D fun d hd => ⟨(), hD d hd⟩

/-! ### Collapsing all local labels -/

/-- **All words over single-factor labels form one synchronisable macro.** -/
theorem synchronisable_kstar_local [Fintype ι] (h : F.HomeTau home A) :
    F.Synchronisable {w | Over A w} := by
  have := synchronisable_traceLang h (fun _ => (Set.univ : Set (List α)))
  refine (Synchronisable.of_subset_of_sim this (fun w hw => hw.1) fun v hv => ?_)
  exact ⟨v, ⟨hv, fun _ => Set.mem_univ _⟩, fun _ _ _ hr => hr⟩

/-! ### Parallel steps -/

variable (home) in
/-- Per factor: nothing, or a single label of `A` with home `j`. -/
def parP (A : Set α) (j : ι) : Language α := {w | w = [] ∨ ∃ a ∈ A, home a = j ∧ w = [a]}

variable (home) in
/-- **Parallel steps**: words over `A` with at most one label per factor, each at most once. -/
def parStep (A : Set α) : Language α := traceLang home A (parP home A)

theorem synchronisable_parStep [Fintype ι] (h : F.HomeTau home A) :
    F.Synchronisable (parStep home A) :=
  synchronisable_traceLang h _

/-- Add the parallel-step macro and drop all labels of `A`: plans correspond. -/
theorem parStep_correspondence [Fintype ι] (h : F.HomeTau home A) :
    let L : Unit → Language α := fun _ => parStep home A
    (∀ π', ((F.extend L).restrict (keepNot A)).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot A)).IsPlan π' ∧
      π ∈ expand L π') :=
  trace_correspondence h _ A fun d hd =>
    singleton_mem_traceLang hd (Or.inr ⟨d, hd, rfl, rfl⟩) fun _ _ => Or.inl rfl

/-! ### Union of two labels -/

variable (home) in
/-- The constraints of the union of `l` and `l'`: at most one `l` in its home factor, at most one
`l'` in its home factor. -/
def unionP (l l' : α) (j : ι) : Language α :=
  {w | w = [] ∨ (home l = j ∧ w = [l]) ∨ (home l' = j ∧ w = [l'])}

variable (home) in
/-- **The union of two labels** `l`, `l'`. -/
def unionLang (l l' : α) : Language α := traceLang home {l, l'} (unionP home l l')

/-- For labels with different homes, the union consists of exactly the words
`ε, l, l', l l', l' l`. -/
theorem mem_unionLang_iff {l l' : α} (hll' : home l ≠ home l') {w : List α} :
    w ∈ unionLang home l l' ↔ w = [] ∨ w = [l] ∨ w = [l'] ∨ w = [l, l'] ∨ w = [l', l] := by
  have hne : l ≠ l' := fun e => hll' (congrArg home e)
  have hP : ∀ j, ∀ x, x ∈ unionP home l l' j ↔
      x = [] ∨ (home l = j ∧ x = [l]) ∨ (home l' = j ∧ x = [l']) := fun _ _ => Iff.rfl
  constructor
  · rintro ⟨hA, hpj⟩
    have h1 := (hP _ _).1 (hpj (home l))
    have h2 := (hP _ _).1 (hpj (home l'))
    match w, hA with
    | [], _ => exact Or.inl rfl
    | [a], hA =>
      rcases (by simpa [Over] using hA : a = l ∨ a = l') with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | [a, b], hA =>
      have ha : a = l ∨ a = l' := by simpa using hA a (by simp)
      have hb : b = l ∨ b = l' := by simpa using hA b (by simp)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp [proj] at h1
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · simp [proj, hll'] at h2
    | a :: b :: c :: w, hA =>
      exfalso
      have ha : a = l ∨ a = l' := by simpa using hA a (by simp)
      have hb : b = l ∨ b = l' := by simpa using hA b (by simp)
      have hc : c = l ∨ c = l' := by simpa using hA c (by simp)
      -- two of `a, b, c` are equal, contradicting the projection constraints
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        simp [proj, hll', Ne.symm hll'] at h1 h2
  · intro hw
    have hA : Over {l, l'} w := by
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [Over]
    refine ⟨hA, fun j => ?_⟩
    by_cases hj : home l = j <;> by_cases hj' : home l' = j <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [proj, unionP] <;> first | exact Or.inl rfl | exact Or.inr rfl | rfl

/-- **The union transformation.**  If `l` and `l'` are each relevant in a single factor, and these
factors are different, then the union `{ε, l, l', l l', l' l}` is synchronisable … -/
theorem synchronisable_unionLang [Fintype ι] {l l' : α} (h : F.HomeTau home {l, l'}) :
    F.Synchronisable (unionLang home l l') :=
  synchronisable_traceLang h _

/-- … and adding it and dropping `l` and `l'` gives a plan correspondence. -/
theorem union_correspondence [Fintype ι] {l l' : α} (h : F.HomeTau home {l, l'}) :
    let L : Unit → Language α := fun _ => unionLang home l l'
    (∀ π', ((F.extend L).restrict (keepNot {l, l'})).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot {l, l'})).IsPlan π' ∧
      π ∈ expand L π') :=
  trace_correspondence h _ {l, l'} fun d hd => by
    rcases hd with rfl | rfl
    · exact singleton_mem_traceLang (by simp) (Or.inr (Or.inl ⟨rfl, rfl⟩)) fun _ _ => Or.inl rfl
    · exact singleton_mem_traceLang (by simp) (Or.inr (Or.inr ⟨rfl, rfl⟩))
        fun _ _ => Or.inl rfl

end TraceLang

/-! ## Optional labels relevant in several factors -/

section Optional

variable {F : FTS ι α σ}

/-- **Optional labels.**  `{ε, l}` is synchronisable iff every product "transition" in which each
factor either stays or applies `l` is a real one: all stay, or all apply `l`. -/
theorem synchronisable_optional_iff {l : α} :
    F.Synchronisable ({[], [l]} : Language α) ↔
      ∀ s m : ∀ i, σ i, (∀ i, m i = s i ∨ F.T i (s i) l (m i)) →
        m = s ∨ ∀ i, F.T i (s i) l (m i) := by
  have hmem : ∀ w, w ∈ ({[], [l]} : Language α) ↔ w = [] ∨ w = [l] := fun _ => Iff.rfl
  constructor
  · intro h s m hsm
    obtain ⟨w, hw, hr⟩ := h s m fun i => by
      rcases hsm i with e | e
      · exact ⟨[], (hmem _).2 (Or.inl rfl), reach_nil.2 e⟩
      · exact ⟨[l], (hmem _).2 (Or.inr rfl), reach_singleton.2 e⟩
    rcases (hmem _).1 hw with rfl | rfl
    · exact Or.inl (funext fun i => reach_nil.1 (hr i))
    · exact Or.inr fun i => reach_singleton.1 (hr i)
  · intro h s m hsm
    have : ∀ i, m i = s i ∨ F.T i (s i) l (m i) := fun i => by
      obtain ⟨w, hw, hr⟩ := hsm i
      rcases (hmem _).1 hw with rfl | rfl
      · exact Or.inl (reach_nil.1 hr)
      · exact Or.inr (reach_singleton.1 hr)
    rcases h s m this with rfl | h'
    · exact ⟨[], (hmem _).2 (Or.inl rfl), fun i => reach_nil.2 rfl⟩
    · exact ⟨[l], (hmem _).2 (Or.inr rfl), fun i => reach_singleton.2 (h' i)⟩

end Optional

end FTS
