/-
# More on transformations: composition, iteration, further drop rules

* `Sound.trans` : sound transformations compose (plans of the twice-transformed task expand in
  two stages to plans of `F`).
* `isTau_extend_inl`, `isTau_extend_inr`, `homeTau_extend` : the transformed task keeps the
  "home factor" structure – old labels stay τ where they were, and a new label whose words only
  use labels local to factor `i` is again local to `i`.  Hence the trace constructions
  (`FtsSat.Trace`) can be iterated, e.g. union of closures `l⁺ ∪ l'⁺`-style macros.
* `orderedUnion` : `{ε, l, l', l l'}` (without `l' l`) is already synchronisable for labels
  local to two factors (product of two optional local labels); the union of `FtsSat.Trace` adds
  the other order.
* further drop rules (fixed initial/goal states, via `DroppableAt`):
  - `droppableAt_of_loopOnly` : labels with only self-loops (in every factor) can be dropped;
  - `cover_of_dominated_word` : a label dominated by a word of kept labels can be dropped.
* `prefix_not_synchronisable` : the prefix language `{ε, l, l l'}` of two labels local to
  different factors is *not* synchronisable in general – a macro must be closed under
  combining the factor-wise choices (cf. `traceLang`).
-/
import FtsSat.Trace

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {β : Type*} {γ : Type*} {σ : ι → Type*}

/-! ## Composition -/

section Compose

variable {F : FTS ι α σ} {L : β → Language α} {L₂ : γ → Language (α ⊕ β)}

/-- **Sound transformations compose.** -/
theorem Sound.trans (h₁ : F.Sound L) (h₂ : (F.extend L).Sound L₂) {π'' : List ((α ⊕ β) ⊕ γ)}
    (h : ((F.extend L).extend L₂).IsPlan π'') :
    ∃ π' ∈ expand L₂ π'', ∃ π ∈ expand L π', F.IsPlan π := by
  obtain ⟨π', hπ', hp'⟩ := h₂ π'' h
  obtain ⟨π, hπ, hp⟩ := h₁ π' hp'
  exact ⟨π', hπ', π, hπ, hp⟩

/-- Synchronisable transformations can be iterated: plan existence is preserved. -/
theorem exists_plan_extend_extend_iff (h₁ : ∀ b, F.Synchronisable (L b))
    (h₂ : ∀ c, (F.extend L).Synchronisable (L₂ c)) :
    (∃ π, ((F.extend L).extend L₂).IsPlan π) ↔ ∃ π, F.IsPlan π :=
  (exists_plan_extend_iff h₂).trans (exists_plan_extend_iff h₁)

end Compose

/-! ## The home structure is preserved -/

section Home

variable {F : FTS ι α σ} {L : β → Language α}

theorem isTau_extend_inl {j : ι} {a : α} (h : F.IsTau j a) :
    (F.extend L).IsTau j (Sum.inl a) := h

theorem isTau_extend_inr {j : ι} {b : β} (hne : (L b).Nonempty)
    (h : ∀ w ∈ L b, ∀ s t : σ j, F.Reach j s w t ↔ t = s) :
    (F.extend L).IsTau j (Sum.inr b) := by
  intro s t
  constructor
  · rintro ⟨w, hw, hr⟩; exact (h w hw s t).1 hr
  · intro e
    subst e
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, hw, (h w hw _ _).2 rfl⟩

/-- A nonempty macro over labels that are local to factor `i` is again local to `i`. -/
theorem isTau_extend_inr_of_localWords {i j : ι} (hj : j ≠ i) {b : β} (hne : (L b).Nonempty)
    (hL : L b ≤ F.localWords i) : (F.extend L).IsTau j (Sum.inr b) :=
  isTau_extend_inr hne fun _ hw _ _ => reach_of_tau fun a ha => hL hw a ha j hj

/-- The home structure extends to the transformed task: give every new label `b` the home
`homeB b`, provided its words only use labels local to `homeB b`. -/
theorem homeTau_extend [DecidableEq ι] {home : α → ι} {A : Set α} (h : F.HomeTau home A)
    (homeB : β → ι) (hne : ∀ b, (L b).Nonempty) (hL : ∀ b, L b ≤ F.localWords (homeB b)) :
    (F.extend L).HomeTau (Sum.elim home homeB) {x | Sum.elim (· ∈ A) (fun _ => True) x} := by
  rintro (a | b) hx j hj
  · exact isTau_extend_inl (h a hx j hj)
  · exact isTau_extend_inr_of_localWords hj (hne b) (hL b)

end Home

/-! ## Ordered union and a non-example -/

section Union

variable {F : FTS ι α σ}

/-- `{ε, l} · {ε, l'} = {ε, l, l', l l'}` for `l` local to `i`, `l'` local to `i'`. -/
theorem synchronisable_orderedUnion {l l' : α} {i i' : ι} (hl : ∀ j ≠ i, F.IsTau j l)
    (hl' : ∀ j ≠ i', F.IsTau j l') :
    F.Synchronisable (({[], [l]} : Language α) * {[], [l']}) := by
  have opt : ∀ (k : ι) (x : α), (∀ j ≠ k, F.IsTau j x) →
      F.Synchronisable ({[], [x]} : Language α) := by
    intro k x hx
    refine synchronisable_of_words_local (i := k) fun w hw a ha j hj => ?_
    rcases hw with rfl | rfl
    · exact absurd ha List.not_mem_nil
    · rw [List.mem_singleton.1 ha]; exact hx j hj
  exact (opt i l hl).mul (opt i' l' hl')

/-- **Non-example: prefix closures.**  Two flip factors (`flipFTS`, label `i` flips factor
`i`): the prefixes `{ε, [false], [false, true]}` of `[false, true]` do not form a synchronisable
language – factor `true` may flip while factor `false` does not. -/
theorem prefix_not_synchronisable :
    ¬ flipFTS.Synchronisable ({[], [false], [false, true]} : Language Bool) := by
  intro h
  obtain ⟨w, hw, hr⟩ := h (fun _ => false) (fun i => i) fun i => by
    cases i
    · exact ⟨[], Or.inl rfl, reach_nil.2 rfl⟩
    · exact ⟨[false, true], Or.inr (Or.inr rfl), by
        refine reach_cons.2 ⟨false, by exact rfl, reach_cons.2 ⟨true, by exact rfl,
          reach_nil.2 rfl⟩⟩⟩
  rcases hw with rfl | rfl | rfl
  · exact absurd (reach_nil.1 (hr true)) (by decide)
  · obtain ⟨m, hm, hm'⟩ := reach_cons.1 (hr true)
    rw [reach_nil] at hm'; subst hm'
    simp [flipFTS, FTS.T] at hm
  · obtain ⟨m, hm, hm'⟩ := reach_cons.1 (hr false)
    obtain ⟨m', hm'', hm'''⟩ := reach_cons.1 hm'
    rw [reach_nil] at hm'''
    simp [flipFTS, FTS.T] at hm hm''
    simp_all

end Union

/-! ## Further drop rules -/

section DropRules

variable {F : FTS ι α σ} {K : Set α}

/-- Labels that only have self-loops (in every factor) can be dropped: they are covered by the
empty word. -/
theorem droppableAt_of_loopOnly (h : ∀ d ∉ K, ∀ i (s t : σ i), F.T i s d t → t = s) :
    F.DroppableAt K :=
  DroppableAt.of_sync_cover (fun _ => 1) (fun _ _ w hw a ha => by
      rw [(Language.mem_one w).1 hw] at ha; exact absurd ha List.not_mem_nil)
    (fun _ _ => synchronisable_one)
    fun d hd i s t hst => ⟨[], (Language.mem_one _).2 rfl, reach_nil.2 (h d hd i s t hst)⟩

/-- A label dominated by a word `u` (every transition of `d`, in every factor, is one of `u`)
is covered by `{u}`. -/
theorem cover_of_dominated_word {d : α} {u : List α}
    (h : ∀ i (s t : σ i), F.T i s d t → F.Reach i s u t) : F.Covers {u} d :=
  fun i s t hst => ⟨u, rfl, h i s t hst⟩

/-- Labels dominated by words of kept labels can be dropped. -/
theorem droppableAt_of_dominated_word (u : α → List α) (hu : ∀ d ∉ K, Over K (u d))
    (h : ∀ d ∉ K, ∀ i (s t : σ i), F.T i s d t → F.Reach i s (u d) t) : F.DroppableAt K :=
  DroppableAt.of_sync_cover (fun d => {u d})
    (fun d hd w hw => by rw [show w = u d from hw]; exact hu d hd)
    (fun _ _ => synchronisable_singleton _)
    fun d hd => cover_of_dominated_word (h d hd)

end DropRules

end FTS
