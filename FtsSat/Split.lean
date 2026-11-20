/-
# Padded transition pruning and independent components

* `padPrune_exists_iff` (**padded transition pruning**): in factor `j`, a transition `(s, a, t)`
  may be removed if a kept transition `(s, a, t')` reaches `t` by a path of padding labels `D`
  (τ outside `j`, all their transitions kept).  Plans of the pruned task are plans of `F`; every
  plan `π` of `F` becomes a plan of the pruned task by inserting `D`-paths after the redirected
  steps (`padPrune_complete`: the result emulates `π` outside `j`).  Test: per factor and per
  `(s, a)`, backward `D`-reachability among the `a`-successors of `s`.
* `split_exists_iff` (**independent components**): if every label is τ on one side of a
  partition `p` of the factors, the task has a plan iff both sides have one (and the plans can be
  concatenated).  Test: connected components of the factor/label incidence graph.
-/
import FtsSat.Refine

namespace FTS

open NFA

universe u v w

variable {ι : Type u} {α : Type w} {σ : ι → Type v}

/-! ## Padded transition pruning -/

section PadPrune

variable (F : FTS ι α σ) (j : ι)

/-- Factor `j` with only the transitions satisfying `Keep`. -/
def pruneNFA (Keep : σ j → α → σ j → Prop) : NFA α (σ j) where
  step s a := {t | F.T j s a t ∧ Keep s a t}
  start := (F.factor j).start
  accept := (F.factor j).accept

variable {F j}

theorem pruneNFA_reach_of_over {Keep : σ j → α → σ j → Prop} {D : Set α}
    (hKeepD : ∀ s d t, d ∈ D → F.T j s d t → Keep s d t) :
    ∀ {u : List α} {s t : σ j}, Over D u → F.Reach j s u t →
      (F.replace j (F.pruneNFA j Keep)).Reach none s u t
  | [], s, t, _, hr => hr
  | d :: u, s, t, hu, hr => by
    obtain ⟨m, hm, hmt⟩ := reach_cons.1 hr
    have hd : d ∈ D := hu d (by simp)
    exact reach_cons.2 ⟨m, ⟨hm, hKeepD s d m hd hm⟩,
      pruneNFA_reach_of_over hKeepD (fun a ha => hu a (by simp [ha])) hmt⟩

/-- Every run of factor `j` becomes a run of the pruned factor by inserting padding, and the
new word emulates the old one outside `j`. -/
theorem padPrune_complete {Keep : σ j → α → σ j → Prop} {D : Set α}
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hKeepD : ∀ s d t, d ∈ D → F.T j s d t → Keep s d t)
    (hcov : ∀ s a t, F.T j s a t →
      ∃ t', F.T j s a t' ∧ Keep s a t' ∧ ∃ u, Over D u ∧ F.Reach j t' u t) :
    ∀ (π : List α) (s t : σ j), F.Reach j s π t →
      ∃ π', (F.replace j (F.pruneNFA j Keep)).Reach none s π' t ∧ F.Emul j π' π := by
  intro π
  induction π with
  | nil => intro s t hr; exact ⟨[], hr, emul_refl []⟩
  | cons a π ih =>
    intro s t hr
    obtain ⟨m, hm, hmt⟩ := reach_cons.1 hr
    obtain ⟨t', hT', hK', u, hu, hu'⟩ := hcov s a m hm
    obtain ⟨π', hr', he⟩ := ih m t hmt
    have hpad : F.Emul j u [] :=
      emul_nil_of_weakTau fun d hd i hi => isWeakTau_of_isTau (hD d (hu d hd) i hi)
    refine ⟨a :: (u ++ π'), reach_cons.2 ⟨t', ⟨hT', hK'⟩, reach_append.2
      ⟨m, pruneNFA_reach_of_over hKeepD hu hu', hr'⟩⟩, ?_⟩
    exact (emul_refl [a]).append (hpad.append he)

/-- Plans of the transformed task refine to plans of `F` along `EmRef` (`padPrune_exists_iff`). -/
theorem padPrune_soundBy (Keep : σ j → α → σ j → Prop) :
    (F.replace j (F.pruneNFA j Keep)).SoundBy F (F.EmRef j) := by
  refine replace_soundBy (fun x s => x = s) ?_ ?_ ?_
  · intro x hx
    exact ⟨x, hx, [], x, emul_refl [], reach_nil.2 rfl, rfl⟩
  · rintro x a y s rfl ⟨hT, -⟩
    exact ⟨[a], y, emul_refl [a], reach_singleton.2 hT, rfl⟩
  · rintro x s rfl hacc
    exact ⟨[], x, emul_refl [], reach_nil.2 rfl, hacc⟩

/-- **Padded transition pruning preserves plan existence.** -/
theorem padPrune_exists_iff (Keep : σ j → α → σ j → Prop) (D : Set α)
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hKeepD : ∀ s d t, d ∈ D → F.T j s d t → Keep s d t)
    (hcov : ∀ s a t, F.T j s a t →
      ∃ t', F.T j s a t' ∧ Keep s a t' ∧ ∃ u, Over D u ∧ F.Reach j t' u t) :
    (∃ π, (F.replace j (F.pruneNFA j Keep)).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π, hπ⟩
    exact (padPrune_soundBy Keep).solvable hπ
  · rintro ⟨π, hπ⟩
    obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ
    obtain ⟨π', hr', he⟩ := padPrune_complete hD hKeepD hcov π (s j) (t j) (hr j)
    refine ⟨π', isPlan_iff_reach.2 ⟨joinState (s j) (fun i => s i.1),
      joinState (t j) (fun i => t i.1), fun o => ?_, fun o => ?_, fun o => ?_⟩⟩
    · rcases o with _ | i
      · exact hs j
      · exact hs i.1
    · rcases o with _ | i
      · exact ht j
      · exact ht i.1
    · rcases o with _ | i
      · exact hr'
      · exact he i.1 i.2 _ _ (hr i.1)

end PadPrune

/-! ## Independent components -/

section Split

variable (F : FTS ι α σ)

/-- The factors satisfying `p`. -/
def restrictFactors (p : ι → Prop) : FTS {i // p i} α (fun i => σ i.1) where
  factor i := F.factor i.1

variable {F}

theorem isPlan_restrictFactors {p : ι → Prop} {π : List α} (h : F.IsPlan π) :
    (F.restrictFactors p).IsPlan π := by
  rw [isPlan_iff_forall_factor] at h ⊢
  exact fun i => h i.1

theorem reach_filter_of_tau {i : ι} {keep : α → Bool} (hk : ∀ a, keep a = false → F.IsTau i a) :
    ∀ {π : List α} {s t : σ i}, F.Reach i s π t → F.Reach i s (π.filter keep) t
  | [], s, t, hr => hr
  | a :: π, s, t, hr => by
    obtain ⟨m, hm, hmt⟩ := reach_cons.1 hr
    by_cases ha : keep a = true
    · rw [List.filter_cons_of_pos ha]
      exact reach_cons.2 ⟨m, hm, reach_filter_of_tau hk hmt⟩
    · have ha' : keep a = false := by simpa using ha
      rw [List.filter_cons_of_neg ha]
      rw [(hk a ha' s m).1 hm] at hmt
      exact reach_filter_of_tau hk hmt

/-- **Independent components.**  If every label is τ on all factors of one side of `p`, the
task has a plan iff both sides have one. -/
theorem split_exists_iff (p : ι → Prop)
    (hsep : ∀ a, (∀ i, p i → F.IsTau i a) ∨ (∀ i, ¬ p i → F.IsTau i a)) :
    (∃ π, F.IsPlan π) ↔
      (∃ π, (F.restrictFactors p).IsPlan π) ∧ (∃ π, (F.restrictFactors (fun i => ¬ p i)).IsPlan π) := by
  classical
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨⟨π, isPlan_restrictFactors hπ⟩, ⟨π, isPlan_restrictFactors hπ⟩⟩
  · rintro ⟨⟨π₁, h₁⟩, ⟨π₂, h₂⟩⟩
    -- `q a`: `a` does not touch the `p`-side; `r a`: `a` does not touch the other side
    let q : α → Bool := fun a => decide (∀ i, p i → F.IsTau i a)
    let r : α → Bool := fun a => decide (∀ i, ¬ p i → F.IsTau i a)
    obtain ⟨s₁, t₁, hs₁, ht₁, hr₁⟩ := isPlan_iff_reach.1 h₁
    obtain ⟨s₂, t₂, hs₂, ht₂, hr₂⟩ := isPlan_iff_reach.1 h₂
    let π₁' := π₁.filter fun a => !q a
    let π₂' := π₂.filter fun a => !r a
    have hq : ∀ a ∈ π₂', ∀ i, p i → F.IsTau i a := by
      intro a ha i hi
      have hra : r a = false := by
        have := (List.mem_filter.1 ha).2; simpa using this
      rcases hsep a with h | h
      · exact h i hi
      · exact (Bool.false_ne_true (hra.symm.trans (decide_eq_true h))).elim
    have hr : ∀ a ∈ π₁', ∀ i, ¬ p i → F.IsTau i a := by
      intro a ha i hi
      have hqa : q a = false := by
        have := (List.mem_filter.1 ha).2; simpa using this
      rcases hsep a with h | h
      · exact (Bool.false_ne_true (hqa.symm.trans (decide_eq_true h))).elim
      · exact h i hi
    refine ⟨π₁' ++ π₂', isPlan_iff_reach.2
      ⟨fun i => if h : p i then s₁ ⟨i, h⟩ else s₂ ⟨i, h⟩,
       fun i => if h : p i then t₁ ⟨i, h⟩ else t₂ ⟨i, h⟩, fun i => ?_, fun i => ?_, fun i => ?_⟩⟩
    · by_cases h : p i
      · simp only [dif_pos h]; exact hs₁ ⟨i, h⟩
      · simp only [dif_neg h]; exact hs₂ ⟨i, h⟩
    · by_cases h : p i
      · simp only [dif_pos h]; exact ht₁ ⟨i, h⟩
      · simp only [dif_neg h]; exact ht₂ ⟨i, h⟩
    · by_cases h : p i
      · simp only [dif_pos h]
        refine reach_append.2 ⟨t₁ ⟨i, h⟩, ?_, (reach_of_tau fun a ha => hq a ha i h).2 rfl⟩
        have : F.Reach i (s₁ ⟨i, h⟩) π₁ (t₁ ⟨i, h⟩) := hr₁ ⟨i, h⟩
        exact reach_filter_of_tau (fun a ha => by
          simp only [Bool.not_eq_false', q, decide_eq_true_eq] at ha; exact ha i h) this
      · simp only [dif_neg h]
        refine reach_append.2 ⟨s₂ ⟨i, h⟩, (reach_of_tau fun a ha => hr a ha i h).2 rfl, ?_⟩
        have : F.Reach i (s₂ ⟨i, h⟩) π₂ (t₂ ⟨i, h⟩) := hr₂ ⟨i, h⟩
        exact reach_filter_of_tau (fun a ha => by
          simp only [Bool.not_eq_false', r, decide_eq_true_eq] at ha; exact ha i h) this

end Split

end FTS
