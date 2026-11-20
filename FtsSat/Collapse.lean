/-
# Collapse: quotient, baking and label deletion in one step, with a simple test

`FtsSat.Refine` gives the ∃-refinement principle for replacing a factor.  This module packages
the strongest single-factor instance together with a **test that is a partition refinement**
on factor `j` alone, and adds further ∃-refinable transformations.

* `collapseNFA P h D` : the factor `j`, restricted to an invariant `P` (e.g. its reachable
  states), quotiented along `h`, with the padding labels `D` (τ outside `j`) deleted and baked
  into the remaining labels (`x -a-> y` iff some `s ∈ x` does `D∗ a` into `y`), and goals closed
  under `D∗`.
* `CollapseTest` : `h` is a bisimulation of the `D`-saturated relation `s =a=> t` (`s -D∗a-> t`,
  `a ∉ D`) on `P` that respects "a goal is `D∗`-reachable".  The coarsest such `h` is computed by
  ordinary partition refinement on factor `j`.
* `collapse_exists_iff` : under the test, plan existence is preserved.  `collapse_filter` : every
  plan of `F` minus its `D`-labels is a plan of the collapsed task (so plans get shorter).
  Plans of the collapsed task refine to plans of `F` by inserting `D`-paths of factor `j`.
* Special cases of the test:
  - `collapseTest_id` : `h = id` (pure in-place baking) always passes;
  - `collapseTest_of_connected` : classes connected by `D`-paths (local SCC collapse);
  - `collapseTest_free` : one class -- **free factor**: every non-padding label usable in `P` is
    `D∗`-enabled from every state of `P`, and a goal is `D∗`-reachable from every state of `P`.
    Then factor `j` disappears entirely (`collapse_free_exists_iff`).
* `group_collapse_exists_iff` : the same for a group of factors (merged first); padding labels
  are those that are τ outside the group, and plan extraction needs paths in the product of the
  group (SAT / search).
* `relabel_exists_iff` (**∃-label merging**): labels `b` and `r b` that behave identically in all
  factors but `j` are merged into `r b`, whose transitions in `j` become the union.  Plan
  extraction chooses, per step, which original label was meant (a path search in factor `j`).
* `padded_dominance_exists_iff` (**padded dominance**): a label `d` can be dropped if outside
  its home factor it is subsumed by a kept label `dom d`, and in the home factor every
  `d`-transition is realised by `p d · dom d · q d` with padding words `p d`, `q d` local to the
  home factor.
-/
import FtsSat.Refine

namespace FTS

open NFA

universe u v w

variable {ι : Type u} {α : Type w} {σ : ι → Type v}

section Collapse

variable (F : FTS ι α σ) (j : ι)

/-- `s =a=> t`: a `D`-padding path followed by `a`. -/
def DStep (D : Set α) (s : σ j) (a : α) (t : σ j) : Prop :=
  ∃ u, Over D u ∧ F.Reach j s (u ++ [a]) t

/-- A goal state of `j` is reachable from `s` by a `D`-padding path. -/
def DGoal (D : Set α) (s : σ j) : Prop :=
  ∃ u t, Over D u ∧ F.Reach j s u t ∧ t ∈ (F.factor j).accept

/-- The collapsed factor. -/
def collapseNFA (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α) : NFA α τ where
  step x a := {y | a ∉ D ∧ ∃ s t, P s ∧ h s = x ∧ F.DStep j D s a t ∧ h t = y}
  start := {x | ∃ s ∈ (F.factor j).start, h s = x}
  accept := {x | ∃ s, P s ∧ h s = x ∧ F.DGoal j D s}

/-- **The test**: on `P`, `h` is a bisimulation of the `D`-saturated relation that respects
`D∗`-reachability of goals. -/
structure CollapseTest (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α) : Prop where
  step : ∀ s s₁ a t₁, P s → P s₁ → h s = h s₁ → a ∉ D → F.DStep j D s₁ a t₁ →
    ∃ t, F.DStep j D s a t ∧ h t = h t₁
  goal : ∀ s s₁, P s → P s₁ → h s = h s₁ → F.DGoal j D s₁ → F.DGoal j D s

variable {F j}

theorem collapse_soundBy (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α)
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hT : F.CollapseTest j P h D) :
    (F.replace j (F.collapseNFA j P h D)).SoundBy F (F.EmRef j) := by
  have hpad : ∀ u, Over D u → ∀ v, F.Emul j (u ++ v) v := fun u hu v =>
    emul_pad (fun a ha i hi => isWeakTau_of_isTau (hD a (hu a ha) i hi)) v
  refine replace_soundBy (fun x s => P s ∧ h s = x) ?_ ?_ ?_
  · rintro x ⟨s, hs, rfl⟩
    exact ⟨s, hs, [], s, emul_refl [], reach_nil.2 rfl, hP₀ s hs, rfl⟩
  · rintro x a y s ⟨hPs, rfl⟩ ⟨ha, s₁, t₁, hP₁, hs₁, hst, rfl⟩
    obtain ⟨t, ⟨u, hu, hr⟩, ht⟩ := hT.step s s₁ a t₁ hPs hP₁ hs₁.symm ha hst
    exact ⟨u ++ [a], t, hpad u hu [a], hr, reach_inv hP hPs hr, ht⟩
  · rintro x s ⟨hPs, rfl⟩ ⟨s₁, hP₁, hs₁, hg⟩
    obtain ⟨u, t, hu, hr, hacc⟩ := hT.goal s s₁ hPs hP₁ hs₁.symm hg
    exact ⟨u, t, by simpa using hpad u hu [], hr, hacc⟩

theorem collapse_refine_exists (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α)
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hT : F.CollapseTest j P h D)
    {π : List α} (hπ : (F.replace j (F.collapseNFA j P h D)).IsPlan π) : ∃ π₀, F.IsPlan π₀ :=
  (collapse_soundBy P h D hD hP₀ hP hT).solvable hπ

/-- **Completeness with deletion**: every plan of `F` without its `D`-labels is a plan of the
collapsed task (no test needed). -/
theorem collapse_filter (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α)
    [DecidablePred (· ∈ D)] (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    {π : List α} (hπ : F.IsPlan π) :
    (F.replace j (F.collapseNFA j P h D)).IsPlan (π.filter fun a => decide (a ∉ D)) := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ
  have kj : ∀ (π u : List α) (s₀ t : σ j), P s₀ → Over D u → F.Reach j s₀ (u ++ π) t →
      ∃ t', P t' ∧ (F.replace j (F.collapseNFA j P h D)).Reach none (h s₀)
        (π.filter fun a => decide (a ∉ D)) (h t') ∧ ∃ v, Over D v ∧ F.Reach j t' v t := by
    intro π
    induction π with
    | nil =>
      intro u s₀ t hs₀ hu hr
      exact ⟨s₀, hs₀, reach_nil.2 rfl, u, hu, by simpa using hr⟩
    | cons a π ih =>
      intro u s₀ t hs₀ hu hr
      by_cases ha : a ∈ D
      · rw [List.filter_cons_of_neg (by simpa using ha)]
        exact ih (u ++ [a]) s₀ t hs₀ (over_append.2 ⟨hu, by simp [Over, ha]⟩)
          (by simpa using hr)
      · rw [List.filter_cons_of_pos (by simpa using ha)]
        have hr' : F.Reach j s₀ ((u ++ [a]) ++ π) t := by simpa using hr
        obtain ⟨m, h1, h2⟩ := reach_append.1 hr'
        have hm : P m := reach_inv hP hs₀ h1
        obtain ⟨t', hPt', hr'', hv⟩ := ih [] m t hm (by simp [Over]) h2
        exact ⟨t', hPt', reach_cons.2 ⟨h m, ⟨ha, s₀, m, hs₀, rfl, ⟨u, hu, h1⟩, rfl⟩, hr''⟩, hv⟩
  have ki : ∀ i, i ≠ j → ∀ (π : List α) (s t : σ i), F.Reach i s π t →
      F.Reach i s (π.filter fun a => decide (a ∉ D)) t := by
    intro i hi π
    induction π with
    | nil => intro s t hr; exact hr
    | cons a π ih =>
      intro s t hr
      obtain ⟨m, hm, hmt⟩ := reach_cons.1 hr
      by_cases ha : a ∈ D
      · rw [List.filter_cons_of_neg (by simpa using ha)]
        rw [(hD a ha i hi s m).1 hm] at hmt
        exact ih s t hmt
      · rw [List.filter_cons_of_pos (by simpa using ha)]
        exact reach_cons.2 ⟨m, hm, ih m t hmt⟩
  obtain ⟨t', hPt', hr', v, hv, hvt⟩ :=
    kj π [] (s j) (t j) (hP₀ _ (hs j)) (by simp [Over]) (by simpa using hr j)
  refine isPlan_iff_reach.2 ⟨joinState (h (s j)) (fun i => s i.1),
    joinState (h t') (fun i => t i.1), fun o => ?_, fun o => ?_, fun o => ?_⟩
  · rcases o with _ | i
    · exact ⟨s j, hs j, rfl⟩
    · exact hs i.1
  · rcases o with _ | i
    · exact ⟨t', hPt', rfl, v, t j, hv, hvt, ht j⟩
    · exact ht i.1
  · rcases o with _ | i
    · exact hr'
    · exact ki i.1 i.2 π _ _ (hr i.1)

/-- **Collapse preserves plan existence.** -/
theorem collapse_exists_iff (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α)
    [DecidablePred (· ∈ D)] (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hT : F.CollapseTest j P h D) :
    (∃ π, (F.replace j (F.collapseNFA j P h D)).IsPlan π) ↔ ∃ π, F.IsPlan π :=
  ⟨fun ⟨_, hπ⟩ => collapse_refine_exists P h D hD hP₀ hP hT hπ,
   fun ⟨_, hπ⟩ => ⟨_, collapse_filter P h D hD hP₀ hP hπ⟩⟩

/-! ### Special cases of the test -/

/-- No quotient (pure in-place baking of `D`): the test always passes. -/
theorem collapseTest_id (P : σ j → Prop) (D : Set α) : F.CollapseTest j P id D where
  step s s₁ _ t₁ _ _ e _ hst := by
    change s = s₁ at e; subst e; exact ⟨t₁, hst, rfl⟩
  goal s s₁ _ _ e hg := by
    change s = s₁ at e; subst e; exact hg

/-- Classes that are connected by `D`-paths (e.g. SCCs of the padding labels) pass the test. -/
theorem collapseTest_of_connected (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α)
    (hconn : ∀ s s₁, P s → P s₁ → h s = h s₁ → ∃ u, Over D u ∧ F.Reach j s u s₁) :
    F.CollapseTest j P h D where
  step s s₁ a t₁ hs hs₁ e _ hst := by
    obtain ⟨u, hu, hr⟩ := hconn s s₁ hs hs₁ e
    obtain ⟨u₁, hu₁, hr₁⟩ := hst
    exact ⟨t₁, ⟨u ++ u₁, over_append.2 ⟨hu, hu₁⟩,
      by rw [List.append_assoc]; exact reach_append.2 ⟨s₁, hr, hr₁⟩⟩, rfl⟩
  goal s s₁ hs hs₁ e hg := by
    obtain ⟨u, hu, hr⟩ := hconn s s₁ hs hs₁ e
    obtain ⟨u₁, t, hu₁, hr₁, hacc⟩ := hg
    exact ⟨u ++ u₁, t, over_append.2 ⟨hu, hu₁⟩, reach_append.2 ⟨s₁, hr, hr₁⟩, hacc⟩

/-- **The free-factor test**: a single class.  Every non-padding label that some state of `P`
can execute after padding can be executed after padding from every state of `P`, and every
state of `P` reaches a goal by padding as soon as one does. -/
theorem collapseTest_free (P : σ j → Prop) (D : Set α)
    (hstep : ∀ s s₁ a t₁, P s → P s₁ → a ∉ D → F.DStep j D s₁ a t₁ → ∃ t, F.DStep j D s a t)
    (hgoal : ∀ s s₁, P s → P s₁ → F.DGoal j D s₁ → F.DGoal j D s) :
    F.CollapseTest j P (fun _ => PUnit.unit.{v + 1}) D where
  step s s₁ a t₁ hs hs₁ _ ha hst := let ⟨t, ht⟩ := hstep s s₁ a t₁ hs hs₁ ha hst; ⟨t, ht, rfl⟩
  goal s s₁ hs hs₁ _ hg := hgoal s s₁ hs hs₁ hg

/-- **Free-factor elimination** (the collapsed factor has a single state, so factor `j` is
gone; its padding labels disappear from plans). -/
theorem collapse_free_exists_iff (P : σ j → Prop) (D : Set α) [DecidablePred (· ∈ D)]
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hstep : ∀ s s₁ a t₁, P s → P s₁ → a ∉ D → F.DStep j D s₁ a t₁ → ∃ t, F.DStep j D s a t)
    (hgoal : ∀ s s₁, P s → P s₁ → F.DGoal j D s₁ → F.DGoal j D s) :
    (∃ π, (F.replace j (F.collapseNFA j P (fun _ => PUnit.unit.{v + 1}) D)).IsPlan π) ↔
      ∃ π, F.IsPlan π :=
  collapse_exists_iff P _ D hD hP₀ hP (collapseTest_free P D hstep hgoal)

end Collapse

/-! ## Groups of factors -/

section GroupCollapse

variable {κ : Type u} {F : FTS ι α σ} {g : ι → κ} {k : κ}

/-- **Group collapse.**  Merge the factors of group `k` and collapse the product.  The padding
labels `D` must be τ outside the group; the test is checked on the product of the group, and
plan extraction needs `D`-paths in that product. -/
theorem group_collapse_exists_iff (P : (∀ i : {i // g i = k}, σ i.1) → Prop)
    {τ : Type (max u v)} (h : (∀ i : {i // g i = k}, σ i.1) → τ) (D : Set α)
    [DecidablePred (· ∈ D)] (hD : ∀ d ∈ D, ∀ i, g i ≠ k → F.IsTau i d)
    (hP₀ : ∀ S ∈ ((F.merge g).factor k).start, P S)
    (hP : ∀ S a T, P S → (F.merge g).T k S a T → P T)
    (hT : (F.merge g).CollapseTest k P h D) :
    (∃ π, ((F.merge g).replace k ((F.merge g).collapseNFA k P h D)).IsPlan π) ↔
      ∃ π, F.IsPlan π := by
  rw [collapse_exists_iff (F := F.merge g) (j := k) P h D
    (fun d hd k' hk' => isTau_merge fun i hi => hD d hd i (by rw [hi]; exact hk')) hP₀ hP hT]
  exact exists_congr fun _ => isPlan_merge_iff

end GroupCollapse

/-! ## ∃-label merging -/

section Relabel

variable (F : FTS ι α σ) (j : ι)

/-- Factor `j` with every label `b` renamed to `r b` (so `r b` gets the union). -/
def relabelNFA (r : α → α) : NFA α (σ j) where
  step s a := {t | ∃ b, r b = a ∧ F.T j s b t}
  start := (F.factor j).start
  accept := (F.factor j).accept

variable {F j}

/-- Plans of the transformed task refine to plans of `F` along `EmRef` (`relabel_exists_iff`). -/
theorem relabel_soundBy (r : α → α)
    (hr : ∀ i, i ≠ j → ∀ (s : σ i) b t, F.T i s b t ↔ F.T i s (r b) t) :
    (F.replace j (F.relabelNFA j r)).SoundBy F (F.EmRef j) := by
  refine replace_soundBy (fun x s => x = s) ?_ ?_ ?_
  · intro x hx
    exact ⟨x, hx, [], x, emul_refl [], reach_nil.2 rfl, rfl⟩
  · rintro x a y s rfl ⟨b, rfl, hT⟩
    refine ⟨[b], y, fun i hi s' t' h' => ?_, reach_singleton.2 hT, rfl⟩
    exact reach_singleton.2 ((hr i hi s' b t').2 (reach_singleton.1 h'))
  · rintro x s rfl hacc
    exact ⟨[], x, emul_refl [], reach_nil.2 rfl, hacc⟩

/-- **∃-label merging.**  If `b` and `r b` have the same transitions in every factor but `j`,
renaming in factor `j` preserves plan existence.  Plans `π` of `F` give the plans `π.map r`; a plan
of the merged task is refined by choosing, step by step, a preimage label in factor `j`. -/
theorem relabel_exists_iff (r : α → α)
    (hr : ∀ i, i ≠ j → ∀ (s : σ i) b t, F.T i s b t ↔ F.T i s (r b) t) :
    (∃ π, (F.replace j (F.relabelNFA j r)).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π, hπ⟩
    exact (relabel_soundBy r hr).solvable hπ
  · rintro ⟨π, hπ⟩
    exact ⟨_, replace_complete (N := F.relabelNFA j r) (fun _ => True) id r
      (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ hs => hs)
      (fun _ a _ _ hT => ⟨a, rfl, hT⟩) (fun _ _ hacc => hacc)
      (fun i hi s a t hT => (hr i hi s a t).1 hT) hπ⟩

end Relabel

/-! ## Padded dominance -/

section PaddedDominance

variable {F : FTS ι α σ}

/-- **Padded dominance.**  Drop all labels outside `K`.  Each dropped label `d` has a home factor
`home d`; outside it, `d`'s transitions are transitions of a kept label `dom d`; in the home
factor, each `d`-transition is realised by `p d · dom d · q d`, where the kept padding words
`p d`, `q d` are τ outside the home factor.  Plan existence is preserved. -/
theorem padded_dominance_exists_iff (K : Set α) (home : α → ι) (p q : α → List α)
    (dom : α → α)
    (hK : ∀ d ∉ K, dom d ∈ K ∧ Over K (p d) ∧ Over K (q d))
    (hloc : ∀ d ∉ K, ∀ a ∈ p d ++ q d, ∀ i, i ≠ home d → F.IsTau i a)
    (hhome : ∀ d ∉ K, ∀ s t, F.T (home d) s d t →
      F.Reach (home d) s (p d ++ dom d :: q d) t)
    (hother : ∀ d ∉ K, ∀ i, i ≠ home d → ∀ s t, F.T i s d t → F.T i s (dom d) t) :
    (∃ π, (F.restrict K).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  refine droppable_of_sim isSim_eq (fun d => p d ++ dom d :: q d) ?_ ?_
  · intro d hd
    obtain ⟨h1, h2, h3⟩ := hK d hd
    exact over_append.2 ⟨h2, over_cons.2 ⟨h1, h3⟩⟩
  · intro d hd i s t hT
    by_cases hi : i = home d
    · subst hi
      exact ⟨t, hhome d hd s t hT, rfl⟩
    · refine ⟨t, ?_, rfl⟩
      have hp : ∀ a ∈ p d, F.IsTau i a := fun a ha =>
        hloc d hd a (List.mem_append_left _ ha) i hi
      have hq : ∀ a ∈ q d, F.IsTau i a := fun a ha =>
        hloc d hd a (List.mem_append_right _ ha) i hi
      exact reach_append.2 ⟨s, (reach_of_tau hp).2 rfl,
        reach_cons.2 ⟨t, hother d hd i hi s t hT, (reach_of_tau hq).2 rfl⟩⟩

end PaddedDominance

end FTS
