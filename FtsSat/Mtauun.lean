/-
# The `-mtauun` front end, step by step

`-mtauun` (the front end of the SAT planners in the FD branch) is
`seq([MERGE, tau_baking(), label_union()])`, where `MERGE` is a merge-and-shrink run with
weak-bisimulation shrinking, exact label reduction, a local-guard merge strategy and
`prune_transitions_from_goal`.  Every step preserves plan existence; this module proves this for
the steps that were not formalised yet, in the ∃-refinement framework of `FtsSat.Refine`:

* **merging** : `isPlan_merge_iff` (`FtsSat.Merge`, plans are identical);
* **exact label reduction** : `relabel_exists_iff` (`FtsSat.Collapse`, ∃-label merging);
* **weak-bisimulation shrinking** : `weakBisim_exists_iff`.  The quotient keeps the τ labels; a
  step `x -a-> y` of the quotient is matched by `D∗ a D∗` (or `D∗` for `a ∈ D`) from every
  member of `x`;
* **goal-transition pruning** (`prune_transitions_from_goal`, only applied when one factor is
  the only goal-relevant one) : `goalStop_exists_iff` -- any factor transition system between
  "no transitions out of goal states" and the original one;
* **τ-baking** (`tau_baking()`) : `tauBake_exists_iff` for one factor and `bakeAll_exists_iff`
  for all factors at once (FD bakes every factor in one round).  Unlike `bakeNFA`
  (`FtsSat.Refine`), labels that are τ in the baked factor keep their self-loops there
  (`tauBakeN`), exactly as in FD, so the τ labels of the *other* factors stay τ and the rounds
  for different factors commute;
* **dead states and dead labels** (inside `tau_baking()`) : `trim_accepts` (a factor restricted
  to its alive -- reachable and goal-reaching -- states accepts the same words) and
  `killLabels_isPlan_iff` (labels that are blocked in some factor can be deleted everywhere);
  both leave the set of plans unchanged;
* **label union** (`label_union()`) : `union_exists_iff`.  Labels that each move a single
  (different) factor and agree everywhere else are united into one label whose transitions in
  every factor are the union of theirs.  One step of the new label is serialised into the
  members whose factor moved; the side conditions are `UnionOk`.

Relation to `FtsSat.Collapse`: `collapseNFA P h D` is `tauBakeN` (the `bakeNFA` variant) followed
by a quotient along a *strong* bisimulation of the baked factor (`CollapseTest`), and deletes the
same labels; `-mtauun` instead quotients along a *weak* bisimulation *before* baking and never
quotients after baking.
-/
import FtsSat.Collapse
import FtsSat.Split

namespace FTS

open NFA

universe u v w

variable {ι : Type u} {α : Type w} {σ : ι → Type v}

/-! ## Helpers -/

/-- Plans only depend on the languages of the factors. -/
theorem isPlan_iff_of_accepts {F G : FTS ι α σ}
    (h : ∀ i, (G.factor i).accepts = (F.factor i).accepts) {π : List α} :
    G.IsPlan π ↔ F.IsPlan π := by
  rw [isPlan_iff_forall_factor, isPlan_iff_forall_factor]
  simp_rw [← NFA.accepts_iff_exists_path, h]

/-- A same-index FTS that differs from `F` only in factor `j` has the plans of the replaced
task. -/
theorem isPlan_replace_iff_of_factor {F G : FTS ι α σ} {j : ι} {N : NFA α (σ j)}
    (hj : G.factor j = N) (hi : ∀ i, i ≠ j → G.factor i = F.factor i) {π : List α} :
    G.IsPlan π ↔ (F.replace j N).IsPlan π := by
  rw [isPlan_iff_forall_factor, isPlan_iff_forall_factor]
  constructor
  · intro h o
    rcases o with _ | ⟨i, hij⟩
    · have := h j; rw [hj] at this; exact this
    · have := h i; rw [hi i hij] at this; exact this
  · intro h i
    by_cases hij : i = j
    · subst hij; rw [hj]; exact h none
    · rw [hi i hij]; exact h (some ⟨i, hij⟩)

theorem reach_cons_tau {F : FTS ι α σ} {j : ι} {a : α} (ha : F.IsTau j a) {w : List α}
    {s t : σ j} : F.Reach j s (a :: w) t ↔ F.Reach j s w t := by
  rw [reach_cons]
  constructor
  · rintro ⟨m, hm, hmt⟩; rw [(ha s m).1 hm] at hmt; exact hmt
  · intro h; exact ⟨s, (ha s s).2 rfl, h⟩

/-! ## τ-baking as in FD -/

section TauBake

variable {S : Type*}

/-- `a` is τ in the NFA `M`: its transitions are exactly the self-loops. -/
def IsTauN (M : NFA α S) (a : α) : Prop := ∀ s t, t ∈ M.step s a ↔ t = s

/-- **FD's τ-baking of one factor.**  The labels `D` are deleted; a label that is τ in the
factor keeps its self-loops; every other label `a` gets the transitions of `D∗ a`; goals are
closed backwards under `D∗`. -/
def tauBakeN (M : NFA α S) (D : Set α) : NFA α S where
  step s a := {t | a ∉ D ∧ ((IsTauN M a ∧ t ∈ M.step s a) ∨
    (¬ IsTauN M a ∧ ∃ u, Over D u ∧ t ∈ M.evalFrom {s} (u ++ [a])))}
  start := M.start
  accept := {s | ∃ u, Over D u ∧ ∃ t ∈ M.accept, t ∈ M.evalFrom {s} u}

theorem isTauN_tauBake {M : NFA α S} {D : Set α} {d : α} (hd : d ∉ D) (h : IsTauN M d) :
    IsTauN (tauBakeN M D) d := by
  intro s t
  change (d ∉ D ∧ ((IsTauN M d ∧ t ∈ M.step s d) ∨ (¬ IsTauN M d ∧ _))) ↔ t = s
  constructor
  · rintro ⟨-, ⟨-, ht⟩ | ⟨hn, -⟩⟩
    · exact (h s t).1 ht
    · exact absurd h hn
  · intro ht; exact ⟨hd, Or.inl ⟨h, (h s t).2 ht⟩⟩

variable {F : FTS ι α σ} {j : ι}

theorem tauBake_soundBy {D : Set α} (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) :
    (F.replace j (tauBakeN (F.factor j) D)).SoundBy F (F.EmRef j) := by
  have hpad : ∀ u, Over D u → ∀ v, F.Emul j (u ++ v) v := fun u hu v =>
    emul_pad (fun a ha i hi => isWeakTau_of_isTau (hD a (hu a ha) i hi)) v
  refine replace_soundBy (fun x s => x = s) ?_ ?_ ?_
  · intro x hx
    exact ⟨x, hx, [], x, emul_refl [], reach_nil.2 rfl, rfl⟩
  · rintro x a y s rfl ⟨-, ⟨-, hT⟩ | ⟨-, u, hu, hr⟩⟩
    · exact ⟨[a], y, emul_refl [a], reach_singleton.2 hT, rfl⟩
    · exact ⟨u ++ [a], y, hpad u hu [a], hr, rfl⟩
  · rintro x s rfl ⟨u, hu, t, hacc, hr⟩
    exact ⟨u, t, by simpa using hpad u hu [], hr, hacc⟩

theorem tauBake_refine_exists {D : Set α} (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    {π : List α} (hπ : (F.replace j (tauBakeN (F.factor j) D)).IsPlan π) : ∃ π₀, F.IsPlan π₀ :=
  (tauBake_soundBy hD).solvable hπ

/-- Every plan of `F` minus its `D`-labels is a plan of the τ-baked task. -/
theorem tauBake_filter {D : Set α} [DecidablePred (· ∈ D)]
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) {π : List α} (hπ : F.IsPlan π) :
    (F.replace j (tauBakeN (F.factor j) D)).IsPlan (π.filter fun a => decide (a ∉ D)) := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ
  have kj : ∀ (π u : List α) (s₀ t : σ j), Over D u → F.Reach j s₀ (u ++ π) t →
      ∃ t', (F.replace j (tauBakeN (F.factor j) D)).Reach none s₀
        (π.filter fun a => decide (a ∉ D)) t' ∧ ∃ v, Over D v ∧ F.Reach j t' v t := by
    intro π
    induction π with
    | nil =>
      intro u s₀ t hu hr
      exact ⟨s₀, reach_nil.2 rfl, u, hu, by simpa using hr⟩
    | cons a π ih =>
      intro u s₀ t hu hr
      by_cases ha : a ∈ D
      · rw [List.filter_cons_of_neg (by simpa using ha)]
        exact ih (u ++ [a]) s₀ t (over_append.2 ⟨hu, by simp [Over, ha]⟩) (by simpa using hr)
      · rw [List.filter_cons_of_pos (by simpa using ha)]
        by_cases hτ : F.IsTau j a
        · -- `a` loops in factor `j`: it is taken in place, the pending prefix stays pending
          obtain ⟨m, h1, h2⟩ := reach_append.1 hr
          rw [reach_cons_tau hτ] at h2
          obtain ⟨t', hr', hv⟩ := ih u s₀ t hu (reach_append.2 ⟨m, h1, h2⟩)
          exact ⟨t', reach_cons.2 ⟨s₀, ⟨ha, Or.inl ⟨hτ, (hτ s₀ s₀).2 rfl⟩⟩, hr'⟩, hv⟩
        · have hr' : F.Reach j s₀ ((u ++ [a]) ++ π) t := by simpa using hr
          obtain ⟨m, h1, h2⟩ := reach_append.1 hr'
          obtain ⟨t', hr'', hv⟩ := ih [] m t (by simp [Over]) h2
          exact ⟨t', reach_cons.2 ⟨m, ⟨ha, Or.inr ⟨hτ, u, hu, h1⟩⟩, hr''⟩, hv⟩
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
  obtain ⟨t', hr', v, hv, hvt⟩ := kj π [] (s j) (t j) (by simp [Over]) (by simpa using hr j)
  refine isPlan_iff_reach.2 ⟨joinState (s j) (fun i => s i.1),
    joinState t' (fun i => t i.1), fun o => ?_, fun o => ?_, fun o => ?_⟩
  · rcases o with _ | i
    · exact hs j
    · exact hs i.1
  · rcases o with _ | i
    · exact ⟨v, hv, t j, ht j, hvt⟩
    · exact ht i.1
  · rcases o with _ | i
    · exact hr'
    · exact ki i.1 i.2 π _ _ (hr i.1)

/-- **τ-baking one factor preserves plan existence.** -/
theorem tauBake_exists_iff {D : Set α} (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) :
    (∃ π, (F.replace j (tauBakeN (F.factor j) D)).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  classical
  exact ⟨fun ⟨_, hπ⟩ => tauBake_refine_exists hD hπ, fun ⟨_, hπ⟩ => ⟨_, tauBake_filter hD hπ⟩⟩

variable (F) in
/-- τ-bake all factors in `S` at once, factor `i` with its own label set `D i`. -/
def bakeAll [DecidableEq ι] (D : ι → Set α) (S : Finset ι) : FTS ι α σ where
  factor i := if i ∈ S then tauBakeN (F.factor i) (D i) else F.factor i

/-- **FD's `tau_baking()` round preserves plan existence**: every factor `i` is baked with the
labels `D i` that are τ in all other factors (the sets are disjoint).  Proof: bake the factors
one at a time; the labels of `D j` stay τ in already baked factors (`isTauN_tauBake`). -/
theorem bakeAll_exists_iff [DecidableEq ι] (D : ι → Set α)
    (hD : ∀ j, ∀ d ∈ D j, ∀ i, i ≠ j → F.IsTau i d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (S : Finset ι) :
    (∃ π, (F.bakeAll D S).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  induction S using Finset.induction_on with
  | empty =>
    have : F.bakeAll D ∅ = F := by
      rcases F with ⟨f⟩; simp [bakeAll]
    rw [this]
  | insert j S hj ih =>
    rw [← ih]
    have hGj : (F.bakeAll D S).factor j = F.factor j := by simp [bakeAll, hj]
    have key : ∀ π, (F.bakeAll D (insert j S)).IsPlan π ↔
        ((F.bakeAll D S).replace j (tauBakeN ((F.bakeAll D S).factor j) (D j))).IsPlan π := by
      intro π
      apply isPlan_replace_iff_of_factor
      · rw [hGj]; simp [bakeAll]
      · intro i hi; simp [bakeAll, hi]
    simp_rw [key]
    refine tauBake_exists_iff ?_
    intro d hd i hi
    by_cases hiS : i ∈ S
    · have hfac : (F.bakeAll D S).factor i = tauBakeN (F.factor i) (D i) := by
        simp [bakeAll, hiS]
      have hdi : d ∉ D i := fun h => (Set.disjoint_left.1 (hdisj i j hi)) h hd
      have := isTauN_tauBake (M := F.factor i) hdi (hD j d hd i hi)
      intro s t
      show t ∈ ((F.bakeAll D S).factor i).step s d ↔ t = s
      rw [hfac]
      exact this s t
    · have hfac : (F.bakeAll D S).factor i = F.factor i := by simp [bakeAll, hiS]
      intro s t
      show t ∈ ((F.bakeAll D S).factor i).step s d ↔ t = s
      rw [hfac]
      exact hD j d hd i hi s t

end TauBake

/-! ## Dead states and dead labels -/

section Dead

variable {S : Type*}

theorem mem_evalFrom_cons {M : NFA α S} {s t : S} {a : α} {w : List α} :
    t ∈ M.evalFrom {s} (a :: w) ↔ ∃ m ∈ M.step s a, t ∈ M.evalFrom {m} w := by
  simp only [evalFrom_cons, stepSet_singleton, mem_evalFrom_iff_exists (S := M.step s a)]

/-- A state is alive if it is reachable and can reach a goal. -/
def Alive (M : NFA α S) (s : S) : Prop :=
  (∃ s₀ ∈ M.start, ∃ u, s ∈ M.evalFrom {s₀} u) ∧ ∃ u, ∃ t ∈ M.accept, t ∈ M.evalFrom {s} u

/-- The factor restricted to its alive states. -/
def trimN (M : NFA α S) : NFA α S where
  step s a := {t | t ∈ M.step s a ∧ Alive M s ∧ Alive M t}
  start := {s | s ∈ M.start ∧ Alive M s}
  accept := {s | s ∈ M.accept ∧ Alive M s}

theorem trimN_evalFrom_sub {M : NFA α S} :
    ∀ {w : List α} {s t : S}, t ∈ (trimN M).evalFrom {s} w → t ∈ M.evalFrom {s} w
  | [], s, t, h => h
  | a :: w, s, t, h => by
    obtain ⟨m, hm, hmt⟩ := mem_evalFrom_cons.1 h
    exact mem_evalFrom_cons.2 ⟨m, hm.1, trimN_evalFrom_sub hmt⟩

/-- **Pruning dead states does not change the language of a factor.** -/
theorem trim_accepts (M : NFA α S) : (trimN M).accepts = M.accepts := by
  ext π
  rw [accepts_iff_exists_path, accepts_iff_exists_path]
  simp_rw [← mem_evalFrom_iff_nonempty_path]
  constructor
  · rintro ⟨s, hs, t, ht, h⟩
    exact ⟨s, hs.1, t, ht.1, trimN_evalFrom_sub h⟩
  · rintro ⟨s₀, hs₀, t, ht, h⟩
    -- every state of an accepting run is alive
    have key : ∀ (π : List α) (s : S), (∃ u, s ∈ M.evalFrom {s₀} u) →
        t ∈ M.evalFrom {s} π → Alive M s ∧ t ∈ (trimN M).evalFrom {s} π := by
      intro π
      induction π with
      | nil =>
        intro s ⟨u, hu⟩ h
        have hts : t = s := by simpa using h
        subst hts
        exact ⟨⟨⟨s₀, hs₀, u, hu⟩, [], t, ht, by simp⟩, by simp⟩
      | cons a π ih =>
        intro s ⟨u, hu⟩ h
        obtain ⟨m, hm, hmt⟩ := mem_evalFrom_cons.1 h
        have hum : m ∈ M.evalFrom {s₀} (u ++ [a]) := by
          rw [evalFrom_append]
          exact (mem_evalFrom_iff_exists).2 ⟨s, hu, by simpa using hm⟩
        obtain ⟨hmA, hmt'⟩ := ih m ⟨u ++ [a], hum⟩ hmt
        have hsA : Alive M s := ⟨⟨s₀, hs₀, u, hu⟩, a :: π, t, ht, h⟩
        exact ⟨hsA, mem_evalFrom_cons.2 ⟨m, ⟨hm, hsA, hmA⟩, hmt'⟩⟩
    obtain ⟨hA, h'⟩ := key π s₀ ⟨[], by simp⟩ h
    have htA : Alive M t := ⟨⟨s₀, hs₀, π, h⟩, [], t, ht, by simp⟩
    exact ⟨s₀, ⟨hs₀, hA⟩, t, ⟨ht, htA⟩, h'⟩

variable (F : FTS ι α σ)

/-- Prune the dead states of every factor. -/
def trimAll : FTS ι α σ where
  factor i := trimN (F.factor i)

theorem trimAll_isPlan_iff {π : List α} : F.trimAll.IsPlan π ↔ F.IsPlan π :=
  isPlan_iff_of_accepts fun i => trim_accepts (F.factor i)

/-- Delete the labels `K` in every factor. -/
def killLabels (K : Set α) : FTS ι α σ where
  factor i :=
    { step := fun s a => {t | a ∉ K ∧ t ∈ (F.factor i).step s a}
      start := (F.factor i).start
      accept := (F.factor i).accept }

variable {F}

/-- **Dead labels.**  Labels that have no transition in some factor can be deleted everywhere:
the plans do not change. -/
theorem killLabels_isPlan_iff {K : Set α} (hK : ∀ a ∈ K, ∃ i, ∀ s t, ¬ F.T i s a t)
    {π : List α} : (F.killLabels K).IsPlan π ↔ F.IsPlan π := by
  have sub : ∀ i (w : List α) (s t : σ i), (F.killLabels K).Reach i s w t → F.Reach i s w t := by
    intro i w
    induction w with
    | nil => intro s t h; exact h
    | cons a w ih =>
      intro s t h
      obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
      exact reach_cons.2 ⟨m, hm.2, ih m t hmt⟩
  have sup : ∀ i (w : List α) (s t : σ i), (∀ a ∈ w, a ∉ K) → F.Reach i s w t →
      (F.killLabels K).Reach i s w t := by
    intro i w
    induction w with
    | nil => intro s t _ h; exact h
    | cons a w ih =>
      intro s t hw h
      obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
      exact reach_cons.2 ⟨m, ⟨hw a (by simp), hm⟩,
        ih m t (fun b hb => hw b (by simp [hb])) hmt⟩
  have used : ∀ i (w : List α) (s t : σ i) a, a ∈ w → F.Reach i s w t →
      ∃ s' t', F.T i s' a t' := by
    intro i w
    induction w with
    | nil => intro s t a ha; simp at ha
    | cons b w ih =>
      intro s t a ha h
      obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨s, m, hm⟩
      · exact ih m t a ha hmt
  constructor
  · intro h
    obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 h
    exact isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => sub i π _ _ (hr i)⟩
  · intro h
    obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 h
    have hπ : ∀ a ∈ π, a ∉ K := by
      intro a ha hak
      obtain ⟨i, hi⟩ := hK a hak
      obtain ⟨s', t', h'⟩ := used i π (s i) (t i) a ha (hr i)
      exact hi s' t' h'
    exact isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => sup i π _ _ hπ (hr i)⟩

end Dead

/-! ## Goal-transition pruning -/

section GoalStop

variable {F : FTS ι α σ} {j : ι}

/-- Plans of the transformed task refine to plans of `F` along `EmRef` (`goalStop_exists_iff`). -/
theorem goalStop_soundBy (N : NFA α (σ j))
    (hstart : N.start = (F.factor j).start) (hacc : N.accept = (F.factor j).accept)
    (hsub : ∀ s a t, t ∈ N.step s a → F.T j s a t) :
    (F.replace j N).SoundBy F (F.EmRef j) := by
  refine replace_soundBy (fun x s => x = s) ?_ ?_ ?_
  · intro x hx
    exact ⟨x, by rw [← hstart]; exact hx, [], x, emul_refl [], reach_nil.2 rfl, rfl⟩
  · rintro x a y s rfl hT
    exact ⟨[a], y, emul_refl [a], reach_singleton.2 (hsub x a y hT), rfl⟩
  · rintro x s rfl hx
    exact ⟨[], x, emul_refl [], reach_nil.2 rfl, by rw [← hacc]; exact hx⟩

/-- **`prune_transitions_from_goal`.**  If all states of the factors other than `j` are goals,
factor `j` may be replaced by any `N` that keeps all transitions leaving non-goal states and
only has transitions of `j`: plan existence is preserved (cut a plan at the first goal state
of `j`). -/
theorem goalStop_exists_iff (N : NFA α (σ j))
    (hall : ∀ i, i ≠ j → ∀ s, s ∈ (F.factor i).accept)
    (hstart : N.start = (F.factor j).start) (hacc : N.accept = (F.factor j).accept)
    (hsub : ∀ s a t, t ∈ N.step s a → F.T j s a t)
    (hkeep : ∀ s a t, s ∉ (F.factor j).accept → F.T j s a t → t ∈ N.step s a) :
    (∃ π, (F.replace j N).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π, hπ⟩
    exact (goalStop_soundBy N hstart hacc hsub).solvable hπ
  · rintro ⟨π, hπ⟩
    obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ
    have cut : ∀ (π : List α) (s t : σ j), F.Reach j s π t → t ∈ (F.factor j).accept →
        ∃ π₁ π₂, π = π₁ ++ π₂ ∧ ∃ t', t' ∈ (F.factor j).accept ∧
          (F.replace j N).Reach none s π₁ t' := by
      intro π
      induction π with
      | nil =>
        intro s t h ht
        have : t = s := reach_nil.1 h
        subst this
        exact ⟨[], [], rfl, t, ht, reach_nil.2 rfl⟩
      | cons a π ih =>
        intro s t h ht
        by_cases hs : s ∈ (F.factor j).accept
        · exact ⟨[], a :: π, rfl, s, hs, reach_nil.2 rfl⟩
        · obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
          obtain ⟨π₁, π₂, rfl, t', ht', hr'⟩ := ih m t hmt ht
          exact ⟨a :: π₁, π₂, rfl, t', ht', reach_cons.2 ⟨m, hkeep s a m hs hm, hr'⟩⟩
    obtain ⟨π₁, π₂, rfl, t', ht', hr'⟩ := cut π (s j) (t j) (hr j) (ht j)
    have hpre : ∀ i : {i // i ≠ j}, ∃ m, F.Reach i.1 (s i.1) π₁ m := by
      intro i
      obtain ⟨m, hm, -⟩ := reach_append.1 (hr i.1)
      exact ⟨m, hm⟩
    choose m hm using hpre
    refine ⟨π₁, isPlan_iff_reach.2 ⟨joinState (s j) (fun i => s i.1), joinState t' m,
      fun o => ?_, fun o => ?_, fun o => ?_⟩⟩
    · rcases o with _ | i
      · show s j ∈ N.start; rw [hstart]; exact hs j
      · exact hs i.1
    · rcases o with _ | i
      · show t' ∈ N.accept; rw [hacc]; exact ht'
      · exact hall i.1 i.2 _
    · rcases o with _ | i
      · exact hr'
      · exact hm i

end GoalStop

/-! ## Weak-bisimulation shrinking -/

section WeakBisim

variable {F : FTS ι α σ} {j : ι}

variable (F j) in
/-- `h` is a weak bisimulation of factor `j` on the invariant `P`, with the τ labels `D`, that
respects goals up to `D∗`.  (Only the direction needed for soundness: the other direction is a
homomorphism and holds for every `h`.) -/
structure WeakBisimTest (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α) : Prop where
  step : ∀ s s₁ a t₁, P s → P s₁ → h s = h s₁ → F.T j s₁ a t₁ → a ∉ D →
    ∃ u v t, Over D u ∧ Over D v ∧ F.Reach j s (u ++ [a] ++ v) t ∧ h t = h t₁
  tau : ∀ s s₁ a t₁, P s → P s₁ → h s = h s₁ → F.T j s₁ a t₁ → a ∈ D →
    ∃ u t, Over D u ∧ F.Reach j s u t ∧ h t = h t₁
  goal : ∀ s s₁, P s → P s₁ → h s = h s₁ → s₁ ∈ (F.factor j).accept →
    ∃ u t, Over D u ∧ F.Reach j s u t ∧ t ∈ (F.factor j).accept

/-- Plans of the transformed task refine to plans of `F` along `EmRef` (`weakBisim_exists_iff`). -/
theorem weakBisim_soundBy (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α)
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hT : F.WeakBisimTest j P h D) :
    (F.replace j (F.imageNFA j P h)).SoundBy F (F.EmRef j) := by
  have hnil : ∀ u, Over D u → F.Emul j u [] := fun u hu =>
    emul_nil_of_weakTau fun a ha i hi => isWeakTau_of_isTau (hD a (hu a ha) i hi)
  refine replace_soundBy (fun x s => P s ∧ h s = x) ?_ ?_ ?_
  · rintro x ⟨s, hs, rfl⟩
    exact ⟨s, hs, [], s, emul_refl [], reach_nil.2 rfl, hP₀ s hs, rfl⟩
  · rintro x a y s ⟨hPs, rfl⟩ ⟨s₁, t₁, hP₁, hs₁, rfl, hT₁⟩
    by_cases ha : a ∈ D
    · obtain ⟨u, t, hu, hr, ht⟩ := hT.tau s s₁ a t₁ hPs hP₁ hs₁.symm hT₁ ha
      refine ⟨u, t, ?_, hr, reach_inv hP hPs hr, ht⟩
      intro i hi s' t' hr'
      rw [reach_singleton, hD a ha i hi s' t'] at hr'
      subst hr'
      exact hnil u hu i hi _ _ (reach_nil.2 rfl)
    · obtain ⟨u, v, t, hu, hv, hr, ht⟩ := hT.step s s₁ a t₁ hPs hP₁ hs₁.symm hT₁ ha
      refine ⟨u ++ [a] ++ v, t, ?_, hr, reach_inv hP hPs hr, ht⟩
      simpa using ((hnil u hu).append (emul_refl [a])).append (hnil v hv)
  · rintro x s ⟨hPs, rfl⟩ ⟨g, hPg, hacc, hg⟩
    obtain ⟨u, t, hu, hr, ht⟩ := hT.goal s g hPs hPg hg.symm hacc
    exact ⟨u, t, hnil u hu, hr, ht⟩

/-- **Weak-bisimulation shrinking preserves plan existence** (the quotient keeps all labels,
including the τ labels `D`). -/
theorem weakBisim_exists_iff (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α)
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hT : F.WeakBisimTest j P h D) :
    (∃ π, (F.replace j (F.imageNFA j P h)).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π, hπ⟩
    exact (weakBisim_soundBy P h D hD hP₀ hP hT).solvable hπ
  · rintro ⟨π, hπ⟩
    refine ⟨π.map id, replace_complete (N := F.imageNFA j P h) P h id hP₀ hP
      (fun s hs => ⟨s, hs, rfl⟩)
      (fun s a t hs hT => ⟨s, t, hs, rfl, rfl, hT⟩) (fun s hs hacc => ⟨s, hs, hacc, rfl⟩)
      (fun _ _ _ _ _ hT => hT) hπ⟩

end WeakBisim

/-! ## Label union -/

section Union

variable {β : Type*}

variable (F : FTS ι α σ) in
/-- Every new label `b` stands for the list `M b` of old labels; its transitions in every factor
are the union of theirs. -/
def unionFTS (M : β → List α) : FTS ι β σ where
  factor i :=
    { step := fun s b => {t | ∃ a ∈ M b, F.T i s a t}
      start := (F.factor i).start
      accept := (F.factor i).accept }

variable (F : FTS ι α σ) in
/-- FD's conditions on a union group `L` (`mv a`: the factor moved by `a`): no duplicates;
every member only loops outside its factor; a member is τ in the factor of every other member;
outside the members' factors all members have the same transitions (the common guard). -/
structure UnionOk (L : List α) (mv : α → ι) : Prop where
  nodup : L.Nodup
  moves : ∀ a ∈ L, ∀ i, i ≠ mv a → ∀ s t, F.T i s a t → t = s
  tau : ∀ a ∈ L, ∀ a' ∈ L, a ≠ a' → F.IsTau (mv a') a
  guard : ∀ i, (∀ a ∈ L, mv a ≠ i) → ∀ a ∈ L, ∀ a' ∈ L, ∀ s t, F.T i s a t → F.T i s a' t

variable {F : FTS ι α σ}

theorem reach_of_list_one {i : ι} {x y : σ i} {k : α} :
    ∀ {w : List α}, w.Nodup → k ∈ w → F.T i x k y → (∀ a ∈ w, a ≠ k → F.IsTau i a) →
      F.Reach i x w y
  | [], _, hk, _, _ => by simp at hk
  | a :: w, hnd, hk, hT, hτ => by
    rw [List.nodup_cons] at hnd
    by_cases hak : a = k
    · subst hak
      refine reach_cons.2 ⟨y, hT, (reach_of_tau fun b hb => hτ b (by simp [hb]) ?_).2 rfl⟩
      rintro rfl; exact hnd.1 hb
    · rw [reach_cons_tau (hτ a (by simp) hak)]
      exact reach_of_list_one hnd.2 ((List.mem_cons.1 hk).resolve_left (Ne.symm hak)) hT
        fun b hb => hτ b (by simp [hb])

theorem reach_of_list_loop {i : ι} {x : σ i} :
    ∀ {w : List α}, (∀ a ∈ w, F.T i x a x) → F.Reach i x w x
  | [], _ => reach_nil.2 rfl
  | a :: w, h => reach_cons.2 ⟨x, h a (by simp), reach_of_list_loop fun b hb => h b (by simp [hb])⟩

/-- **Label union reconstructs along sublists**: every plan of the union task refines to a plan
of `F` by replacing each new label `b` by a sublist of its members `M b`. -/
theorem union_soundBy (M : β → List α) (mv : α → ι)
    (hok : ∀ b, (∃ a, M b = [a]) ∨ F.UnionOk (M b) mv) :
    (F.unionFTS M).SoundBy F (LangRef fun b => {w | w.Sublist (M b)}) := by
  classical
  intro π hπ
  have hstep : ∀ (X Y s : ∀ i, σ i) (b : β), X = s → (∀ i, (F.unionFTS M).T i (X i) b (Y i)) →
      ∃ w ∈ {w : List α | w.Sublist (M b)}, ∃ t, F.PReach s w t ∧ Y = t := by
    rintro X Y s b rfl hT
    rcases hok b with ⟨a, hab⟩ | ok
    · -- a single old label
      refine ⟨[a], by simp [hab], Y, fun i => ?_, rfl⟩
      obtain ⟨a', ha', hT'⟩ := hT i
      rw [hab, List.mem_singleton] at ha'
      subst ha'
      exact reach_singleton.2 hT'
    · -- a group: fire the members chosen in their own factor
      choose c hc hcT using hT
      refine ⟨(M b).filter fun a => decide (c (mv a) = a), by apply List.filter_sublist, Y, fun i => ?_, rfl⟩
      have hnd : ((M b).filter fun a => decide (c (mv a) = a)).Nodup := ok.nodup.filter _
      by_cases hmk : mv (c i) = i
      · refine reach_of_list_one hnd ?_ (hcT i) ?_
        · exact List.mem_filter.2 ⟨hc i, by simp [hmk]⟩
        · intro a ha hne
          have ha' := (List.mem_filter.1 ha).1
          have := ok.tau a ha' (c i) (hc i) hne
          rw [hmk] at this; exact this
      · have hY : Y i = X i := ok.moves (c i) (hc i) i (Ne.symm hmk) _ _ (hcT i)
        have hkT := hcT i
        rw [hY] at hkT ⊢
        refine reach_of_list_loop fun a ha => ?_
        obtain ⟨ha', hca⟩ := List.mem_filter.1 ha
        have hca : c (mv a) = a := by simpa using hca
        have hma : mv a ≠ i := by
          intro h; rw [h] at hca; rw [hca] at hmk; exact hmk h
        by_cases hex : ∃ a₀ ∈ M b, mv a₀ = i
        · obtain ⟨a₀, ha₀, hm₀⟩ := hex
          have hne : a ≠ a₀ := by rintro rfl; exact hma hm₀
          have := ok.tau a ha' a₀ ha₀ hne
          rw [hm₀] at this
          exact (this _ _).2 rfl
        · push_neg at hex
          exact ok.guard i hex (c i) (hc i) a ha' _ _ hkT
  obtain ⟨w₀, hw₀, ws, hws, w₁, hw₁, hp⟩ := exists_refinement (F := F) (G := F.unionFTS M)
    (fun X s => X = s) (fun b => {w | w.Sublist (M b)}) {[]} {[]}
    (fun X hX => ⟨X, hX, [], rfl, X, pReach_refl X, rfl⟩) hstep
    (fun X s hXs hX => ⟨[], rfl, s, pReach_refl s, hXs ▸ hX⟩) hπ
  rw [Set.mem_singleton_iff] at hw₀ hw₁
  subst hw₀ hw₁
  exact ⟨ws.flatten, ⟨ws, hws, rfl⟩, by simpa using hp⟩

/-- **Label union preserves plan existence.**  Every old label `a` is a member of its new label
`r a`; every new label is a single old label or a group satisfying `UnionOk`.  A step of a group
label is serialised into the members whose factor moved. -/
theorem union_exists_iff (M : β → List α) (mv : α → ι) (r : α → β) (hr : ∀ a, a ∈ M (r a))
    (hok : ∀ b, (∃ a, M b = [a]) ∨ F.UnionOk (M b) mv) :
    (∃ π, (F.unionFTS M).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  classical
  constructor
  · rintro ⟨π, hπ⟩
    exact (union_soundBy M mv hok).solvable hπ
  · rintro ⟨π, hπ⟩
    obtain ⟨s, t, hs, ht, hrr⟩ := isPlan_iff_reach.1 hπ
    have key : ∀ i (w : List α) (s t : σ i), F.Reach i s w t →
        (F.unionFTS M).Reach i s (w.map r) t := by
      intro i w
      induction w with
      | nil => intro s t h; exact h
      | cons a w ih =>
        intro s t h
        obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
        exact reach_cons.2 ⟨m, ⟨a, hr a, hm⟩, ih m t hmt⟩
    exact ⟨π.map r, isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => key i π _ _ (hrr i)⟩⟩

end Union

end FTS
