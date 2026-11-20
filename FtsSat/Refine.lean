/-
# ∃-refinable replacements: easier tasks, harder plan extraction

All transformations so far either keep the plans of `F` (pruning, dropping determined factors)
or map them back by a fixed expansion of macro labels.  Here the transformed task `G` is only
required to be **∃-refinable**: every plan of `G` *guarantees* (by construction) that a plan of
`F` exists, of a prescribed shape, but finding it may require a search -- for a single factor a
path search, for a merged group of factors a reachability problem in their product (a SAT call).
In exchange `G` can be much smaller and its plans much shorter.

* `Emul F j w v` : outside factor `j`, the word `w` can do whatever `v` does
  (`∀ i ≠ j, Reach i s v t → Reach i s w t`).  Padding with labels that are (weak) τ outside
  `j` -- local moves, or prevail labels that only loop there -- emulates the empty word
  (`emul_nil_of_weakTau`, `emul_pad`).
* `exists_refinement` (the general principle, product level): a relation `R` between states of
  `G` and `F` such that every `G`-step `b` can be followed in `F` by *some* word of `ρ b`.  Every
  plan of `G` refines to a plan `w₀ w₁ ⋯ wₙ w_g` of `F` with `wₖ ∈ ρ bₖ`.
* `replace F j N` : replace factor `j` by an arbitrary NFA `N`.
  - `replace_refine` : if `N` is *weakly simulated* by factor `j` (each `N`-step `a` is matched
    by a word that emulates `a` outside `j`), every plan of `F.replace j N` refines to a plan of
    `F` -- the "∃-step contraction" of a factor.
  - `replace_complete` : if factor `j` maps homomorphically into `N` (on an invariant, up to a
    label renaming `r` that the other factors tolerate), plans of `F` map to plans of the result.
* Instances (each gives the same plan *existence*, `…_exists_iff`):
  - `quotient` (**local SCC collapse**): quotient factor `j` by any map `h` whose classes are
    connected by padding words (e.g. strongly connected components under labels local to `j`).
    Labels whose transitions stay inside the classes become self-loops and can be deleted
    from plans (`quotient_filter`): a truck in a road network local to it becomes a single
    state, and the plan contains no drive actions at all.
  - `free` (**free-factor elimination**): factor `j` can be dropped altogether if from every
    reachable state, every label it uses can be enabled, and a goal state reached, by padding.
    Only the labels `A` that `j` ever uses are kept (`free_exists_iff`), and the labels local to
    `j` disappear from plans (`free_filter`).
  - `closeNFA` (**initial/goal closure**): states padding-reachable from an initial state become
    initial, states from which a goal is padding-reachable become goals.
  - `bakeNFA` (**in-place baking**): the labels `D` (τ outside `j`) are deleted, every other
    label `a` of `j` gets the transitions of `D∗ a`, goals are closed under `D∗`.  No new
    labels; plans shrink by the number of `D`-occurrences (`bake_filter`).
* `emul_merge`, `group_quotient_exists_iff` : the same for a *group* of factors, by merging them
  first (`FTS.merge`).  Then the padding words live in the product of the group, and extracting
  an `F`-plan needs reachability in that product -- the cost moved from planning to extraction.
-/
import FtsSat.FactorDrop
import FtsSat.Merge

namespace FTS

open NFA

universe u v w

variable {ι : Type u} {α : Type w} {σ : ι → Type v}

/-! ## 1. Emulation outside a factor -/

section Emul

variable (F : FTS ι α σ)

/-- Outside factor `j`, the word `w` can do whatever the word `v` does. -/
def Emul (j : ι) (w v : List α) : Prop :=
  ∀ i, i ≠ j → ∀ s t : σ i, F.Reach i s v t → F.Reach i s w t

variable {F} {j : ι}

theorem emul_refl (w : List α) : F.Emul j w w := fun _ _ _ _ h => h

theorem Emul.append {w v w' v' : List α} (h : F.Emul j w v) (h' : F.Emul j w' v') :
    F.Emul j (w ++ w') (v ++ v') := by
  intro i hi s t hr
  obtain ⟨m, h1, h2⟩ := reach_append.1 hr
  exact reach_append.2 ⟨m, h i hi _ _ h1, h' i hi _ _ h2⟩

theorem Emul.flatten {ws : List (List α)} {π : List α}
    (h : List.Forall₂ (fun w a => F.Emul j w [a]) ws π) : F.Emul j ws.flatten π := by
  induction h with
  | nil => exact emul_refl _
  | cons hab _ ih => rw [List.flatten_cons]; exact hab.append ih

/-- Words of labels that only loop outside `j` emulate the empty word. -/
theorem emul_nil_of_weakTau {u : List α} (hu : ∀ a ∈ u, ∀ i, i ≠ j → F.IsWeakTau i a) :
    F.Emul j u [] := by
  intro i hi s t hr
  rw [reach_nil] at hr; subst hr
  exact reach_self_of_weakTau (fun a ha => hu a ha i hi) _

/-- Padding a word with labels that only loop outside `j`. -/
theorem emul_pad {u : List α} (hu : ∀ a ∈ u, ∀ i, i ≠ j → F.IsWeakTau i a) (v : List α) :
    F.Emul j (u ++ v) v :=
  (emul_nil_of_weakTau hu).append (emul_refl v)

end Emul

/-! ## Notions of correspondence

A transformation of `F` into `G` is described by two relations between plans of `G` (over the
labels `β`) and plans of `F` (over `α`):
* `G.SoundBy F R` (*reconstruction along `R`*): every plan `π'` of `G` has a plan `π` of `F`
  with `R π' π`;
* `G.CompleteBy F R` (*completeness along `R`*): every plan `π` of `F` has a plan `π'` of `G`
  with `R π' π`.
Both are monotone in `R` and compose (`FtsSat.Notions`). -/

section Notions

variable {ι' : Type*} {β : Type*} {σ' : ι' → Type*}

/-- **Reconstruction along `R`**: every plan of `G` is related by `R` to a plan of `F`. -/
def SoundBy (G : FTS ι' β σ') (F : FTS ι α σ) (R : List β → List α → Prop) : Prop :=
  ∀ π', G.IsPlan π' → ∃ π, R π' π ∧ F.IsPlan π

/-- **Completeness along `R`**: every plan of `F` is related by `R` to a plan of `G`. -/
def CompleteBy (G : FTS ι' β σ') (F : FTS ι α σ) (R : List β → List α → Prop) : Prop :=
  ∀ π, F.IsPlan π → ∃ π', G.IsPlan π' ∧ R π' π

variable {G : FTS ι' β σ'} {F : FTS ι α σ} {R : List β → List α → Prop}

theorem SoundBy.solvable (h : G.SoundBy F R) {π' : List β} (hπ' : G.IsPlan π') :
    ∃ π, F.IsPlan π :=
  let ⟨π, _, hp⟩ := h π' hπ'
  ⟨π, hp⟩

theorem CompleteBy.solvable (h : G.CompleteBy F R) {π : List α} (hπ : F.IsPlan π) :
    ∃ π', G.IsPlan π' :=
  let ⟨π', hp, _⟩ := h π hπ
  ⟨π', hp⟩

/-- **Refinement by languages**: `π` is `w₁ ⋯ wₙ` with `wₖ ∈ ρ (π'ₖ)`. -/
def LangRef (ρ : β → Set (List α)) (π' : List β) (π : List α) : Prop :=
  ∃ ws : List (List α), List.Forall₂ (fun w b => w ∈ ρ b) ws π' ∧ π = ws.flatten

end Notions

/-- **Refinement by emulation outside `j`**: `π` is `w₀ w₁ ⋯ wₙ w_g` where `wₖ` emulates the
`k`-th label of `π'` outside factor `j`, and `w₀`, `w_g` emulate `ε` there. -/
def EmRef (F : FTS ι α σ) (j : ι) (π' π : List α) : Prop :=
  ∃ w₀ ws w₁, F.Emul j w₀ [] ∧ List.Forall₂ (fun w a => F.Emul j w [a]) ws π' ∧
    F.Emul j w₁ [] ∧ π = w₀ ++ ws.flatten ++ w₁

/-! ## 2. The general principle: weak simulation with refinement words -/

section WeakSim

variable {ι' : Type*} {β : Type*} {σ' : ι' → Type*} {F : FTS ι α σ} {G : FTS ι' β σ'}

theorem refine_reach (R : (∀ i, σ' i) → (∀ i, σ i) → Prop) (ρ : β → Set (List α))
    (hstep : ∀ X Y s b, R X s → (∀ i, G.T i (X i) b (Y i)) →
      ∃ w ∈ ρ b, ∃ t, F.PReach s w t ∧ R Y t) :
    ∀ (π' : List β) X Y s, R X s → G.PReach X π' Y →
      ∃ ws : List (List α), List.Forall₂ (fun w b => w ∈ ρ b) ws π' ∧
        ∃ t, F.PReach s ws.flatten t ∧ R Y t := by
  intro π'
  induction π' with
  | nil =>
    intro X Y s hR hr
    rw [pReach_nil] at hr; subst hr
    exact ⟨[], List.Forall₂.nil, s, pReach_refl s, hR⟩
  | cons b π' ih =>
    intro X Y s hR hr
    obtain ⟨M, hM, hMY⟩ := pReach_cons.1 hr
    obtain ⟨w, hw, m, hm, hRm⟩ := hstep X M s b hR hM
    obtain ⟨ws, hws, t, ht, hRt⟩ := ih M Y m hRm hMY
    exact ⟨w :: ws, List.Forall₂.cons hw hws, t,
      by rw [List.flatten_cons]; exact pReach_append.2 ⟨m, hm, ht⟩, hRt⟩

/-- **∃-refinement.**  If `F` weakly simulates `G` -- initial states of `G` are related to
states reachable from initial states of `F` by a word of `P₀`, every `G`-step `b` is followed by
some word of `ρ b`, and from states related to goal states of `G` a goal state of `F` is reached
by a word of `P₁` -- then every plan of `G` refines to a plan of `F`. -/
theorem exists_refinement (R : (∀ i, σ' i) → (∀ i, σ i) → Prop) (ρ : β → Set (List α))
    (P₀ P₁ : Set (List α))
    (hinit : ∀ X, (∀ i, X i ∈ (G.factor i).start) → ∃ s, (∀ i, s i ∈ (F.factor i).start) ∧
      ∃ w ∈ P₀, ∃ t, F.PReach s w t ∧ R X t)
    (hstep : ∀ X Y s b, R X s → (∀ i, G.T i (X i) b (Y i)) →
      ∃ w ∈ ρ b, ∃ t, F.PReach s w t ∧ R Y t)
    (hgoal : ∀ X s, R X s → (∀ i, X i ∈ (G.factor i).accept) →
      ∃ w ∈ P₁, ∃ t, F.PReach s w t ∧ ∀ i, t i ∈ (F.factor i).accept)
    {π' : List β} (hπ : G.IsPlan π') :
    ∃ w₀ ∈ P₀, ∃ ws : List (List α), List.Forall₂ (fun w b => w ∈ ρ b) ws π' ∧
      ∃ w₁ ∈ P₁, F.IsPlan (w₀ ++ ws.flatten ++ w₁) := by
  obtain ⟨X, Y, hX, hY, hr⟩ := isPlan_iff_pReach.1 hπ
  obtain ⟨s, hs, w₀, hw₀, m, hm, hRm⟩ := hinit X hX
  obtain ⟨ws, hws, t, ht, hRt⟩ := refine_reach R ρ hstep π' X Y m hRm hr
  obtain ⟨w₁, hw₁, g, hg, hgacc⟩ := hgoal Y t hRt hY
  exact ⟨w₀, hw₀, ws, hws, w₁, hw₁, isPlan_iff_pReach.2
    ⟨s, g, hs, hgacc, pReach_append.2 ⟨t, pReach_append.2 ⟨m, hm, ht⟩, hg⟩⟩⟩

end WeakSim

/-! ## 3. Replacing a factor -/

section Replace

/-- State types after replacing factor `j` by a factor with states `τ`. -/
def RState (σ : ι → Type v) (j : ι) (τ : Type v) : Option {i // i ≠ j} → Type v
  | none => τ
  | some i => σ i.1

/-- Replace factor `j` by the NFA `N` (index `none`); the other factors keep their index. -/
def replace (F : FTS ι α σ) (j : ι) {τ : Type v} (N : NFA α τ) :
    FTS (Option {i // i ≠ j}) α (RState σ j τ) where
  factor
    | none => N
    | some i => F.factor i.1

/-- A product state of the replaced FTS. -/
def joinState {j : ι} {τ : Type v} (x : τ) (s : ∀ i : {i // i ≠ j}, σ i.1) :
    ∀ o, RState σ j τ o
  | none => x
  | some i => s i

/-- The state of the new factor. -/
def noneState {j : ι} {τ : Type v} (X : ∀ o, RState σ j τ o) : τ := X none

/-- The state of an old factor. -/
def someState {j : ι} {τ : Type v} (X : ∀ o, RState σ j τ o) (i : {i // i ≠ j}) : σ i.1 :=
  X (some i)

variable {F : FTS ι α σ} {j : ι} {τ : Type v} {N : NFA α τ}

theorem reach_replace_some {i : {i // i ≠ j}} {s t : σ i.1} {w : List α} :
    (F.replace j N).Reach (some i) s w t ↔ F.Reach i.1 s w t := Iff.rfl

/-- **∃-step contraction of a factor.**  Factor `j` weakly simulates `N` up to padding: every
`N`-step `a` from a state related (`R`) to a state of `j` is matched by a word of `j` that
emulates `a` outside `j`; initial and goal states are matched by words emulating `ε`.  Then
every plan `a₁ ⋯ aₙ` of `F.replace j N` refines to a plan `w₀ w₁ ⋯ wₙ w_g` of `F`, where the
`wₖ` behave like `aₖ` outside `j` (finding them is a search in factor `j` only). -/
theorem replace_refine (R : τ → σ j → Prop)
    (hinit : ∀ x ∈ N.start, ∃ s ∈ (F.factor j).start, ∃ w t,
      F.Emul j w [] ∧ F.Reach j s w t ∧ R x t)
    (hstep : ∀ x a y s, R x s → y ∈ N.step x a → ∃ w t,
      F.Emul j w [a] ∧ F.Reach j s w t ∧ R y t)
    (hgoal : ∀ x s, R x s → x ∈ N.accept → ∃ w t,
      F.Emul j w [] ∧ F.Reach j s w t ∧ t ∈ (F.factor j).accept)
    {π : List α} (hπ : (F.replace j N).IsPlan π) :
    ∃ w₀ ws w₁, F.Emul j w₀ [] ∧ List.Forall₂ (fun w a => F.Emul j w [a]) ws π ∧
      F.Emul j w₁ [] ∧ F.IsPlan (w₀ ++ ws.flatten ++ w₁) := by
  classical
  obtain ⟨w₀, hw₀, ws, hws, w₁, hw₁, hp⟩ := exists_refinement (F := F) (G := F.replace j N)
    (fun (X : ∀ o, RState σ j τ o) (s : ∀ i, σ i) =>
      R (noneState X) (s j) ∧ ∀ i (hi : i ≠ j), s i = someState X ⟨i, hi⟩)
    (fun a => {w | F.Emul j w [a]}) {w | F.Emul j w []} {w | F.Emul j w []}
    (by
      intro X hX
      obtain ⟨s₀, hs₀, w, t₀, hw, hr, hR⟩ := hinit (noneState X) (hX none)
      refine ⟨extendState (fun i : {i // i ≠ j} => someState X i) s₀, fun i => ?_, w, hw,
        extendState (fun i : {i // i ≠ j} => someState X i) t₀, fun i => ?_,
        ⟨by rw [extendState_self]; exact hR, fun i hi => extendState_ne _ _ hi⟩⟩
      · by_cases hi : i = j
        · subst hi; rw [extendState_self]; exact hs₀
        · rw [extendState_ne _ _ hi]; exact hX (some ⟨i, hi⟩)
      · by_cases hi : i = j
        · subst hi; rw [extendState_self, extendState_self]; exact hr
        · rw [extendState_ne _ _ hi, extendState_ne _ _ hi]
          exact hw i hi _ _ (reach_nil.2 rfl))
    (by
      intro X Y s a hR hT
      obtain ⟨w, t₀, hw, hr, hR'⟩ := hstep (noneState X) a (noneState Y) (s j) hR.1 (hT none)
      refine ⟨w, hw, extendState (fun i : {i // i ≠ j} => someState Y i) t₀, fun i => ?_,
        ⟨by rw [extendState_self]; exact hR', fun i hi => extendState_ne _ _ hi⟩⟩
      by_cases hi : i = j
      · subst hi; rw [extendState_self]; exact hr
      · rw [extendState_ne _ _ hi, hR.2 i hi]
        have h1 : F.T i (someState X ⟨i, hi⟩) a (someState Y ⟨i, hi⟩) := hT (some ⟨i, hi⟩)
        exact hw i hi _ _ (reach_singleton.2 h1))
    (by
      intro X s hR hY
      obtain ⟨w, t₀, hw, hr, hacc⟩ := hgoal (noneState X) (s j) hR.1 (hY none)
      refine ⟨w, hw, extendState (fun i : {i // i ≠ j} => s i.1) t₀, fun i => ?_, fun i => ?_⟩
      · by_cases hi : i = j
        · subst hi; rw [extendState_self]; exact hr
        · rw [extendState_ne _ _ hi]
          exact hw i hi _ _ (reach_nil.2 rfl)
      · by_cases hi : i = j
        · subst hi; rw [extendState_self]; exact hacc
        · rw [extendState_ne _ _ hi]
          show s i ∈ (F.factor i).accept
          rw [hR.2 i hi]; exact hY (some ⟨i, hi⟩))
    hπ
  exact ⟨w₀, ws, w₁, hw₀, hws, hw₁, hp⟩

/-- Plan existence version of `replace_refine`. -/
theorem replace_refine_exists (R : τ → σ j → Prop)
    (hinit : ∀ x ∈ N.start, ∃ s ∈ (F.factor j).start, ∃ w t,
      F.Emul j w [] ∧ F.Reach j s w t ∧ R x t)
    (hstep : ∀ x a y s, R x s → y ∈ N.step x a → ∃ w t,
      F.Emul j w [a] ∧ F.Reach j s w t ∧ R y t)
    (hgoal : ∀ x s, R x s → x ∈ N.accept → ∃ w t,
      F.Emul j w [] ∧ F.Reach j s w t ∧ t ∈ (F.factor j).accept)
    {π : List α} (hπ : (F.replace j N).IsPlan π) : ∃ π₀, F.IsPlan π₀ :=
  let ⟨_, _, _, _, _, _, hp⟩ := replace_refine R hinit hstep hgoal hπ
  ⟨_, hp⟩

/-- `replace_refine` as a reconstruction statement: `F.replace j N` reconstructs along `EmRef`. -/
theorem replace_soundBy (R : τ → σ j → Prop)
    (hinit : ∀ x ∈ N.start, ∃ s ∈ (F.factor j).start, ∃ w t,
      F.Emul j w [] ∧ F.Reach j s w t ∧ R x t)
    (hstep : ∀ x a y s, R x s → y ∈ N.step x a → ∃ w t,
      F.Emul j w [a] ∧ F.Reach j s w t ∧ R y t)
    (hgoal : ∀ x s, R x s → x ∈ N.accept → ∃ w t,
      F.Emul j w [] ∧ F.Reach j s w t ∧ t ∈ (F.factor j).accept) :
    (F.replace j N).SoundBy F (F.EmRef j) := fun _ hπ =>
  let ⟨w₀, ws, w₁, h₀, hws, h₁, hp⟩ := replace_refine R hinit hstep hgoal hπ
  ⟨_, ⟨w₀, ws, w₁, h₀, hws, h₁, rfl⟩, hp⟩

theorem reach_inv {P : σ j → Prop} (hP : ∀ s a t, P s → F.T j s a t → P t) :
    ∀ {w : List α} {s t : σ j}, P s → F.Reach j s w t → P t
  | [], s, t, hs, hr => by rw [reach_nil] at hr; exact hr ▸ hs
  | a :: w, s, t, hs, hr => by
    obtain ⟨m, hm, hmt⟩ := reach_cons.1 hr
    exact reach_inv hP (hP s a m hs hm) hmt

/-- **Completeness of a replacement.**  If factor `j` maps into `N` by `h` on an invariant `P`,
up to a label renaming `r` that the other factors tolerate, every plan `π` of `F` gives the
plan `π.map r` of `F.replace j N`. -/
theorem replace_complete (P : σ j → Prop) (h : σ j → τ) (r : α → α)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hinit : ∀ s ∈ (F.factor j).start, h s ∈ N.start)
    (hstep : ∀ s a t, P s → F.T j s a t → h t ∈ N.step (h s) (r a))
    (hgoal : ∀ s, P s → s ∈ (F.factor j).accept → h s ∈ N.accept)
    (hother : ∀ i, i ≠ j → ∀ (s : σ i) a t, F.T i s a t → F.T i s (r a) t)
    {π : List α} (hπ : F.IsPlan π) : (F.replace j N).IsPlan (π.map r) := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ
  have kj : ∀ (π : List α) (s t : σ j), P s → F.Reach j s π t →
      (F.replace j N).Reach none (h s) (π.map r) (h t) := by
    intro π
    induction π with
    | nil => intro s t _ hr; rw [reach_nil] at hr; subst hr; exact reach_nil.2 rfl
    | cons a π ih =>
      intro s t hs hr
      obtain ⟨m, hm, hmt⟩ := reach_cons.1 hr
      exact reach_cons.2 ⟨h m, hstep s a m hs hm, ih m t (hP s a m hs hm) hmt⟩
  have ki : ∀ i, i ≠ j → ∀ (π : List α) (s t : σ i), F.Reach i s π t →
      F.Reach i s (π.map r) t := by
    intro i hi π
    induction π with
    | nil => intro s t hr; exact hr
    | cons a π ih =>
      intro s t hr
      obtain ⟨m, hm, hmt⟩ := reach_cons.1 hr
      exact reach_cons.2 ⟨m, hother i hi s a m hm, ih m t hmt⟩
  refine isPlan_iff_reach.2 ⟨joinState (h (s j)) (fun i => s i.1),
    joinState (h (t j)) (fun i => t i.1), fun o => ?_, fun o => ?_, fun o => ?_⟩
  · rcases o with _ | i
    · exact hinit _ (hs j)
    · exact hs i.1
  · rcases o with _ | i
    · exact hgoal _ (reach_inv hP (hP₀ _ (hs j)) (hr j)) (ht j)
    · exact ht i.1
  · rcases o with _ | i
    · exact kj π _ _ (hP₀ _ (hs j)) (hr j)
    · exact ki i.1 i.2 π _ _ (hr i.1)

/-- Labels that only have self-loops (in every factor) can be deleted from plans. -/
theorem isPlan_filter_of_loopOnly {ι : Type*} {σ : ι → Type*} {G : FTS ι α σ} (D : Set α)
    [DecidablePred (· ∈ D)] (hD : ∀ d ∈ D, ∀ i (s t : σ i), G.T i s d t → t = s)
    {π : List α} (h : G.IsPlan π) : G.IsPlan (π.filter fun a => decide (a ∉ D)) := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 h
  refine isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => ?_⟩
  have key : ∀ (π : List α) (s t : σ i), G.Reach i s π t →
      G.Reach i s (π.filter fun a => decide (a ∉ D)) t := by
    intro π
    induction π with
    | nil => intro s t hr; exact hr
    | cons a π ih =>
      intro s t hr
      obtain ⟨m, hm, hmt⟩ := reach_cons.1 hr
      by_cases ha : a ∈ D
      · rw [List.filter_cons_of_neg (by simpa using ha)]
        rw [hD a ha i s m hm] at hmt
        exact ih s t hmt
      · rw [List.filter_cons_of_pos (by simpa using ha)]
        exact reach_cons.2 ⟨m, hm, ih m t hmt⟩
  exact key π _ _ (hr i)

end Replace

/-! ## 4. Instances -/

section Instances

variable {F : FTS ι α σ} {j : ι}

/-! ### Local SCC collapse -/

variable (F j) in
/-- The image of factor `j`, restricted to the states satisfying `P`, under `h`. -/
def imageNFA (P : σ j → Prop) {τ : Type v} (h : σ j → τ) : NFA α τ where
  step x a := {y | ∃ s t, P s ∧ h s = x ∧ h t = y ∧ F.T j s a t}
  start := {x | ∃ s ∈ (F.factor j).start, h s = x}
  accept := {x | ∃ s, P s ∧ s ∈ (F.factor j).accept ∧ h s = x}

/-- Plans of the transformed task refine to plans of `F` along `EmRef` (`quotient_exists_iff`). -/
theorem quotient_soundBy (P : σ j → Prop) {τ : Type v} (h : σ j → τ)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hconn : ∀ s s', P s → P s' → h s = h s' → ∃ w, F.Emul j w [] ∧ F.Reach j s w s') :
    (F.replace j (F.imageNFA j P h)).SoundBy F (F.EmRef j) := by
  refine replace_soundBy (fun x s => P s ∧ h s = x) ?_ ?_ ?_
  · rintro x ⟨s, hs, rfl⟩
    exact ⟨s, hs, [], s, emul_refl [], reach_nil.2 rfl, hP₀ s hs, rfl⟩
  · rintro x a y s ⟨hPs, rfl⟩ ⟨s₁, t₁, hP₁, hs₁, rfl, hT⟩
    obtain ⟨w, hw, hr⟩ := hconn s s₁ hPs hP₁ hs₁.symm
    exact ⟨w ++ [a], t₁, hw.append (emul_refl [a]),
      reach_append.2 ⟨s₁, hr, reach_singleton.2 hT⟩, hP s₁ a t₁ hP₁ hT, rfl⟩
  · rintro x s ⟨hPs, rfl⟩ ⟨g, hPg, hacc, hg⟩
    obtain ⟨w, hw, hr⟩ := hconn s g hPs hPg hg.symm
    exact ⟨w, g, hw, hr, hacc⟩

/-- **Quotient by padding-connected classes.**  `P` is an invariant of factor `j` (e.g. its
reachable states) and any two `P`-states with the same image are connected by a word that
emulates `ε` outside `j` (e.g. both lie in one SCC of the labels local to `j`).  Then replacing
factor `j` by its image preserves plan existence. -/
theorem quotient_exists_iff (P : σ j → Prop) {τ : Type v} (h : σ j → τ)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hconn : ∀ s s', P s → P s' → h s = h s' → ∃ w, F.Emul j w [] ∧ F.Reach j s w s') :
    (∃ π, (F.replace j (F.imageNFA j P h)).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π, hπ⟩
    exact (quotient_soundBy P h hP₀ hP hconn).solvable hπ
  · rintro ⟨π, hπ⟩
    refine ⟨π.map id, replace_complete (N := F.imageNFA j P h) P h id hP₀ hP
      (fun s hs => ⟨s, hs, rfl⟩)
      (fun s a t hs hT => ⟨s, t, hs, rfl, rfl, hT⟩) (fun s hs hacc => ⟨s, hs, hacc, rfl⟩)
      (fun _ _ _ _ _ hT => hT) hπ⟩

/-- **Collapsed labels disappear.**  Labels `D` that only loop outside `j` and never leave a
class of `h` (on `P`) are self-loops of the quotient: every plan `π` of `F` yields the plan
`π` without `D` of the quotient task. -/
theorem quotient_filter (P : σ j → Prop) {τ : Type v} (h : σ j → τ)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (D : Set α) [DecidablePred (· ∈ D)]
    (hDo : ∀ d ∈ D, ∀ i, i ≠ j → ∀ s t : σ i, F.T i s d t → t = s)
    (hDj : ∀ d ∈ D, ∀ s t, P s → F.T j s d t → h s = h t)
    {π : List α} (hπ : F.IsPlan π) :
    (F.replace j (F.imageNFA j P h)).IsPlan (π.filter fun a => decide (a ∉ D)) := by
  have := replace_complete (N := F.imageNFA j P h) P h id hP₀ hP (fun s hs => ⟨s, hs, rfl⟩)
    (fun s a t hs hT => ⟨s, t, hs, rfl, rfl, hT⟩) (fun s hs hacc => ⟨s, hs, hacc, rfl⟩)
    (fun _ _ _ _ _ hT => hT) hπ
  rw [List.map_id] at this
  refine isPlan_filter_of_loopOnly D (fun d hd o x y hT => ?_) this
  rcases o with _ | i
  · change ∃ s t, P s ∧ h s = x ∧ h t = y ∧ F.T j s d t at hT
    obtain ⟨s, t, hs, rfl, rfl, hT⟩ := hT
    exact (hDj d hd s t hs hT).symm
  · exact hDo d hd i.1 i.2 x y hT

/-! ### Free-factor elimination -/

/-- A factor without state: the labels of `A` are always enabled, all others never. -/
def freeNFA (A : Set α) : NFA α PUnit.{v + 1} where
  step _ a := {_y | a ∈ A}
  start := Set.univ
  accept := Set.univ

/-- Plans of the transformed task refine to plans of `F` along `EmRef` (`free_exists_iff`). -/
theorem free_soundBy (P : σ j → Prop) (A : Set α)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hne : ((F.factor j).start).Nonempty)
    (henable : ∀ s a, P s → a ∈ A → ∃ w t, F.Emul j w [a] ∧ F.Reach j s w t)
    (hfin : ∀ s, P s → ∃ w t, F.Emul j w [] ∧ F.Reach j s w t ∧ t ∈ (F.factor j).accept) :
    (F.replace j (freeNFA A)).SoundBy F (F.EmRef j) := by
  refine replace_soundBy (fun _ s => P s) ?_ ?_ ?_
  · intro _ _
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, [], s, emul_refl [], reach_nil.2 rfl, hP₀ s hs⟩
  · intro _ a _ s hs ha
    obtain ⟨w, t, hw, hr⟩ := henable s a hs ha
    exact ⟨w, t, hw, hr, reach_inv hP hs hr⟩
  · intro _ s hs _
    exact hfin s hs

/-- **Free-factor elimination.**  On an invariant `P` of factor `j` (e.g. its reachable
states), every label of `A` can be enabled and executed by padding, a goal can be reached by
padding, and no label outside `A` is used.  Then factor `j` can be dropped (keeping only the
labels `A`): plan existence is preserved, and plans of the reduced task refine to plans of `F` by
inserting padding words in factor `j`. -/
theorem free_exists_iff (P : σ j → Prop) (A : Set α)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hne : ((F.factor j).start).Nonempty)
    (henable : ∀ s a, P s → a ∈ A → ∃ w t, F.Emul j w [a] ∧ F.Reach j s w t)
    (hfin : ∀ s, P s → ∃ w t, F.Emul j w [] ∧ F.Reach j s w t ∧ t ∈ (F.factor j).accept)
    (hA : ∀ s a t, P s → F.T j s a t → a ∈ A) :
    (∃ π, (F.replace j (freeNFA A)).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π, hπ⟩
    exact (free_soundBy P A hP₀ hP hne henable hfin).solvable hπ
  · rintro ⟨π, hπ⟩
    exact ⟨_, replace_complete (N := freeNFA A) P (fun _ => PUnit.unit) id hP₀ hP
      (fun _ _ => Set.mem_univ _)
      (fun s a t hs hT => hA s a t hs hT) (fun _ _ _ => Set.mem_univ _)
      (fun _ _ _ _ _ hT => hT) hπ⟩

/-- In the free-factor reduction, labels that only loop outside `j` (e.g. local moves of `j`)
disappear from plans: every plan `π` of `F` gives a plan consisting of the other labels. -/
theorem free_filter (P : σ j → Prop) (A : Set α)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hA : ∀ s a t, P s → F.T j s a t → a ∈ A)
    (D : Set α) [DecidablePred (· ∈ D)]
    (hDo : ∀ d ∈ D, ∀ i, i ≠ j → ∀ s t : σ i, F.T i s d t → t = s)
    {π : List α} (hπ : F.IsPlan π) :
    (F.replace j (freeNFA A)).IsPlan (π.filter fun a => decide (a ∉ D)) := by
  have := replace_complete (N := freeNFA A) P (fun _ => PUnit.unit) id hP₀ hP
    (fun _ _ => Set.mem_univ _) (fun s a t hs hT => hA s a t hs hT)
    (fun _ _ _ => Set.mem_univ _) (fun _ _ _ _ _ hT => hT) hπ
  rw [List.map_id] at this
  refine isPlan_filter_of_loopOnly D (fun d hd o x y hT => ?_) this
  rcases o with _ | i
  · exact Subsingleton.elim (α := PUnit) _ _
  · exact hDo d hd i.1 i.2 x y hT

/-! ### Initial and goal closure -/

variable (F j) in
/-- Factor `j` with initial states closed forward and goal states closed backward under words
emulating `ε` outside `j`. -/
def closeNFA : NFA α (σ j) where
  step := (F.factor j).step
  start := {t | ∃ s ∈ (F.factor j).start, ∃ w, F.Emul j w [] ∧ F.Reach j s w t}
  accept := {s | ∃ w t, F.Emul j w [] ∧ F.Reach j s w t ∧ t ∈ (F.factor j).accept}

/-- Plans of the transformed task refine to plans of `F` along `EmRef` (`close_exists_iff`). -/
theorem close_soundBy :
    (F.replace j (F.closeNFA j)).SoundBy F (F.EmRef j) := by
  refine replace_soundBy (fun x s => x = s) ?_ ?_ ?_
  · rintro x ⟨s, hs, w, hw, hr⟩
    exact ⟨s, hs, w, x, hw, hr, rfl⟩
  · rintro x a y s rfl hT
    exact ⟨[a], y, emul_refl [a], reach_singleton.2 hT, rfl⟩
  · rintro x s rfl hacc
    exact hacc

theorem close_exists_iff :
    (∃ π, (F.replace j (F.closeNFA j)).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π, hπ⟩
    exact (close_soundBy ).solvable hπ
  · rintro ⟨π, hπ⟩
    exact ⟨_, replace_complete (N := F.closeNFA j) (fun _ => True) id id (fun _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun s hs => ⟨s, hs, [], emul_refl [], reach_nil.2 rfl⟩)
      (fun _ _ _ _ hT => hT) (fun s _ hacc => ⟨[], s, emul_refl [], reach_nil.2 rfl, hacc⟩)
      (fun _ _ _ _ _ hT => hT) hπ⟩

/-! ### In-place baking -/

variable (F j) in
/-- Factor `j` with the labels `D` baked into the others: `D` loses its transitions, every other
label `a` gets the transitions of `D∗ a`, and goals are closed under `D∗`. -/
def bakeNFA (D : Set α) : NFA α (σ j) where
  step s a := {t | a ∉ D ∧ ∃ u, Over D u ∧ F.Reach j s (u ++ [a]) t}
  start := (F.factor j).start
  accept := {s | ∃ u t, Over D u ∧ F.Reach j s u t ∧ t ∈ (F.factor j).accept}

theorem bake_soundBy {D : Set α} (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) :
    (F.replace j (F.bakeNFA j D)).SoundBy F (F.EmRef j) := by
  have hpad : ∀ u, Over D u → ∀ v, F.Emul j (u ++ v) v := fun u hu v =>
    emul_pad (fun a ha i hi => isWeakTau_of_isTau (hD a (hu a ha) i hi)) v
  refine replace_soundBy (fun x s => x = s) ?_ ?_ ?_
  · intro x hx
    exact ⟨x, hx, [], x, emul_refl [], reach_nil.2 rfl, rfl⟩
  · rintro x a y s rfl ⟨-, u, hu, hr⟩
    exact ⟨u ++ [a], y, hpad u hu [a], hr, rfl⟩
  · rintro x s rfl ⟨u, t, hu, hr, hacc⟩
    exact ⟨u, t, by simpa using hpad u hu [], hr, hacc⟩

theorem bake_refine_exists {D : Set α} (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    {π : List α} (hπ : (F.replace j (F.bakeNFA j D)).IsPlan π) : ∃ π₀, F.IsPlan π₀ :=
  (bake_soundBy hD).solvable hπ

/-- **In-place baking deletes the baked labels.**  Every plan `π` of `F` gives the plan
`π` without `D` of the baked task (so plans shrink by the number of `D`-occurrences). -/
theorem bake_filter {D : Set α} [DecidablePred (· ∈ D)]
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) {π : List α} (hπ : F.IsPlan π) :
    (F.replace j (F.bakeNFA j D)).IsPlan (π.filter fun a => decide (a ∉ D)) := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ
  -- factor `j`: the pending `D`-prefix is consumed by the next kept label
  have kj : ∀ (π u : List α) (s₀ t : σ j), Over D u → F.Reach j s₀ (u ++ π) t →
      ∃ t', (F.replace j (F.bakeNFA j D)).Reach none s₀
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
        have hr' : F.Reach j s₀ ((u ++ [a]) ++ π) t := by simpa using hr
        obtain ⟨m, h1, h2⟩ := reach_append.1 hr'
        obtain ⟨t', hr'', hv⟩ := ih [] m t (by simp [Over]) h2
        exact ⟨t', reach_cons.2 ⟨m, ⟨ha, u, hu, h1⟩, hr''⟩, hv⟩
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
    · exact ⟨v, t j, hv, hvt, ht j⟩
    · exact ht i.1
  · rcases o with _ | i
    · exact hr'
    · exact ki i.1 i.2 π _ _ (hr i.1)

theorem bake_exists_iff {D : Set α} [DecidablePred (· ∈ D)]
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) :
    (∃ π, (F.replace j (F.bakeNFA j D)).IsPlan π) ↔ ∃ π, F.IsPlan π :=
  ⟨fun ⟨_, hπ⟩ => bake_refine_exists hD hπ, fun ⟨_, hπ⟩ => ⟨_, bake_filter hD hπ⟩⟩

end Instances

/-! ## 5. Groups of factors: extraction needs a search in a product -/

section Group

variable {κ : Type u} {F : FTS ι α σ} {g : ι → κ} {k : κ}

/-- Emulation in the merged task follows from emulation in all factors outside the group. -/
theorem emul_merge {w v : List α}
    (h : ∀ i, g i ≠ k → ∀ s t : σ i, F.Reach i s v t → F.Reach i s w t) :
    (F.merge g).Emul k w v := by
  intro k' hk' S T hr
  exact reach_merge.2 fun i => h i.1 (by rw [i.2]; exact hk') _ _ (reach_merge.1 hr i)

/-- Words of labels that only loop outside the group emulate `ε` outside the merged factor. -/
theorem emul_merge_nil_of_weakTau {w : List α}
    (hw : ∀ a ∈ w, ∀ i, g i ≠ k → F.IsWeakTau i a) : (F.merge g).Emul k w [] :=
  emul_merge fun i hi s t hr => by
    rw [reach_nil] at hr; subst hr
    exact reach_self_of_weakTau (fun a ha => hw a ha i hi) _

/-- **Group quotient.**  Merge the group `k` of factors and collapse its product states along
`h`, where states of a class are connected (in the product of the group) by words whose labels
only loop outside the group.  Plan existence is preserved; extracting a plan of `F` requires
finding these connecting words, i.e. reachability in the product of the group. -/
theorem group_quotient_exists_iff (P : (∀ i : {i // g i = k}, σ i.1) → Prop)
    {τ : Type (max u v)} (h : (∀ i : {i // g i = k}, σ i.1) → τ)
    (hP₀ : ∀ S ∈ ((F.merge g).factor k).start, P S)
    (hP : ∀ S a T, P S → (F.merge g).T k S a T → P T)
    (hconn : ∀ S S', P S → P S' → h S = h S' → ∃ w,
      (∀ a ∈ w, ∀ i, g i ≠ k → F.IsWeakTau i a) ∧ (F.merge g).Reach k S w S') :
    (∃ π, ((F.merge g).replace k ((F.merge g).imageNFA k P h)).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  rw [quotient_exists_iff (F := F.merge g) (j := k) P h hP₀ hP fun S S' hS hS' he => by
    obtain ⟨w, hw, hr⟩ := hconn S S' hS hS' he
    exact ⟨w, emul_merge_nil_of_weakTau hw, hr⟩]
  exact exists_congr fun _ => isPlan_merge_iff

end Group

end FTS
