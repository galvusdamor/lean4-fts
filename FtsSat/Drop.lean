/-
# Dropping labels

Dropping a set of labels from an FTS keeps only the labels of a set `K` (all transitions of the
other labels are removed, `FTS.restrict`).  Dropping is *safe* if every plan of the original
task can be turned into a plan that only uses labels of `K` (the converse is trivial: every plan
of the restricted task is a plan of the original task).

Main definitions

* `FTS.restrict F K` : the FTS in which only labels in `K` have transitions.
* `FTS.PReach F s w t` : `w` leads from the product state `s` to `t`.
* `FTS.Over K w`     : `w` only uses labels in `K`.
* `FTS.subst W π`    : all words obtained from `π` by replacing every label `a` by a word of
  `W a`.

Main results

* `FTS.exists_plan_over_of_cover` (most general, *contextual* condition): if
  every product transition `s →d m` of a dropped label `d` can be replaced by a `K`-word of
  `W d` leading from `s` to `m`, *at least whenever `s` is reachable from an initial state with
  `K`-labels and `m` can still reach a goal state*, then every plan `π` of `F` has a plan
  `π' ∈ subst W π` that only uses labels in `K`.
* `FTS.safe_drop_iff` (**exact characterisation**): dropping all labels outside `K` is safe for
  every choice of initial and goal states iff every product transition of a dropped label can be
  replaced by a product run over `K`.
* `FTS.exists_plan_over_of_sync_cover` (**factored condition**): it suffices that every dropped
  label `d` is *covered* by a synchronisable language `W d` of `K`-words, i.e. every factor
  transition of `d` is simulated in that factor by some word of `W d`.  Instances:
  - `cover_of_dominated`: `d` is dominated by a kept label `k` (every transition of `d` is one of
    `k`, in every factor);
  - `cover_of_singleton_mem`: after a (synchronisable) transformation `F.extend L` with
    `[d] ∈ L b`, the old label `d` is covered by the new label `b`.
* Corollaries:
  - `exists_plan_extend_drop_iff`: a synchronisable transformation followed by dropping old
    labels `d` with `[d] ∈ L b` preserves plan existence (in both directions);
  - `exists_plan_closure_drop_iff`: add the transitive closure `l⁺` of a label `l` which is τ
    outside one factor and drop `l` itself;
  - `exists_plan_bake_drop_iff`: bake `l` into every label (`l∗ l₂` for all `l₂`) and drop *all*
    original labels.
-/
import FtsSat.Transform

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {β : Type*} {σ : ι → Type*}

/-! ## Product runs -/

section PReach

variable (F : FTS ι α σ)

/-- `w` leads from the product state `s` to the product state `t`. -/
def PReach (s : ∀ i, σ i) (w : List α) (t : ∀ i, σ i) : Prop := ∀ i, F.Reach i (s i) w (t i)

/-- `w` only uses labels in `K`. -/
def Over (K : Set α) (w : List α) : Prop := ∀ a ∈ w, a ∈ K

variable {F}

theorem pReach_nil {s t : ∀ i, σ i} : F.PReach s [] t ↔ t = s := by
  simp [PReach, funext_iff, eq_comm]

theorem pReach_refl (s : ∀ i, σ i) : F.PReach s [] s := pReach_nil.2 rfl

theorem pReach_append {s t : ∀ i, σ i} {u v : List α} :
    F.PReach s (u ++ v) t ↔ ∃ m, F.PReach s u m ∧ F.PReach m v t := by
  constructor
  · intro h
    choose m h1 h2 using fun i => reach_append.1 (h i)
    exact ⟨m, h1, h2⟩
  · rintro ⟨m, h1, h2⟩ i
    exact reach_append.2 ⟨m i, h1 i, h2 i⟩

theorem pReach_cons {s t : ∀ i, σ i} {a : α} {w : List α} :
    F.PReach s (a :: w) t ↔ ∃ m, (∀ i, F.T i (s i) a (m i)) ∧ F.PReach m w t := by
  constructor
  · intro h
    choose m h1 h2 using fun i => reach_cons.1 (h i)
    exact ⟨m, h1, h2⟩
  · rintro ⟨m, h1, h2⟩ i
    exact reach_cons.2 ⟨m i, h1 i, h2 i⟩

theorem pReach_singleton {s t : ∀ i, σ i} {a : α} :
    F.PReach s [a] t ↔ ∀ i, F.T i (s i) a (t i) := by
  rw [pReach_cons]
  constructor
  · rintro ⟨m, h, hm⟩
    rw [pReach_nil] at hm; subst hm; exact h
  · intro h; exact ⟨t, h, pReach_refl t⟩

theorem isPlan_iff_pReach {π : List α} :
    F.IsPlan π ↔ ∃ s t : ∀ i, σ i, (∀ i, s i ∈ (F.factor i).start) ∧
      (∀ i, t i ∈ (F.factor i).accept) ∧ F.PReach s π t :=
  isPlan_iff_reach

/-- The language of all words over `K`. -/
def overLang (K : Set α) : Language α := {w | Over K w}

@[simp] theorem mem_overLang {K : Set α} {w : List α} : w ∈ overLang K ↔ Over K w := Iff.rfl

theorem over_append {K : Set α} {u v : List α} : Over K (u ++ v) ↔ Over K u ∧ Over K v := by
  simp [Over, or_imp, forall_and]

theorem over_cons {K : Set α} {a : α} {w : List α} : Over K (a :: w) ↔ a ∈ K ∧ Over K w := by
  simp [Over]

end PReach

/-! ## Restriction and substitution -/

section Restrict

variable (F : FTS ι α σ) (K : Set α)

/-- Drop all labels outside `K`: they lose all their transitions. -/
def restrict : FTS ι α σ where
  factor i :=
    { step := fun s a => {t | a ∈ K ∧ t ∈ (F.factor i).step s a}
      start := (F.factor i).start
      accept := (F.factor i).accept }

/-- Replace every label `a` of a sequence by some word of `W a`. -/
def subst (W : α → Language α) : List α → Language α
  | [] => 1
  | a :: π => W a * subst W π

variable {F K}

theorem reach_restrict {i : ι} {s t : σ i} {w : List α} (hw : Over K w) :
    (F.restrict K).Reach i s w t ↔ F.Reach i s w t := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    rw [over_cons] at hw
    simp only [reach_cons, ih hw.2]
    exact exists_congr fun m => and_congr_left fun _ => and_iff_right hw.1

theorem reach_of_reach_restrict {i : ι} {s t : σ i} {w : List α}
    (h : (F.restrict K).Reach i s w t) : F.Reach i s w t := by
  induction w generalizing s with
  | nil => simpa using h
  | cons a w ih =>
    obtain ⟨m, hm, hr⟩ := reach_cons.1 h
    exact reach_cons.2 ⟨m, hm.2, ih hr⟩

/-- A plan of `F` using only labels of `K` is a plan of the restricted task. -/
theorem IsPlan.restrict {π : List α} (h : F.IsPlan π) (hπ : Over K π) :
    (F.restrict K).IsPlan π := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 h
  exact isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => (reach_restrict hπ).2 (hr i)⟩

/-- Plans of the restricted task are plans of the original task. -/
theorem IsPlan.of_restrict {π : List α} (h : (F.restrict K).IsPlan π) : F.IsPlan π := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 h
  exact isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => reach_of_reach_restrict (hr i)⟩

@[simp] theorem subst_nil (W : α → Language α) : subst W [] = 1 := rfl

theorem mem_subst_cons {W : α → Language α} {a : α} {π w : List α} :
    w ∈ subst W (a :: π) ↔ ∃ u ∈ W a, ∃ v ∈ subst W π, u ++ v = w := Language.mem_mul

end Restrict

/-! ## The general (contextual) condition -/

section Drop

variable {F : FTS ι α σ} {K : Set α}

/-- `s` is reachable from an initial state using only labels in `K`. -/
def ReachableOver (F : FTS ι α σ) (K : Set α) (s : ∀ i, σ i) : Prop :=
  ∃ s₀ : ∀ i, σ i, (∀ i, s₀ i ∈ (F.factor i).start) ∧ ∃ w, Over K w ∧ F.PReach s₀ w s

/-- A goal state can be reached from `s`. -/
def CoReachable (F : FTS ι α σ) (s : ∀ i, σ i) : Prop :=
  ∃ g : ∀ i, σ i, (∀ i, g i ∈ (F.factor i).accept) ∧ ∃ w, F.PReach s w g

/-- **Dropping labels, general contextual condition.**
`W a` is the set of admissible replacements of label `a`.  Assume
* kept labels may stay: `[a] ∈ W a` for `a ∈ K`;
* replacements of dropped labels only use kept labels;
* every product transition `s →d m` of a dropped label `d`, where `s` is reachable from an
  initial state with `K`-labels and `m` can reach a goal, is replaced by some `w ∈ W d` that
  also leads from `s` to `m`.

Then every plan `π` of `F` has a replacement `π' ∈ subst W π` that is a plan of `F` using only
labels in `K`. -/
theorem exists_plan_over_of_cover (W : α → Language α) (hK : ∀ a ∈ K, [a] ∈ W a)
    (hW : ∀ d ∉ K, ∀ w ∈ W d, Over K w)
    (hcov : ∀ d ∉ K, ∀ s m : ∀ i, σ i, F.ReachableOver K s → F.CoReachable m →
      (∀ i, F.T i (s i) d (m i)) → ∃ w ∈ W d, F.PReach s w m)
    {π : List α} (hπ : F.IsPlan π) : ∃ π' ∈ subst W π, Over K π' ∧ F.IsPlan π' := by
  obtain ⟨s₀, g, hs₀, hg, hr⟩ := isPlan_iff_pReach.1 hπ
  -- invariant: the current state `s` is `K`-reachable, and `π` leads from `s` to the goal `g`
  suffices H : ∀ (π : List α) (s : ∀ i, σ i), F.ReachableOver K s → F.PReach s π g →
      ∃ π' ∈ subst W π, Over K π' ∧ F.PReach s π' g by
    obtain ⟨π', h1, h2, h3⟩ := H π s₀ ⟨s₀, hs₀, [], fun _ h => absurd h List.not_mem_nil,
      pReach_refl _⟩ hr
    exact ⟨π', h1, h2, isPlan_iff_pReach.2 ⟨s₀, g, hs₀, hg, h3⟩⟩
  intro π
  induction π with
  | nil => intro s _ h; exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, h⟩
  | cons a π ih =>
    intro s hs h
    obtain ⟨m, hsm, hmg⟩ := pReach_cons.1 h
    -- replace the first label
    obtain ⟨u, hu, huK, hur⟩ : ∃ u ∈ W a, Over K u ∧ F.PReach s u m := by
      by_cases ha : a ∈ K
      · exact ⟨[a], hK a ha, by simpa [Over] using ha, pReach_singleton.2 hsm⟩
      · obtain ⟨u, hu, hur⟩ := hcov a ha s m hs ⟨g, hg, π, hmg⟩ hsm
        exact ⟨u, hu, hW a ha u hu, hur⟩
    have hm : F.ReachableOver K m := by
      obtain ⟨s₀, hs₀, w, hw, hwr⟩ := hs
      exact ⟨s₀, hs₀, w ++ u, over_append.2 ⟨hw, huK⟩, pReach_append.2 ⟨s, hwr, hur⟩⟩
    obtain ⟨v, hv, hvK, hvr⟩ := ih m hm hmg
    exact ⟨u ++ v, mem_subst_cons.2 ⟨u, hu, v, hv, rfl⟩, over_append.2 ⟨huK, hvK⟩,
      pReach_append.2 ⟨m, hur, hvr⟩⟩

/-- Plan existence is preserved by dropping, under the contextual condition. -/
theorem exists_plan_restrict_iff_of_cover (W : α → Language α) (hK : ∀ a ∈ K, [a] ∈ W a)
    (hW : ∀ d ∉ K, ∀ w ∈ W d, Over K w)
    (hcov : ∀ d ∉ K, ∀ s m : ∀ i, σ i, F.ReachableOver K s → F.CoReachable m →
      (∀ i, F.T i (s i) d (m i)) → ∃ w ∈ W d, F.PReach s w m) :
    (∃ π, (F.restrict K).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π, h⟩; exact ⟨π, h.of_restrict⟩
  · rintro ⟨π, h⟩
    obtain ⟨π', -, hK', h'⟩ := exists_plan_over_of_cover W hK hW hcov h
    exact ⟨π', h'.restrict hK'⟩

/-- **Exact characterisation.**  Dropping all labels outside `K` is safe for every choice of
initial and goal states iff every product transition of a dropped label can be replaced by a
product run using only labels of `K` (equivalently: `K`-runs reach the same product states as
arbitrary runs). -/
theorem safe_drop_iff :
    (∀ S G : ∀ i, Set (σ i), ∀ π, (F.withInitGoal S G).IsPlan π →
        ∃ π', Over K π' ∧ (F.withInitGoal S G).IsPlan π') ↔
      ∀ d ∉ K, ∀ s t : ∀ i, σ i, (∀ i, F.T i (s i) d (t i)) → ∃ w, Over K w ∧ F.PReach s w t := by
  constructor
  · intro h d _ s t hst
    have hp : (F.withInitGoal (fun i => {s i}) (fun i => {t i})).IsPlan [d] :=
      isPlan_iff_reach.2 ⟨s, t, fun _ => rfl, fun _ => rfl,
        fun i => reach_cons.2 ⟨t i, hst i, reach_nil.2 rfl⟩⟩
    obtain ⟨w, hw, hplan⟩ := h _ _ _ hp
    obtain ⟨s', t', hs', ht', hr⟩ := isPlan_iff_reach.1 hplan
    have e1 : s' = s := funext hs'
    have e2 : t' = t := funext ht'
    subst e1 e2
    exact ⟨w, hw, hr⟩
  · intro h S G π hπ
    classical
    -- replacements: `[a]` for kept labels, all `K`-words for dropped ones
    let W : α → Language α := fun a => if a ∈ K then {[a]} else overLang K
    obtain ⟨π', -, hK', h'⟩ := exists_plan_over_of_cover (F := F.withInitGoal S G) (K := K) W
      (fun a ha => by show [a] ∈ (if a ∈ K then _ else _); rw [ite_eq_left ha]; rfl)
      (fun d hd w hw => by
        change w ∈ (if d ∈ K then _ else _) at hw; rw [ite_eq_right hd] at hw; exact mem_overLang.1 hw)
      (fun d hd s m _ _ hsm => by
        obtain ⟨w, hw, hr⟩ := h d hd s m hsm
        exact ⟨w, by show w ∈ (if d ∈ K then _ else _); rw [ite_eq_right hd]; exact mem_overLang.2 hw, hr⟩) hπ
    exact ⟨π', hK', h'⟩

/-! ## The factored condition: covering by synchronisable languages -/

/-- `W` covers the label `d`: every transition of `d` in any factor is simulated in that factor
by some word of `W`. -/
def Covers (F : FTS ι α σ) (W : Language α) (d : α) : Prop :=
  ∀ i (s t : σ i), F.T i s d t → ∃ w ∈ W, F.Reach i s w t

/-- **Dropping labels, factored condition.**  If every dropped label `d` is covered by a
synchronisable language `W d` of `K`-words, then every plan has a plan using only labels in `K`
(obtained by replacing each dropped `d` by a word of `W d`). -/
theorem exists_plan_over_of_sync_cover (W : α → Language α)
    (hW : ∀ d ∉ K, ∀ w ∈ W d, Over K w) (hsync : ∀ d ∉ K, F.Synchronisable (W d))
    (hcov : ∀ d ∉ K, F.Covers (W d) d) {π : List α} (hπ : F.IsPlan π) :
    ∃ π', Over K π' ∧ F.IsPlan π' := by
  classical
  let W' : α → Language α := fun a => if a ∈ K then {[a]} else W a
  obtain ⟨π', -, h⟩ := exists_plan_over_of_cover (F := F) (K := K) W'
    (fun a ha => by show [a] ∈ (if a ∈ K then _ else _); rw [ite_eq_left ha]; rfl)
    (fun d hd w hw => hW d hd w (by
      change w ∈ (if d ∈ K then _ else _) at hw; rwa [ite_eq_right hd] at hw))
    (fun d hd s m _ _ hsm => by
      obtain ⟨w, hw, hr⟩ := hsync d hd s m fun i => hcov d hd i _ _ (hsm i)
      exact ⟨w, by show w ∈ (if d ∈ K then _ else _); rw [ite_eq_right hd]; exact hw, hr⟩) hπ
  exact ⟨π', h⟩

theorem exists_plan_restrict_iff_of_sync_cover (W : α → Language α)
    (hW : ∀ d ∉ K, ∀ w ∈ W d, Over K w) (hsync : ∀ d ∉ K, F.Synchronisable (W d))
    (hcov : ∀ d ∉ K, F.Covers (W d) d) :
    (∃ π, (F.restrict K).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π, h⟩; exact ⟨π, h.of_restrict⟩
  · rintro ⟨π, h⟩
    obtain ⟨π', hK', h'⟩ := exists_plan_over_of_sync_cover W hW hsync hcov h
    exact ⟨π', h'.restrict hK'⟩

/-- A label dominated by a label `k` (every transition of `d`, in every factor, is also a
transition of `k`) is covered by `{[k]}`. -/
theorem cover_of_dominated {d k : α} (h : ∀ i (s t : σ i), F.T i s d t → F.T i s k t) :
    F.Covers {[k]} d :=
  fun i s t hst => ⟨[k], rfl, reach_cons.2 ⟨t, h i s t hst, reach_nil.2 rfl⟩⟩

/-- Dominated labels can be dropped. -/
theorem exists_plan_drop_dominated {d k : α} (hdk : d ≠ k)
    (h : ∀ i (s t : σ i), F.T i s d t → F.T i s k t) :
    (∃ π, (F.restrict {d}ᶜ).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  refine exists_plan_restrict_iff_of_sync_cover (fun _ => {[k]}) ?_ ?_ ?_
  · intro d' hd' w hw
    rw [show w = [k] from hw]
    simp only [Set.notMem_compl_iff, Set.mem_singleton_iff] at hd'
    subst hd'
    simpa [Over] using hdk.symm
  · exact fun _ _ => synchronisable_singleton _
  · intro d' hd'
    simp only [Set.notMem_compl_iff, Set.mem_singleton_iff] at hd'
    subst hd'
    exact cover_of_dominated h

end Drop

/-! ## Transform, then drop -/

section ExtendDrop

variable {F : FTS ι α σ} {L : β → Language α}

/-- After the transformation, an old label `d` with `[d] ∈ L b` is covered by the new label
`b`. -/
theorem cover_of_singleton_mem {d : α} {b : β} (h : [d] ∈ L b) :
    (F.extend L).Covers {[Sum.inr b]} (Sum.inl d) :=
  fun _ _ t hst => ⟨[Sum.inr b], rfl,
    reach_cons.2 ⟨t, ⟨[d], h, reach_cons.2 ⟨t, hst, reach_nil.2 rfl⟩⟩, reach_nil.2 rfl⟩⟩

/-- **Transform, then drop.**  Add the new labels of a synchronisable `L`, and drop a set `D`
of old labels each of which is a one-letter word of some new label.  Then the resulting task
has a plan iff the original one has. -/
theorem exists_plan_extend_drop_iff (hL : ∀ b, F.Synchronisable (L b)) (D : Set α)
    (hD : ∀ d ∈ D, ∃ b, [d] ∈ L b) :
    (∃ π, ((F.extend L).restrict {x | ∀ d ∈ D, x ≠ Sum.inl d}).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  rw [← exists_plan_extend_iff hL]
  classical
  choose c hc using hD
  refine exists_plan_restrict_iff_of_sync_cover
    (fun x => Sum.elim (fun d => if h : d ∈ D then ({[Sum.inr (c d h)]} : Language (α ⊕ β))
      else 1) (fun _ => 1) x) ?_ ?_ ?_
  · rintro (d | b) hx w hw
    · have hd' : d ∈ D := by
        by_contra hn; exact hx fun d' hd' h => hn (by cases h; exact hd')
      change w ∈ (if h : d ∈ D then _ else _) at hw
      rw [dite_eq_left hd'] at hw
      rw [show w = [Sum.inr (c d hd')] from hw]
      simp [Over]
    · simp at hx
  · rintro (d | b) hx
    · have hd' : d ∈ D := by
        by_contra hn; exact hx fun d' hd' h => hn (by cases h; exact hd')
      change F.extend L |>.Synchronisable (if h : d ∈ D then _ else _)
      rw [dite_eq_left hd']
      exact synchronisable_singleton _
    · simp at hx
  · rintro (d | b) hx
    · have hd' : d ∈ D := by
        by_contra hn; exact hx fun d' hd' h => hn (by cases h; exact hd')
      change (F.extend L).Covers (if h : d ∈ D then _ else _) _
      rw [dite_eq_left hd']
      exact cover_of_singleton_mem (hc d hd')
    · simp at hx

/-- **Transitive closure.**  If `l` is τ in all factors but `i`, then adding the transitive
closure `l⁺` and dropping `l` preserves plan existence. -/
theorem exists_plan_closure_drop_iff {i : ι} {l : α} (hl : ∀ j ≠ i, F.IsTau j l) :
    (∃ π, ((F.extend fun _ : Unit => ({[l]} : Language α) * ({[l]} : Language α)∗).restrict
        {x | x ≠ Sum.inl l}).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  have := exists_plan_extend_drop_iff (F := F)
    (L := fun _ : Unit => ({[l]} : Language α) * ({[l]} : Language α)∗)
    (fun _ => synchronisable_plus_of_tau hl) {l}
    (fun d hd => ⟨(), Language.mem_mul.2 ⟨[l], rfl, [], Language.nil_mem_kstar _, by
      rw [Set.mem_singleton_iff.1 hd]; rfl⟩⟩)
  simpa using this

/-- **Baking, then dropping all original labels.**  If `l` is τ in all factors but `i`, add
`l∗ l₂` for every label `l₂` and drop all original labels: plan existence is preserved. -/
theorem exists_plan_bake_drop_iff {i : ι} {l : α} (hl : ∀ j ≠ i, F.IsTau j l) :
    (∃ π, ((F.extend fun l₂ : α => ({[l]} : Language α)∗ * {[l₂]}).restrict
        (Set.range Sum.inr)).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  have := exists_plan_extend_drop_iff (F := F)
    (L := fun l₂ : α => ({[l]} : Language α)∗ * {[l₂]})
    (fun l₂ => synchronisable_bake hl l₂) Set.univ
    (fun d _ => ⟨d, Language.mem_mul.2 ⟨[], Language.nil_mem_kstar _, [d], rfl, rfl⟩⟩)
  convert this using 5
  ext x
  cases x <;> simp

end ExtendDrop

end FTS
