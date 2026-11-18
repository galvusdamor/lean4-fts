/-
# Soundness of transformations for fixed initial and goal states

`FTS.sound_iff_synchronisable` characterises the languages that are sound for *every* choice of
initial and goal states.  Here we fix the initial and goal states of `F` and characterise
soundness of `F.extend L` exactly.

The global condition (`Synchronisable`) demands that whenever every factor can go from `s i`
to `m i` by some word of `L b`, one word of `L b` does it in all factors.  For fixed initial and
goal states this is too strong in three respects, all of which are relaxed by
`FTS.SynchronisableAt`:

1. only states `s` that are reachable from an initial state matter – and, more precisely, we may
   switch to any other state `s'` reachable by *the same* original prefix `p`;
2. only targets `m` from which the rest `v` of the transformed plan reaches a goal matter;
3. the common word `w ∈ L b` need not lead to `m` itself, only to some state `t` from which the
   same rest `v` still reaches a goal.

Main results

* `FTS.sound_iff_synchronisableAt` : **exact characterisation**: `F.Sound L` (for the initial
  and goal states of `F`) iff `F.SynchronisableAt L`.  No assumptions on `F` (nondeterministic
  factors, several initial states, arbitrary goal sets per factor).
* `FTS.SynchronisableAt.of_reach` : a simpler sufficient condition – synchronisability only for
  pairs `(s, m)` with `s` reachable from an initial state and `m` able to reach a goal in the
  transformed task – and `FTS.SynchronisableAt.of_synchronisable`.
* `FTS.synchronisableAt_iff_of_deterministic` : with a single initial state and deterministic
  factors, the prefix can be dropped: the condition only talks about reachable states `s`.
* `FTS.half_sound`, `FTS.half_not_synchronisable` : an example (two "flip" factors, the goal only
  constrains the first one) where `{[l₀], [l₁]}` is sound for the given initial/goal states,
  although it is not synchronisable, and not even synchronisable on reachable/co-reachable pairs
  (`FTS.half_not_reachSync`).
-/
import FtsSat.Drop

namespace FTS

open NFA

variable {ι : Type*} {α : Type*} {β : Type*} {γ : Type*} {σ : ι → Type*}

/-! ## Reachability by a given word, acceptance from a state -/

section Defs

/-- `s` is reached from some initial state by the word `p`. -/
def ReachBy (F : FTS ι α σ) (p : List α) (s : ∀ i, σ i) : Prop :=
  ∃ s₀ : ∀ i, σ i, (∀ i, s₀ i ∈ (F.factor i).start) ∧ F.PReach s₀ p s

/-- The word `v` leads from `s` to a goal state. -/
def AccFrom (F : FTS ι γ σ) (s : ∀ i, σ i) (v : List γ) : Prop :=
  ∃ g : ∀ i, σ i, (∀ i, g i ∈ (F.factor i).accept) ∧ F.PReach s v g

variable {F : FTS ι γ σ}

theorem accFrom_nil {s : ∀ i, σ i} : F.AccFrom s [] ↔ ∀ i, s i ∈ (F.factor i).accept := by
  simp only [AccFrom, pReach_nil]
  exact ⟨fun ⟨g, hg, h⟩ => h ▸ hg, fun h => ⟨s, h, rfl⟩⟩

theorem accFrom_cons {s : ∀ i, σ i} {x : γ} {v : List γ} :
    F.AccFrom s (x :: v) ↔ ∃ m, (∀ i, F.T i (s i) x (m i)) ∧ F.AccFrom m v := by
  simp only [AccFrom, pReach_cons]
  constructor
  · rintro ⟨g, hg, m, hm, hr⟩; exact ⟨m, hm, g, hg, hr⟩
  · rintro ⟨m, hm, g, hg, hr⟩; exact ⟨g, hg, m, hm, hr⟩

theorem isPlan_iff_accFrom {π : List γ} :
    F.IsPlan π ↔ ∃ s₀ : ∀ i, σ i, (∀ i, s₀ i ∈ (F.factor i).start) ∧ F.AccFrom s₀ π := by
  rw [isPlan_iff_pReach]
  constructor
  · rintro ⟨s, t, hs, ht, hr⟩; exact ⟨s, hs, t, ht, hr⟩
  · rintro ⟨s, hs, t, ht, hr⟩; exact ⟨s, t, hs, ht, hr⟩

theorem ReachBy.snoc {F : FTS ι α σ} {p w : List α} {s t : ∀ i, σ i} (h : F.ReachBy p s)
    (hw : F.PReach s w t) : F.ReachBy (p ++ w) t := by
  obtain ⟨s₀, hs₀, hr⟩ := h
  exact ⟨s₀, hs₀, pReach_append.2 ⟨s, hr, hw⟩⟩

end Defs

/-! ## The exact condition -/

section At

variable {F : FTS ι α σ} {L : β → Language α}

variable (F L) in
/-- **Synchronisability relative to the initial and goal states of `F`.**
Whenever `s` is reached from an initial state by the original word `p`, every factor can go from
`s i` to `m i` by some word of `L b`, and the transformed word `v` leads from `m` to a goal, then
some state `s'` reached by the same `p` has a common word `w ∈ L b` to a state `t` from which
`v` still leads to a goal. -/
def SynchronisableAt : Prop :=
  ∀ (b : β) (p : List α) (s m : ∀ i, σ i) (v : List (α ⊕ β)), F.ReachBy p s →
    (∀ i, ∃ w ∈ L b, F.Reach i (s i) w (m i)) → (F.extend L).AccFrom m v →
      ∃ s', F.ReachBy p s' ∧ ∃ w ∈ L b, ∃ t, F.PReach s' w t ∧ (F.extend L).AccFrom t v

theorem mem_expand_map_inl_append {p : List α} {b : β} {v : List (α ⊕ β)} {π : List α}
    (h : π ∈ expand L (p.map Sum.inl ++ Sum.inr b :: v)) :
    ∃ w ∈ L b, ∃ v' ∈ expand L v, π = p ++ w ++ v' := by
  induction p generalizing π with
  | nil =>
    obtain ⟨w, hw, v', hv', rfl⟩ := mem_expand_cons.1 h
    exact ⟨w, hw, v', hv', rfl⟩
  | cons a p ih =>
    obtain ⟨u, hu, r, hr, rfl⟩ := mem_expand_cons.1 h
    obtain ⟨w, hw, v', hv', rfl⟩ := ih hr
    rw [show u = [a] from hu]
    exact ⟨w, hw, v', hv', rfl⟩

theorem accFrom_extend_of_mem_expand {t : ∀ i, σ i} {v : List (α ⊕ β)} {v' : List α}
    (hv' : v' ∈ expand L v) (h : F.AccFrom t v') : (F.extend L).AccFrom t v := by
  obtain ⟨g, hg, hr⟩ := h
  exact ⟨g, hg, fun i => reach_extend_of_mem_expand hv' (hr i)⟩

/-- Sufficiency, in the strong form needed for the induction. -/
theorem exists_expand_of_synchronisableAt (h : F.SynchronisableAt L) :
    ∀ (v : List (α ⊕ β)) (p : List α) (s : ∀ i, σ i), F.ReachBy p s →
      (F.extend L).AccFrom s v → ∃ v' ∈ expand L v, F.IsPlan (p ++ v')
  | [], p, s, hs, hv => by
    refine ⟨[], (Language.mem_one _).2 rfl, ?_⟩
    obtain ⟨s₀, hs₀, hr⟩ := hs
    exact isPlan_iff_pReach.2 ⟨s₀, s, hs₀, accFrom_nil.1 hv, by simpa using hr⟩
  | Sum.inl a :: v, p, s, hs, hv => by
    obtain ⟨m, hm, hmv⟩ := accFrom_cons.1 hv
    obtain ⟨v', hv', hp⟩ := exists_expand_of_synchronisableAt h v (p ++ [a]) m
      (hs.snoc (pReach_singleton.2 hm)) hmv
    exact ⟨a :: v', mem_expand_cons.2 ⟨[a], rfl, v', hv', rfl⟩, by simpa using hp⟩
  | Sum.inr b :: v, p, s, hs, hv => by
    obtain ⟨m, hm, hmv⟩ := accFrom_cons.1 hv
    obtain ⟨s', hs', w, hw, t, hwt, htv⟩ := h b p s m v hs hm hmv
    obtain ⟨v', hv', hp⟩ := exists_expand_of_synchronisableAt h v (p ++ w) t (hs'.snoc hwt) htv
    exact ⟨w ++ v', mem_expand_cons.2 ⟨w, hw, v', hv', rfl⟩, by simpa using hp⟩

/-- **Exact characterisation for fixed initial and goal states.** -/
theorem sound_iff_synchronisableAt : F.Sound L ↔ F.SynchronisableAt L := by
  constructor
  · intro hS b p s m v hs hm hmv
    obtain ⟨s₀, hs₀, hp⟩ := hs
    -- the transformed plan `p · b · v`
    have hplan : (F.extend L).IsPlan (p.map Sum.inl ++ Sum.inr b :: v) := by
      refine isPlan_iff_accFrom.2 ⟨s₀, hs₀, ?_⟩
      obtain ⟨g, hg, hr⟩ := hmv
      refine ⟨g, hg, pReach_append.2 ⟨s, fun i => ?_, pReach_cons.2 ⟨m, hm, hr⟩⟩⟩
      exact reach_extend_of_mem_expand (mem_expand_map_inl p) (hp i)
    obtain ⟨π, hπ, hπp⟩ := hS _ hplan
    obtain ⟨w, hw, v', hv', rfl⟩ := mem_expand_map_inl_append hπ
    obtain ⟨s₀', g, hs₀', hg, hr⟩ := isPlan_iff_pReach.1 hπp
    obtain ⟨t, hr', htg⟩ := pReach_append.1 hr
    obtain ⟨s', hs'p, hs't⟩ := pReach_append.1 hr'
    exact ⟨s', ⟨s₀', hs₀', hs'p⟩, w, hw, t, hs't,
      accFrom_extend_of_mem_expand hv' ⟨g, hg, htg⟩⟩
  · intro h π' hπ'
    obtain ⟨s₀, hs₀, hv⟩ := isPlan_iff_accFrom.1 hπ'
    exact exists_expand_of_synchronisableAt h π' [] s₀ ⟨s₀, hs₀, pReach_refl _⟩ hv

/-- Plan existence is preserved by every transformation satisfying the exact condition. -/
theorem exists_plan_extend_iff_of_synchronisableAt (h : F.SynchronisableAt L) :
    (∃ π', (F.extend L).IsPlan π') ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π', hπ'⟩
    obtain ⟨π, -, hπ⟩ := sound_iff_synchronisableAt.2 h π' hπ'
    exact ⟨π, hπ⟩
  · rintro ⟨π, hπ⟩
    exact ⟨_, hπ.extend⟩

/-! ## Simpler sufficient conditions -/

/-- `L` is synchronisable on all pairs `(s, m)` with `s` reachable from an initial state and `m`
able to reach a goal in the transformed task. -/
def ReachSync (F : FTS ι α σ) (L : β → Language α) : Prop :=
  ∀ (b : β) (s m : ∀ i, σ i), (∃ p, F.ReachBy p s) → (∃ v, (F.extend L).AccFrom m v) →
    (∀ i, ∃ w ∈ L b, F.Reach i (s i) w (m i)) → ∃ w ∈ L b, F.PReach s w m

theorem SynchronisableAt.of_reach (h : ReachSync F L) : F.SynchronisableAt L := by
  intro b p s m v hs hm hmv
  obtain ⟨w, hw, hr⟩ := h b s m ⟨p, hs⟩ ⟨v, hmv⟩ hm
  exact ⟨s, hs, w, hw, m, hr, hmv⟩

theorem ReachSync.of_synchronisable (h : ∀ b, F.Synchronisable (L b)) : ReachSync F L :=
  fun b s m _ _ hm => h b s m hm

theorem SynchronisableAt.of_synchronisable (h : ∀ b, F.Synchronisable (L b)) :
    F.SynchronisableAt L :=
  .of_reach (.of_synchronisable h)

/-! ## Single initial state, deterministic factors -/

/-- All factors are deterministic. -/
def Deterministic (F : FTS ι α σ) : Prop :=
  ∀ i (s t t' : σ i) (a : α), F.T i s a t → F.T i s a t' → t = t'

theorem Deterministic.reach_eq {F : FTS ι α σ} (hF : F.Deterministic) {i : ι} {w : List α} :
    ∀ {s t t' : σ i}, F.Reach i s w t → F.Reach i s w t' → t = t' := by
  induction w with
  | nil => intro s t t' h h'; rw [reach_nil] at h h'; rw [h, h']
  | cons a w ih =>
    intro s t t' h h'
    obtain ⟨m, hm, hr⟩ := reach_cons.1 h
    obtain ⟨m', hm', hr'⟩ := reach_cons.1 h'
    rw [hF i s m m' a hm hm'] at hr
    exact ih hr hr'

theorem ReachBy.eq_of_deterministic {F : FTS ι α σ} (hF : F.Deterministic)
    (hI : ∀ i, (F.factor i).start.Subsingleton) {p : List α} {s s' : ∀ i, σ i}
    (h : F.ReachBy p s) (h' : F.ReachBy p s') : s = s' := by
  obtain ⟨s₀, hs₀, hr⟩ := h
  obtain ⟨s₀', hs₀', hr'⟩ := h'
  funext i
  have : s₀ i = s₀' i := hI i (hs₀ i) (hs₀' i)
  exact hF.reach_eq (hr i) (this ▸ hr' i)

/-- **Single initial state, deterministic factors.**  Then the exact condition is about
reachable states only: for every reachable `s`, every `m` that every factor can reach by a word
of `L b`, and every transformed suffix `v` leading from `m` to a goal, a single word `w ∈ L b`
leads from `s` to a state from which `v` still leads to a goal. -/
theorem synchronisableAt_iff_of_deterministic (hF : F.Deterministic)
    (hI : ∀ i, (F.factor i).start.Subsingleton) :
    F.SynchronisableAt L ↔ ∀ (b : β) (s m : ∀ i, σ i) (v : List (α ⊕ β)),
      (∃ p, F.ReachBy p s) → (∀ i, ∃ w ∈ L b, F.Reach i (s i) w (m i)) →
        (F.extend L).AccFrom m v →
          ∃ w ∈ L b, ∃ t, F.PReach s w t ∧ (F.extend L).AccFrom t v := by
  constructor
  · rintro h b s m v ⟨p, hs⟩ hm hmv
    obtain ⟨s', hs', hrest⟩ := h b p s m v hs hm hmv
    rw [hs.eq_of_deterministic hF hI hs']
    exact hrest
  · intro h b p s m v hs hm hmv
    exact ⟨s, hs, h b s m v ⟨p, hs⟩ hm hmv⟩

end At

/-! ## Example: sound for the given initial/goal states, but not synchronisable -/

section Example

/-- `flipFTS` (label `i` flips factor `i` only) with initial state `(false, false)`; the goal
only requires factor `false` to be `true`, factor `true` is unconstrained. -/
def halfFTS : FTS Bool Bool (fun _ => Bool) :=
  flipFTS.withInitGoal (fun _ => {false}) (fun i => if i then Set.univ else {true})

/-- The macro `{[false], [true]}`: flip exactly one of the two factors. -/
def halfL : Unit → Language Bool := fun _ => {[false], [true]}

theorem halfFTS_T {i a s t : Bool} : halfFTS.T i s a t ↔ t = (if a = i then !s else s) := by
  simp only [halfFTS, withInitGoal, flipFTS, FTS.T]
  split_ifs <;> rfl

theorem halfFTS_reach_single {i a s t : Bool} :
    halfFTS.Reach i s [a] t ↔ t = (if a = i then !s else s) := by
  rw [reach_cons]
  constructor
  · rintro ⟨m, hm, hr⟩; rw [reach_nil] at hr; subst hr; exact halfFTS_T.1 hm
  · intro h; exact ⟨t, halfFTS_T.2 h, reach_nil.2 rfl⟩

/-- In the transformed task, factor `true` can follow every word. -/
theorem half_reach_true_total : ∀ (v : List (Bool ⊕ Unit)) (x : Bool),
    ∃ y, (halfFTS.extend halfL).Reach true x v y
  | [], x => ⟨x, reach_nil.2 rfl⟩
  | Sum.inl a :: v, x => by
    obtain ⟨y, hy⟩ := half_reach_true_total v (if a = true then !x else x)
    exact ⟨y, reach_cons.2 ⟨_, halfFTS_T.2 rfl, hy⟩⟩
  | Sum.inr () :: v, x => by
    obtain ⟨y, hy⟩ := half_reach_true_total v x
    refine ⟨y, reach_cons.2 ⟨x, ⟨[false], Or.inl rfl, halfFTS_reach_single.2 (by simp)⟩, hy⟩⟩

theorem half_synchronisableAt : halfFTS.SynchronisableAt halfL := by
  intro b p s m v hs _ hmv
  obtain ⟨g, hg, hr⟩ := hmv
  -- flip factor `false` iff the transformed run did so
  let a : Bool := (m false == s false)
  have ha : m false = (if a = false then !s false else s false) := by
    cases h1 : m false <;> cases h2 : s false <;> simp [a, h1, h2]
  let t : Bool → Bool := fun i => if i then (if a = true then !s true else s true) else m false
  refine ⟨s, hs, [a], by cases a; exacts [Or.inl rfl, Or.inr rfl], t, fun i => ?_, ?_⟩
  · cases i
    · exact halfFTS_reach_single.2 ha
    · exact halfFTS_reach_single.2 rfl
  · obtain ⟨y, hy⟩ := half_reach_true_total v (t true)
    refine ⟨fun i => if i then y else g false, fun i => ?_, fun i => ?_⟩
    · cases i
      · exact hg false
      · simp [extend, halfFTS, withInitGoal]
    · cases i
      · exact hr false
      · exact hy

/-- **The transformation is sound for the given initial and goal states** … -/
theorem half_sound : halfFTS.Sound halfL :=
  sound_iff_synchronisableAt.2 half_synchronisableAt

/-- … although the language is not synchronisable: every factor can flip, but no single word
flips both. -/
theorem half_not_synchronisable : ¬ halfFTS.Synchronisable (halfL ()) := by
  intro h
  obtain ⟨w, hw, hr⟩ := h (fun _ => false) (fun _ => true) fun i =>
    ⟨[i], by cases i; exacts [Or.inl rfl, Or.inr rfl], halfFTS_reach_single.2 (by simp)⟩
  rcases hw with rfl | rfl
  · have := halfFTS_reach_single.1 (hr true); simp at this
  · have := halfFTS_reach_single.1 (hr false); simp at this

/-- … and not even synchronisable on reachable/co-reachable pairs: the simpler sufficient
condition `ReachSync` fails, so the exact condition is strictly more permissive. -/
theorem half_not_reachSync : ¬ ReachSync halfFTS halfL := by
  intro h
  obtain ⟨w, hw, hr⟩ := h () (fun _ => false) (fun _ => true)
    ⟨[], fun _ => false, fun _ => rfl, pReach_refl _⟩
    ⟨[], (accFrom_nil.2 fun i => by cases i <;> simp [extend, halfFTS, withInitGoal])⟩
    fun i => ⟨[i], by cases i; exacts [Or.inl rfl, Or.inr rfl],
      halfFTS_reach_single.2 (by simp)⟩
  rcases hw with rfl | rfl
  · have := halfFTS_reach_single.1 (hr true); simp at this
  · have := halfFTS_reach_single.1 (hr false); simp at this

end Example

end FTS
