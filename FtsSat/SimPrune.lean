/-
# Pruning modulo factor simulations

A *sub-FTS* `G` of `F` has the same states, initial and goal states, and a subset of the
transitions.  If a family of goal-respecting simulation preorders `le` (one per factor) is a
simulation of `G`, and every transition of `F` is *covered* in `G` up to `le` -- by a word
`u a` of `G` that is the same for all factors -- then every plan of `F` gives a plan of `G`
(`exists_plan_sub_of_sim`).

* `sim_sub_of_cover`: a simulation of `F` is a simulation of `G` if every `F`-transition is
  covered by a `G`-transition with the same label (so `le` may be computed on `F`).
* **Transition pruning** (`prune_transitions_isPlan_iff`): remove transitions `(s,a,t)` that are
  dominated by a kept transition `(s,a,t')` with `t ≤ t'`.  The set of plans is unchanged.
* **Label dominance modulo simulation** (`dominance_correspondence`): drop labels `d` such that
  in every factor every `d`-transition `(s,d,t)` is matched by `(s,k,t')`, `t ≤ t'`, for a kept
  label `k = dom d`.  Every plan of `F` maps to a plan of the result by renaming `d ↦ dom d`.
  Both can be combined (`prune_dominance_correspondence`).
* `isSim_coarsest`: the per-factor goal-respecting simulation preorder used in the
  implementation (the greatest relation closed under the simulation condition for all labels)
  is a simulation in the sense of `IsSim`.
-/
import FtsSat.OpenQuestions

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {σ : ι → Type*}

section Sub

/-- `G` is a sub-FTS of `F`. -/
structure SubFTS (G F : FTS ι α σ) : Prop where
  step : ∀ i s a t, G.T i s a t → F.T i s a t
  start : ∀ i, (G.factor i).start = (F.factor i).start
  accept : ∀ i, (G.factor i).accept = (F.factor i).accept

variable {G F : FTS ι α σ} {le : ∀ i, σ i → σ i → Prop}

theorem flatten_map_single {β : Type*} (f : α → β) :
    ∀ π : List α, (π.map fun a => [f a]).flatten = π.map f
  | [] => rfl
  | a :: π => by simp [flatten_map_single f π]

theorem SubFTS.reach (h : SubFTS G F) {i : ι} :
    ∀ {w : List α} {s t : σ i}, G.Reach i s w t → F.Reach i s w t
  | [], s, t, hr => hr
  | a :: w, s, t, hr => by
    obtain ⟨m, hm, hmt⟩ := reach_cons.1 hr
    exact reach_cons.2 ⟨m, h.step i s a m hm, h.reach hmt⟩

theorem SubFTS.isPlan (h : SubFTS G F) {π : List α} (hπ : G.IsPlan π) : F.IsPlan π := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ
  exact isPlan_iff_reach.2 ⟨s, t, fun i => h.start i ▸ hs i, fun i => h.accept i ▸ ht i,
    fun i => h.reach (hr i)⟩

/-- **Plans survive pruning modulo simulation.** -/
theorem exists_plan_sub_of_sim (hsub : SubFTS G F) (hsim : G.IsSim Set.univ le)
    (u : α → List α)
    (hcov : ∀ a i (s t : σ i), F.T i s a t → ∃ t', G.Reach i s (u a) t' ∧ le i t t')
    {π : List α} (hπ : F.IsPlan π) : G.IsPlan (π.map u).flatten := by
  have key : ∀ (π : List α) (s s' t : ∀ i, σ i), (∀ i, le i (s i) (s' i)) → F.PReach s π t →
      ∃ t', G.PReach s' (π.map u).flatten t' ∧ ∀ i, le i (t i) (t' i) := by
    intro π
    induction π with
    | nil =>
      intro s s' t hle hr
      rw [pReach_nil] at hr; subst hr
      exact ⟨s', pReach_refl _, hle⟩
    | cons a π ih =>
      intro s s' t hle hr
      obtain ⟨m, hm, hmt⟩ := pReach_cons.1 hr
      have hm' : ∀ i, ∃ m', G.Reach i (s' i) (u a) m' ∧ le i (m i) m' := by
        intro i
        obtain ⟨x, hx, hlex⟩ := hcov a i _ _ (hm i)
        obtain ⟨y, hy, hley⟩ := hsim.reach (fun _ _ => Set.mem_univ _) (hle i) hx
        exact ⟨y, hy, hsim.trans i _ _ _ hlex hley⟩
      choose m' hm' hle' using hm'
      obtain ⟨t', hr', hle''⟩ := ih m m' t hle' hmt
      exact ⟨t', by simpa using pReach_append.2 ⟨m', hm', hr'⟩, hle''⟩
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_pReach.1 hπ
  obtain ⟨t', hr', hle⟩ := key π s s t (fun i => hsim.refl i _) hr
  exact isPlan_iff_pReach.2 ⟨s, t', fun i => hsub.start i ▸ hs i,
    fun i => hsim.goal i _ _ (hle i) (hsub.accept i ▸ ht i), hr'⟩

/-- A simulation of `F` is a simulation of `G` if every `F`-transition is covered by a
`G`-transition with the same label. -/
theorem sim_sub_of_cover (hsub : SubFTS G F) (hsim : F.IsSim Set.univ le)
    (hcov : ∀ a i (s t : σ i), F.T i s a t → ∃ t', G.T i s a t' ∧ le i t t') :
    G.IsSim Set.univ le where
  refl := hsim.refl
  trans := hsim.trans
  sim a _ i s s' t hle h := by
    obtain ⟨t₁, h₁, hle₁⟩ := hsim.sim a (Set.mem_univ _) i s s' t hle (hsub.step i s a t h)
    obtain ⟨t₂, h₂, hle₂⟩ := hcov a i s' t₁ h₁
    exact ⟨t₂, h₂, hsim.trans i _ _ _ hle₁ hle₂⟩
  goal i s s' hle h := hsub.accept i ▸ hsim.goal i s s' hle (hsub.accept i ▸ h)

end Sub

/-! ## Transition pruning and label dominance -/

section Prune

variable (F : FTS ι α σ)

/-- Keep only the transitions satisfying `Keep`. -/
def prune (Keep : ∀ i, σ i → α → σ i → Prop) : FTS ι α σ where
  factor i :=
    { step := fun s a => {t | t ∈ (F.factor i).step s a ∧ Keep i s a t}
      start := (F.factor i).start
      accept := (F.factor i).accept }

variable {F} {le : ∀ i, σ i → σ i → Prop} {Keep : ∀ i, σ i → α → σ i → Prop}

theorem subFTS_prune : SubFTS (F.prune Keep) F :=
  ⟨fun _ _ _ _ h => h.1, fun _ => rfl, fun _ => rfl⟩

theorem reach_prune_singleton {i : ι} {s t : σ i} {a : α} :
    (F.prune Keep).T i s a t ↔ F.T i s a t ∧ Keep i s a t := Iff.rfl

/-- **Transition pruning modulo simulation.**  If every transition is dominated (up to the
simulation `le` of `F`) by a kept transition with the same source and label, the pruned FTS has
exactly the same plans. -/
theorem prune_transitions_isPlan_iff (hsim : F.IsSim Set.univ le)
    (hcov : ∀ a i (s t : σ i), F.T i s a t → ∃ t', F.T i s a t' ∧ Keep i s a t' ∧ le i t t')
    {π : List α} : (F.prune Keep).IsPlan π ↔ F.IsPlan π := by
  refine ⟨subFTS_prune.isPlan, fun hπ => ?_⟩
  have hcov' : ∀ a i (s t : σ i), F.T i s a t → ∃ t', (F.prune Keep).T i s a t' ∧ le i t t' :=
    fun a i s t h => let ⟨t', h1, h2, h3⟩ := hcov a i s t h; ⟨t', ⟨h1, h2⟩, h3⟩
  have hG := sim_sub_of_cover subFTS_prune hsim hcov'
  have := exists_plan_sub_of_sim subFTS_prune hG (fun a => [a])
    (fun a i s t h => let ⟨t', h1, h2⟩ := hcov' a i s t h; ⟨t', reach_singleton.2 h1, h2⟩) hπ
  rwa [flatten_map_single (fun a => a), List.map_id'] at this

/-- **Pruning and label dominance modulo simulation.**  Transitions not satisfying `Keep` are
removed; this includes all transitions of dropped labels.  Every transition `(s,a,t)` of `F` must
be covered by a kept transition `(s, dom a, t')` with `t ≤ t'`, where `dom a = a` for kept labels.
Then every plan `π` of `F` yields the plan `π.map dom` of the pruned FTS (same length). -/
theorem prune_dominance_correspondence (hsim : F.IsSim Set.univ le) (dom : α → α)
    (hcov : ∀ a i (s t : σ i), F.T i s a t →
      ∃ t', F.T i s (dom a) t' ∧ Keep i s (dom a) t' ∧ le i t t')
    (hcov_self : ∀ a i (s t : σ i), F.T i s a t → Keep i s a t → dom a = a)
    {π : List α} (hπ : F.IsPlan π) : (F.prune Keep).IsPlan (π.map dom) := by
  -- `le` is a simulation of the pruned FTS: kept transitions are matched in `F` and then
  -- covered again by kept transitions.
  have hG : (F.prune Keep).IsSim Set.univ le := {
    refl := hsim.refl
    trans := hsim.trans
    sim := fun a _ i s s' t hle h => by
      obtain ⟨t₁, h₁, hle₁⟩ := hsim.sim a (Set.mem_univ _) i s s' t hle h.1
      obtain ⟨t₂, h₂, hk₂, hle₂⟩ := hcov a i s' t₁ h₁
      -- `a` itself is kept somewhere, so `dom a = a`
      have e : dom a = a := hcov_self a i s t h.1 h.2
      exact ⟨t₂, ⟨e ▸ h₂, e ▸ hk₂⟩, hsim.trans i _ _ _ hle₁ hle₂⟩
    goal := fun i s s' hle h => hsim.goal i s s' hle h }
  have := exists_plan_sub_of_sim subFTS_prune hG (fun a => [dom a])
    (fun a i s t h => let ⟨t', h1, h2, h3⟩ := hcov a i s t h;
      ⟨t', reach_singleton.2 ⟨h1, h2⟩, h3⟩) hπ
  rwa [flatten_map_single dom] at this

/-- Plan existence is unchanged by pruning and dominance. -/
theorem prune_dominance_exists_iff (hsim : F.IsSim Set.univ le) (dom : α → α)
    (hcov : ∀ a i (s t : σ i), F.T i s a t →
      ∃ t', F.T i s (dom a) t' ∧ Keep i s (dom a) t' ∧ le i t t')
    (hcov_self : ∀ a i (s t : σ i), F.T i s a t → Keep i s a t → dom a = a) :
    (∃ π, (F.prune Keep).IsPlan π) ↔ ∃ π, F.IsPlan π :=
  ⟨fun ⟨π, h⟩ => ⟨π, subFTS_prune.isPlan h⟩,
   fun ⟨_, h⟩ => ⟨_, prune_dominance_correspondence hsim dom hcov hcov_self h⟩⟩

end Prune

/-! ## The coarsest per-factor simulation -/

section Coarsest

variable {F : FTS ι α σ}

/-- A relation closed under the simulation condition for all labels and respecting goals; the
implementation computes the greatest such relation by fixpoint refinement and takes its
reflexive-transitive closure (which is again closed, `isSim_of_closed`). -/
def SimClosed (F : FTS ι α σ) (R : ∀ i, σ i → σ i → Prop) : Prop :=
  ∀ i s s', R i s s' → (s ∈ (F.factor i).accept → s' ∈ (F.factor i).accept) ∧
    ∀ a t, F.T i s a t → ∃ t', F.T i s' a t' ∧ R i t t'

/-- The reflexive-transitive closure of a simulation-closed relation is a goal-respecting
simulation preorder. -/
theorem isSim_of_closed {R : ∀ i, σ i → σ i → Prop} (h : F.SimClosed R) :
    F.IsSim Set.univ (fun i => Relation.ReflTransGen (R i)) where
  refl _ _ := Relation.ReflTransGen.refl
  trans _ _ _ _ h1 h2 := h1.trans h2
  sim a _ i s s' t hle hst := by
    induction hle generalizing t with
    | refl => exact ⟨t, hst, Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      obtain ⟨t₁, h₁, hle₁⟩ := ih t hst
      obtain ⟨-, hsim⟩ := h i _ _ hbc
      obtain ⟨t₂, h₂, hR⟩ := hsim a t₁ h₁
      exact ⟨t₂, h₂, hle₁.tail hR⟩
  goal i s s' hle hs := by
    induction hle with
    | refl => exact hs
    | tail _ hbc ih => exact (h i _ _ hbc).1 ih

end Coarsest

end FTS
