/-
# Further strategies: merging factors, horizon compression, invariants

1. **Merging factors.**  `F.merge g` groups the factors along `g : ι → κ`; the factor of a group
   is the synchronised product of its members.  It has the same plans as `F`
   (`isPlan_merge_iff`), and every language synchronisable in `F` stays synchronisable
   (`Synchronisable.merge`) – merging can only enlarge the class of admissible macros.
   A label relevant in several factors of one group becomes single-home in the merged task
   (`homeTau_merge`), so the trace constructions apply.  Main instance:
   `union_merge_correspondence` – the union `{ε, l, l', l l', l' l}` of two labels with
   *disjoint groups of relevant factors* (merge each group, add the union, drop `l`, `l'`).
2. **Horizon compression.**  If a plan of `F` splits into `k` segments of `L b`, then `b^k` is a
   plan of the transformed task (`isPlan_extend_replicate`); in general every transformed word
   that has a plan as expansion is a plan (`isPlan_extend_of_mem_expand`).  For SAT planning this
   reduces the horizon needed.
3. **Invariants.**  For fixed initial states, synchronisation is only needed on states
   satisfying an inductive invariant (`SynchronisableAt.of_invariant`, `reachBy_of_inductive`).
-/
import FtsSat.More

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {κ : Type*} {α : Type*} {β : Type*} {σ : ι → Type*}

/-! ## 1. Merging factors -/

section Merge

variable (F : FTS ι α σ) (g : ι → κ)

/-- Merge the factors along `g`: the factor of group `k` is the synchronised product of the
factors `i` with `g i = k`. -/
def merge : FTS κ α (fun k => ∀ i : {i // g i = k}, σ i.1) where
  factor k := NFA.sync fun i : {i // g i = k} => F.factor i.1

variable {F g}

theorem reach_merge {k : κ} {S T : ∀ i : {i // g i = k}, σ i.1} {w : List α} :
    (F.merge g).Reach k S w T ↔ ∀ i : {i // g i = k}, F.Reach i.1 (S i) w (T i) :=
  NFA.mem_sync_evalFrom_singleton

/-- Merged states → states of `F`. -/
def unmerge (S : ∀ k, ∀ i : {i // g i = k}, σ i.1) : ∀ i, σ i := fun i => S (g i) ⟨i, rfl⟩

theorem unmerge_apply (S : ∀ k, ∀ i : {i // g i = k}, σ i.1) {k : κ} (i : {i // g i = k}) :
    unmerge S i.1 = S k i := by
  rcases i with ⟨i, rfl⟩; rfl

/-- **Merging preserves plans.** -/
theorem isPlan_merge_iff {π : List α} : (F.merge g).IsPlan π ↔ F.IsPlan π := by
  rw [isPlan_iff_reach, isPlan_iff_reach]
  constructor
  · rintro ⟨S, T, hS, hT, hr⟩
    exact ⟨unmerge S, unmerge T, fun i => hS (g i) ⟨i, rfl⟩, fun i => hT (g i) ⟨i, rfl⟩,
      fun i => reach_merge.1 (hr (g i)) ⟨i, rfl⟩⟩
  · rintro ⟨s, t, hs, ht, hr⟩
    exact ⟨fun _ i => s i.1, fun _ i => t i.1, fun _ i => hs i.1, fun _ i => ht i.1,
      fun _ => reach_merge.2 fun i => hr i.1⟩

/-- **Merging preserves synchronisability.** -/
theorem Synchronisable.merge {L : Language α} (h : F.Synchronisable L) :
    (F.merge g).Synchronisable L := by
  intro S M hSM
  obtain ⟨w, hw, hr⟩ := h (unmerge S) (unmerge M) fun i => by
    obtain ⟨w, hw, hr⟩ := hSM (g i)
    exact ⟨w, hw, reach_merge.1 hr ⟨i, rfl⟩⟩
  refine ⟨w, hw, fun _ => reach_merge.2 fun i => ?_⟩
  have := hr i.1
  rwa [unmerge_apply, unmerge_apply] at this

/-- A label that is τ in all members of a group is τ in the merged factor. -/
theorem isTau_merge {k : κ} {a : α} (h : ∀ i, g i = k → F.IsTau i a) :
    (F.merge g).IsTau k a := by
  intro S T
  change (∀ i : {i // g i = k}, T i ∈ (F.factor i.1).step (S i) a) ↔ T = S
  constructor
  · intro hT; funext i; exact (h i.1 i.2 _ _).1 (hT i)
  · rintro rfl i; exact (h i.1 i.2 _ _).2 rfl

/-- A label all of whose relevant factors lie in the group `home a` is single-home in the merged
task. -/
theorem homeTau_merge [DecidableEq κ] {home : α → κ} {A : Set α}
    (h : ∀ a ∈ A, ∀ i, g i ≠ home a → F.IsTau i a) : (F.merge g).HomeTau home A :=
  fun a ha _ hk => isTau_merge fun i hi => h a ha i (hi ▸ hk)

/-- **Merge, transform, drop.**  Transformations of the merged task that are sound there give
plan correspondences with the original task. -/
theorem merge_correspondence {L : β → Language α} (hL : ∀ b, (F.merge g).Synchronisable (L b))
    (D : Set α) (hD : ∀ d ∈ D, ∃ b, [d] ∈ L b) :
    (∀ π', (((F.merge g).extend L).restrict (keepNot D)).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', (((F.merge g).extend L).restrict (keepNot D)).IsPlan π' ∧
      π ∈ expand L π') := by
  obtain ⟨h1, h2⟩ := extend_drop_correspondence hL D hD
  refine ⟨fun π' hp => ?_, fun π hp => h2 π (isPlan_merge_iff.2 hp)⟩
  obtain ⟨π, he, hpl⟩ := h1 π' hp
  exact ⟨π, he, isPlan_merge_iff.1 hpl⟩

/-- **Union of multi-factor labels.**  If the factors relevant for `l` lie in group `home l`, the
factors relevant for `l'` lie in group `home l'`, and the groups differ, then after merging the
groups the union `{ε, l, l', l l', l' l}` can be added and `l`, `l'` dropped. -/
theorem union_merge_correspondence [Fintype κ] [DecidableEq κ] {home : α → κ} {l l' : α}
    (h : ∀ a ∈ ({l, l'} : Set α), ∀ i, g i ≠ home a → F.IsTau i a) :
    let L : Unit → Language α := fun _ => unionLang home l l'
    (∀ π', (((F.merge g).extend L).restrict (keepNot {l, l'})).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', (((F.merge g).extend L).restrict (keepNot {l, l'})).IsPlan π' ∧
      π ∈ expand L π') :=
  merge_correspondence (fun _ => synchronisable_unionLang (homeTau_merge h)) {l, l'}
    fun d hd => ⟨(), by
      rcases hd with rfl | rfl
      · exact singleton_mem_traceLang (by simp) (Or.inr (Or.inl ⟨rfl, rfl⟩))
          fun _ _ => Or.inl rfl
      · exact singleton_mem_traceLang (by simp) (Or.inr (Or.inr ⟨rfl, rfl⟩))
          fun _ _ => Or.inl rfl⟩

end Merge

/-! ## 2. Horizon compression -/

section Horizon

variable {F : FTS ι α σ} {L : β → Language α}

theorem reach_extend_replicate {i : ι} {b : β} :
    ∀ (Ws : List (List α)), (∀ y ∈ Ws, y ∈ L b) → ∀ {s t : σ i},
      F.Reach i s Ws.flatten t → (F.extend L).Reach i s (List.replicate Ws.length (Sum.inr b)) t
  | [], _, s, t, h => by simpa using h
  | y :: Ws, hW, s, t, h => by
    rw [List.flatten_cons, reach_append] at h
    obtain ⟨m, h1, h2⟩ := h
    rw [List.length_cons, List.replicate_succ]
    exact reach_cons.2 ⟨m, ⟨y, hW y (by simp), h1⟩,
      reach_extend_replicate Ws (fun z hz => hW z (by simp [hz])) h2⟩

/-- **Horizon compression.**  A plan of `F` that splits into `k` words of `L b` yields the plan
`b^k` of the transformed task. -/
theorem isPlan_extend_replicate {b : β} {k : ℕ} {π : List α} (hπ : F.IsPlan π)
    (hk : π ∈ L b ^ k) : (F.extend L).IsPlan (List.replicate k (Sum.inr b)) := by
  obtain ⟨Ws, rfl, rfl, hW⟩ := Language.mem_pow.1 hk
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ
  exact isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => reach_extend_replicate Ws hW (hr i)⟩

end Horizon

/-! ## 3. Invariants -/

section Invariant

variable {F : FTS ι α σ} {L : β → Language α}

/-- Inductive invariants (true initially, preserved by every label) hold in all reachable
states. -/
theorem reachBy_of_inductive (Inv : (∀ i, σ i) → Prop)
    (hinit : ∀ s₀ : ∀ i, σ i, (∀ i, s₀ i ∈ (F.factor i).start) → Inv s₀)
    (hstep : ∀ (s t : ∀ i, σ i) (a : α), Inv s → (∀ i, F.T i (s i) a (t i)) → Inv t)
    {p : List α} {s : ∀ i, σ i} (hs : F.ReachBy p s) : Inv s := by
  obtain ⟨s₀, hs₀, hr⟩ := hs
  have key : ∀ (p : List α) (u v : ∀ i, σ i), Inv u → F.PReach u p v → Inv v := by
    intro p
    induction p with
    | nil => intro u v hu h; rw [pReach_nil.1 h]; exact hu
    | cons a p ih =>
      intro u v hu h
      obtain ⟨m, hm, hmv⟩ := pReach_cons.1 h
      exact ih m v (hstep u m a hu hm) hmv
  exact key p s₀ s (hinit s₀ hs₀) hr

/-- **Invariant-based synchronisation.**  For the given initial and goal states it suffices
that `L` is synchronisable on states satisfying an invariant that holds in all reachable
states. -/
theorem SynchronisableAt.of_invariant (Inv : (∀ i, σ i) → Prop)
    (hInv : ∀ p s, F.ReachBy p s → Inv s)
    (h : ∀ (b : β) (s m : ∀ i, σ i), Inv s → (∀ i, ∃ w ∈ L b, F.Reach i (s i) w (m i)) →
      ∃ w ∈ L b, F.PReach s w m) : F.SynchronisableAt L :=
  .of_reach fun b s m ⟨p, hs⟩ _ hm => h b s m (hInv p s hs) hm

end Invariant

end FTS
