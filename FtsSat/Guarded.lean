/-
# Guarded macros

A *guarded macro* adds a new label `b` whose transitions in factor `i` are given by an arbitrary
relation `E b i` (typically a *subset* of the transitions of a language `L b` in that factor).
The result is again an FTS: every factor is still an NFA, the guard is *factored* (one relation
per factor), and no global condition on product states is needed.  Ordinary macros (`extend`)
and per-factor macros (`extendF`) are the special cases `E b i = R_i(L b)` and
`E b i = R_i(Lf b i)`.

* `SyncE`, `soundE_iff`: exact characterisation of soundness (for all initial/goal states).
* `extendE_drop_correspondence`: transform, then drop, with letter covers.

Instances, mirroring the transformations of the FD code base (`fd-fts-sat`,
branch `transformation-speedup`):

* **Elastic closures** (`label_closure(multi_factor=true)`):
  - `syncE_elastic` (case 2): in every factor only pairs connected by an `l`-path through a
    state with an `l`-self-loop.  Sound for every label and every FTS (finitely many factors).
  - `syncE_oneRigid` (case 3, and case 1): the full closure in one factor `g`, the original
    transitions elsewhere, provided these are *stretchable* (realised by `lᵏ` for every
    `k ≥ 1`: e.g. they touch an `l`-self-loop, or `l` is idempotent there).
  - Both generalise the idempotent closure (`isIdem_stretchable`) and are strictly stronger
    than ordinary macros: `not_synchronisable_lplus_rigidEx`, `not_synchronisable_lplus_elasticEx`.
* **Guarded union** (`label_union()`, default): `syncE_guardedUnion`,
  `guardedUnion_correspondence`; generalises the multi-label union (`guardedUnion_of_homeTau`)
  strictly (`not_synchronisable_nodup_unionEx`).
* **Goal relaxation** (`relaxGoal`, `exists_isPlan_of_relaxGoal`, `exists_plan_relaxGoal_iff`):
  goal states may be replaced by states from which a goal is reachable by local labels.
* **Selective τ-baking** (`tau_baking()`, `selective_bake_correspondence`): local words of a
  factor are baked only into the labels that are not τ there; local labels are dropped; the goal
  is relaxed.  Completeness uses a lag invariant (`sel_key`): the transformed run lags behind
  the original one by a local word in every factor.
-/
import FtsSat.PerFactor

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {β : Type*} {σ : ι → Type*}

/-! ## Guarded macros -/

section Guarded

variable (F : FTS ι α σ) (E : β → ∀ i, σ i → σ i → Prop)

/-- Guarded transformation: in factor `i`, the new label `b` has the transitions `E b i`. -/
def extendE : FTS ι (α ⊕ β) σ where
  factor i :=
    { step := fun s x => Sum.elim (fun a => (F.factor i).step s a) (fun b => {t | E b i s t}) x
      start := (F.factor i).start
      accept := (F.factor i).accept }

/-- Back-inference for guarded macros: every combination of guarded transitions (one per factor)
is realised by a single word of `L b` in all factors simultaneously. -/
def SyncE (L : β → Language α) : Prop :=
  ∀ b (s m : ∀ i, σ i), (∀ i, E b i (s i) (m i)) → ∃ w ∈ L b, F.PReach s w m

variable {F E} {L : β → Language α}

/-- Per-factor (and hence ordinary) macros are guarded macros. -/
theorem extendF_eq_extendE (Lf : β → ι → Language α) :
    F.extendF Lf = F.extendE (fun b i s t => ∃ w ∈ Lf b i, F.Reach i s w t) := rfl

theorem syncF_iff_syncE (Lf : β → ι → Language α) :
    F.SyncF Lf L ↔ F.SyncE (fun b i s t => ∃ w ∈ Lf b i, F.Reach i s w t) L := Iff.rfl

theorem synchronisable_iff_syncE {M : Language α} :
    F.Synchronisable M ↔
      F.SyncE (fun (_ : Unit) i s t => ∃ w ∈ M, F.Reach i s w t) (fun _ => M) :=
  ⟨fun h _ s m hm => h s m hm, fun h s m hm => h () s m hm⟩

/-- Smaller guards stay sound. -/
theorem SyncE.mono {E' : β → ∀ i, σ i → σ i → Prop} (h : F.SyncE E L)
    (hE : ∀ b i s t, E' b i s t → E b i s t) : F.SyncE E' L :=
  fun b s m hm => h b s m fun i => hE b i _ _ (hm i)

theorem exists_reach_of_reach_extendE (h : F.SyncE E L) :
    ∀ (π' : List (α ⊕ β)) (s t : ∀ i, σ i), (∀ i, (F.extendE E).Reach i (s i) π' (t i)) →
      ∃ π ∈ expand L π', F.PReach s π t
  | [], s, t, h' => ⟨[], (Language.mem_one _).2 rfl, h'⟩
  | x :: π', s, t, h' => by
    choose m hm hmt using fun i => reach_cons.1 (h' i)
    obtain ⟨π, hπ, hr⟩ := exists_reach_of_reach_extendE h π' m t hmt
    cases x with
    | inl a =>
      exact ⟨a :: π, mem_expand_cons.2 ⟨[a], rfl, π, hπ, rfl⟩,
        pReach_cons.2 ⟨m, hm, hr⟩⟩
    | inr b =>
      obtain ⟨w, hw, hwr⟩ := h b s m hm
      exact ⟨w ++ π, mem_expand_cons.2 ⟨w, hw, π, hπ, rfl⟩, pReach_append.2 ⟨m, hwr, hr⟩⟩

/-- **Soundness of guarded macros.** -/
theorem soundE (h : F.SyncE E L) {π' : List (α ⊕ β)} (hπ' : (F.extendE E).IsPlan π') :
    ∃ π ∈ expand L π', F.IsPlan π := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ'
  obtain ⟨π, hπ, hr'⟩ := exists_reach_of_reach_extendE h π' s t hr
  exact ⟨π, hπ, isPlan_iff_reach.2 ⟨s, t, hs, ht, hr'⟩⟩

/-- **Exact characterisation** of soundness of guarded macros, for all initial and goal
states. -/
theorem soundE_iff :
    (∀ S G : ∀ i, Set (σ i), ∀ π', ((F.withInitGoal S G).extendE E).IsPlan π' →
        ∃ π ∈ expand L π', (F.withInitGoal S G).IsPlan π) ↔ F.SyncE E L := by
  constructor
  · intro h b s t hst
    have hp : ((F.withInitGoal (fun i => {s i}) (fun i => {t i})).extendE E).IsPlan
        [Sum.inr b] :=
      isPlan_iff_reach.2 ⟨s, t, fun _ => rfl, fun _ => rfl, fun i =>
        reach_cons.2 ⟨t i, hst i, reach_nil.2 rfl⟩⟩
    obtain ⟨π, hπ, hplan⟩ := h _ _ _ hp
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_expand_cons.1 hπ
    rw [expand_nil, Language.mem_one] at hv
    subst hv
    obtain ⟨s', t', hs', ht', hr⟩ := isPlan_iff_reach.1 hplan
    have e1 : s' = s := funext hs'
    have e2 : t' = t := funext ht'
    subst e1 e2
    exact ⟨u, hu, fun i => by simpa using hr i⟩
  · intro h S G π' hπ'
    exact soundE (F := F.withInitGoal S G) h hπ'

/-- Plans of `F` survive dropping the labels of `D` after a guarded transformation, provided
every dropped label `d` is a one-letter word of some new label `b` whose guards contain the
transitions of `d`. -/
theorem exists_plan_dropE (D : Set α)
    (hD : ∀ d ∈ D, ∃ b, [d] ∈ L b ∧ ∀ i s t, F.T i s d t → E b i s t) {π : List α}
    (hπ : F.IsPlan π) :
    ∃ π', ((F.extendE E).restrict (keepNot D)).IsPlan π' ∧ π ∈ expand L π' := by
  have key : ∀ π : List α, ∃ π' : List (α ⊕ β), Over (keepNot D) π' ∧ π ∈ expand L π' ∧
      ∀ i (s t : σ i), F.Reach i s π t → (F.extendE E).Reach i s π' t := by
    intro π
    induction π with
    | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, (Language.mem_one _).2 rfl,
        fun _ _ _ h => h⟩
    | cons a π ih =>
      obtain ⟨π', hK, hexp, hr⟩ := ih
      by_cases ha : a ∈ D
      · obtain ⟨b, hbL, hbE⟩ := hD a ha
        refine ⟨Sum.inr b :: π', over_cons.2 ⟨fun d _ h => Sum.inr_ne_inl h, hK⟩,
          mem_expand_cons.2 ⟨[a], hbL, π, hexp, rfl⟩, fun i s t h => ?_⟩
        obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
        exact reach_cons.2 ⟨m, hbE i s m hm, hr i m t hmt⟩
      · refine ⟨Sum.inl a :: π', over_cons.2 ⟨fun d hd h => ha (Sum.inl.inj h ▸ hd), hK⟩,
          mem_expand_cons.2 ⟨[a], rfl, π, hexp, rfl⟩, fun i s t h => ?_⟩
        obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
        exact reach_cons.2 ⟨m, hm, hr i m t hmt⟩
  obtain ⟨π', hK, hexp, hr⟩ := key π
  refine ⟨π', ?_, hexp⟩
  obtain ⟨s, t, hs, ht, hst⟩ := isPlan_iff_reach.1 hπ
  exact (isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => hr i _ _ (hst i)⟩ :
    (F.extendE E).IsPlan π').restrict hK

/-- **Guarded transform, then drop: plan correspondence.** -/
theorem extendE_drop_correspondence (h : F.SyncE E L) (D : Set α)
    (hD : ∀ d ∈ D, ∃ b, [d] ∈ L b ∧ ∀ i s t, F.T i s d t → E b i s t) :
    (∀ π', ((F.extendE E).restrict (keepNot D)).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extendE E).restrict (keepNot D)).IsPlan π' ∧
      π ∈ expand L π') :=
  ⟨fun _ hp => soundE h hp.of_restrict, fun _ hπ => exists_plan_dropE D hD hπ⟩

end Guarded

/-! ## Elastic closures -/

section Elastic

variable {F : FTS ι α σ}

/-- `l⁺` as the set of nonempty powers of `l`. -/
def lplus (l : α) : Language α := {w | ∃ k, 0 < k ∧ w = List.replicate k l}

theorem mem_kstar_singleton_iff {l : α} {w : List α} :
    w ∈ ({[l]} : Language α)∗ ↔ ∃ k, w = List.replicate k l := by
  constructor
  · intro hw
    obtain ⟨W, rfl, hW⟩ := Language.mem_kstar.1 hw
    refine ⟨W.length, ?_⟩
    clear hw
    induction W with
    | nil => rfl
    | cons y W ih =>
      rw [List.flatten_cons, show y = [l] from hW y (by simp),
        ih fun z hz => hW z (by simp [hz])]
      rfl
  · rintro ⟨k, rfl⟩
    have : List.replicate k l = (List.replicate k [l]).flatten := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih]; rfl
    rw [this]
    exact Language.join_mem_kstar fun y hy => (List.eq_of_mem_replicate hy : y = [l])

/-- `lplus l` is the usual `l l∗`. -/
theorem lplus_eq (l : α) : lplus l = ({[l]} : Language α) * ({[l]} : Language α)∗ := by
  ext w
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
    refine Language.mem_mul.2 ⟨[l], rfl, List.replicate k l,
      mem_kstar_singleton_iff.2 ⟨k, rfl⟩, ?_⟩
    rw [zero_add, add_comm, List.replicate_add]; rfl
  · intro hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.1 hw
    obtain ⟨k, rfl⟩ := mem_kstar_singleton_iff.1 hv
    rw [show u = [l] from hu]
    exact ⟨k + 1, Nat.succ_pos _, by rw [List.replicate_succ]; rfl⟩

theorem singleton_mem_lplus (l : α) : [l] ∈ lplus l := ⟨1, Nat.one_pos, rfl⟩

theorem reach_replicate_loop {i : ι} {u : σ i} {l : α} (hu : F.T i u l u) :
    ∀ n, F.Reach i u (List.replicate n l) u
  | 0 => reach_nil.2 rfl
  | n + 1 => by
    rw [List.replicate_succ]
    exact reach_cons.2 ⟨u, hu, reach_replicate_loop hu n⟩

/-- A pair connected by an `l`-path of length `≥ 1` that visits a state with an `l`-self-loop
(`s` and `t` included). -/
def ElasticPair (F : FTS ι α σ) (i : ι) (l : α) (s t : σ i) : Prop :=
  ∃ u a b, F.T i u l u ∧ F.Reach i s (List.replicate a l) u ∧
    F.Reach i u (List.replicate b l) t ∧ 0 < a + b

/-- Elastic pairs are realised by `lᵏ` for all sufficiently large `k`. -/
theorem ElasticPair.reach {i : ι} {l : α} {s t : σ i} (h : F.ElasticPair i l s t) :
    ∃ k₀, 0 < k₀ ∧ ∀ k, k₀ ≤ k → F.Reach i s (List.replicate k l) t := by
  obtain ⟨u, a, b, hu, hsu, hut, hab⟩ := h
  refine ⟨a + b, hab, fun k hk => ?_⟩
  rw [show k = a + (k - (a + b)) + b by omega, List.replicate_add, List.replicate_add]
  exact reach_append.2 ⟨u, reach_append.2 ⟨u, hsu, reach_replicate_loop hu _⟩, hut⟩

/-- A pair connected by `lᵏ` for *every* `k ≥ 1`. -/
def Stretchable (F : FTS ι α σ) (i : ι) (l : α) (s t : σ i) : Prop :=
  ∀ k, 0 < k → F.Reach i s (List.replicate k l) t

/-- A transition touching an `l`-self-loop is stretchable (the test of the FD code). -/
theorem stretchable_of_touch {i : ι} {l : α} {s t : σ i} (h : F.T i s l t)
    (hl : F.T i s l s ∨ F.T i t l t) : F.Stretchable i l s t := by
  intro k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rcases hl with hs | ht
  · rw [zero_add, List.replicate_add]
    exact reach_append.2 ⟨s, reach_replicate_loop hs k, reach_singleton.2 h⟩
  · rw [zero_add, add_comm, List.replicate_add]
    exact reach_append.2 ⟨t, reach_singleton.2 h, reach_replicate_loop ht k⟩

/-- A transition of an idempotent label is stretchable. -/
theorem isIdem_stretchable {i : ι} {l : α} (hl : F.IsIdem i l) {s t : σ i} (h : F.T i s l t) :
    F.Stretchable i l s t := by
  intro k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  induction k generalizing t with
  | zero => exact reach_singleton.2 h
  | succ k ih =>
    -- `l` = `l l`: split the last step
    obtain ⟨m, hm, hmt⟩ := reach_cons.1 ((hl s t).2 h)
    have hmt' : F.T i m l t := reach_singleton.1 hmt
    have := ih hm (by omega)
    rw [show 0 + (k + 1) + 1 = (0 + k + 1) + 1 by omega, List.replicate_succ']
    exact reach_append.2 ⟨m, this, reach_singleton.2 hmt'⟩

/-- **Elastic closure (FD case 2).**  If every guard pair is elastic, the guarded `l⁺` is
sound (finitely many factors: the longest of the chosen paths is used everywhere). -/
theorem syncE_elastic [Fintype ι] {E : β → ∀ i, σ i → σ i → Prop} {l : β → α}
    (hE : ∀ b i s t, E b i s t → F.ElasticPair i (l b) s t) :
    F.SyncE E (fun b => lplus (l b)) := by
  intro b s m hm
  choose k₀ hk₀ hr using fun i => (hE b i _ _ (hm i)).reach
  refine ⟨List.replicate (max 1 (Finset.univ.sup k₀)) (l b), ⟨_, by omega, rfl⟩, fun i => ?_⟩
  exact hr i _ (le_max_of_le_right (Finset.le_sup (Finset.mem_univ i)))

/-- **One rigid factor (FD cases 1 and 3).**  In factor `g` the guard may contain any pair
connected by `l⁺`; elsewhere only stretchable pairs. -/
theorem syncE_oneRigid {E : β → ∀ i, σ i → σ i → Prop} {l : β → α} (g : ι)
    (hg : ∀ b s t, E b g s t → ∃ w ∈ lplus (l b), F.Reach g s w t)
    (hE : ∀ b, ∀ i ≠ g, ∀ s t, E b i s t → F.Stretchable i (l b) s t) :
    F.SyncE E (fun b => lplus (l b)) := by
  intro b s m hm
  obtain ⟨w, ⟨k, hk, rfl⟩, hw⟩ := hg b _ _ (hm g)
  refine ⟨_, ⟨k, hk, rfl⟩, fun i => ?_⟩
  by_cases hi : i = g
  · subst hi; exact hw
  · exact hE b i hi _ _ (hm i) k hk

section Code

variable [DecidableEq ι] (F) (l : α)

/-- The guard of FD's `label_closure` case 2: original transitions plus elastic pairs. -/
def elasticE : Unit → ∀ i, σ i → σ i → Prop := fun _ i s t => F.T i s l t ∨ F.ElasticPair i l s t

/-- The guard of FD's `label_closure` cases 1 and 3: full closure in `g`, original transitions
elsewhere. -/
def rigidE (g : ι) : Unit → ∀ i, σ i → σ i → Prop := fun _ i s t =>
  if i = g then ∃ w ∈ lplus l, F.Reach i s w t else F.T i s l t

variable {F l}

omit [DecidableEq ι] in
/-- **FD case 2: replace `l` by its elastic closure.**  If in every factor every transition of
`l` touches an `l`-self-loop, then replacing `l` by `l ∪ elastic closure` gives a plan
correspondence. -/
theorem elastic_correspondence [Fintype ι]
    (hl : ∀ i (s t : σ i), F.T i s l t → F.T i s l s ∨ F.T i t l t) :
    let L : Unit → Language α := fun _ => lplus l
    (∀ π', ((F.extendE (elasticE F l)).restrict (keepNot {l})).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extendE (elasticE F l)).restrict (keepNot {l})).IsPlan π' ∧
      π ∈ expand L π') := by
  refine extendE_drop_correspondence (syncE_elastic (l := fun _ => l) fun _ i s t h => ?_) {l}
    fun d hd => ⟨(), hd ▸ singleton_mem_lplus l, fun i s t h => Or.inl (hd ▸ h)⟩
  rcases h with h | h
  · rcases hl i s t h with hs | ht
    · exact ⟨s, 0, 1, hs, reach_nil.2 rfl, reach_singleton.2 h, Nat.one_pos⟩
    · exact ⟨t, 1, 0, ht, reach_singleton.2 h, reach_nil.2 rfl, Nat.one_pos⟩
  · exact h

/-- **FD cases 1 and 3: replace `l` by its closure in one factor `g`.**  If outside `g` every
transition of `l` is stretchable (e.g. touches an `l`-self-loop, or `l` is idempotent there),
then replacing `l` by the full closure in `g` gives a plan correspondence. -/
theorem rigid_correspondence (g : ι)
    (hl : ∀ i ≠ g, ∀ s t : σ i, F.T i s l t → F.Stretchable i l s t) :
    let L : Unit → Language α := fun _ => lplus l
    (∀ π', ((F.extendE (rigidE F l g)).restrict (keepNot {l})).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extendE (rigidE F l g)).restrict (keepNot {l})).IsPlan π' ∧
      π ∈ expand L π') := by
  refine extendE_drop_correspondence (syncE_oneRigid (l := fun _ => l) g (fun _ s t h => ?_)
    fun _ i hi s t h => ?_) {l} fun d hd => ⟨(), hd ▸ singleton_mem_lplus l, fun i s t h => ?_⟩
  · simpa [rigidE] using h
  · simp only [rigidE, hi, ↓reduceIte] at h
    exact hl i hi s t h
  · subst hd
    unfold rigidE
    split_ifs
    · exact ⟨[d], singleton_mem_lplus d, reach_singleton.2 h⟩
    · exact h

end Code

end Elastic

/-! ## Guarded union (FD `label_union`, default options) -/

section Union

variable {κ : Type*} {F : FTS ι α σ}

theorem reach_self_of_loops {j : ι} {s : σ j} {w : List α} (h : ∀ a ∈ w, F.T j s a s) :
    F.Reach j s w s := by
  induction w with
  | nil => exact reach_nil.2 rfl
  | cons a w ih =>
    exact reach_cons.2 ⟨s, h a (by simp), ih fun b hb => h b (by simp [hb])⟩

/-- A word `l.map f` in which only the letter `f k₀` (occurring once) is not τ in `j` acts
like `f k₀`. -/
theorem reach_map_single {j : ι} {f : κ → α} {k₀ : κ} :
    ∀ {l : List κ}, l.Nodup → k₀ ∈ l → (∀ k ∈ l, k ≠ k₀ → F.IsTau j (f k)) →
      ∀ {x y : σ j}, F.Reach j x (l.map f) y ↔ F.T j x (f k₀) y
  | [], _, h, _, _, _ => absurd h List.not_mem_nil
  | k :: l, hnd, hmem, htau, x, y => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons]
    by_cases hk : k = k₀
    · subst hk
      have hrest : ∀ a ∈ l.map f, F.IsTau j a := by
        intro a ha
        obtain ⟨k', hk', rfl⟩ := List.mem_map.1 ha
        exact htau k' (by simp [hk']) fun e => hnd.1 (e ▸ hk')
      rw [reach_cons]
      constructor
      · rintro ⟨m, hm, hr⟩
        rw [reach_of_tau hrest] at hr
        exact hr ▸ hm
      · intro h
        exact ⟨y, h, (reach_of_tau hrest).2 rfl⟩
    · rw [reach_cons_of_tau (htau k (by simp) hk)]
      exact reach_map_single hnd.2 ((List.mem_cons.1 hmem).resolve_left (Ne.symm hk))
        fun k' hk' => htau k' (by simp [hk'])

/-- The conditions of FD's `label_union` for a group `A`: every member moves only in its home
factor; homes are pairwise different; a member is the identity in the homes of the other
members; outside the homes all members have the same transitions (their common guard). -/
structure GuardedUnion (F : FTS ι α σ) (home : α → ι) (A : Set α) : Prop where
  inj : Set.InjOn home A
  loop : ∀ a ∈ A, ∀ j, j ≠ home a → ∀ s t : σ j, F.T j s a t → t = s
  tau : ∀ a ∈ A, ∀ b ∈ A, b ≠ a → F.IsTau (home b) a
  guard : ∀ a ∈ A, ∀ b ∈ A, ∀ j, (∀ c ∈ A, home c ≠ j) → ∀ s t : σ j, F.T j s a t ↔ F.T j s b t

/-- The union label: in every factor the union of the members' transitions. -/
def unionE (F : FTS ι α σ) (A : Set α) : Unit → ∀ i, σ i → σ i → Prop :=
  fun _ i s t => ∃ a ∈ A, F.T i s a t

/-- Repetition-free words over `A` (the parallel steps of `A`, `mem_parStep_iff_of_injOn`). -/
def nodupLang (A : Set α) : Language α := {w | Over A w ∧ w.Nodup}

variable {home : α → ι} {A : Set α}

/-- **The guarded union is sound.**  The expansion fires, in some order, the members whose
home factor changed. -/
theorem syncE_guardedUnion [Fintype ι] (h : F.GuardedUnion home A) :
    F.SyncE (unionE F A) (fun _ => nodupLang A) := by
  classical
  intro _ s m hm
  choose a ha hT using hm
  have hhome : ∀ i, s i ≠ m i → home (a i) = i := by
    intro i hne
    by_contra hc
    exact hne (h.loop _ (ha i) i (Ne.symm hc) _ _ (hT i)).symm
  set l := (Finset.univ.filter fun i => s i ≠ m i).toList with hl
  have hnd : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ i, i ∈ l ↔ s i ≠ m i := by intro i; simp [hl]
  refine ⟨l.map a, ⟨?_, ?_⟩, fun j => ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ha i
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd
    rw [← hhome x ((hmem x).1 hx), ← hhome y ((hmem y).1 hy), hxy]
  · by_cases hj : j ∈ l
    · -- the home of `a j` moved: every other letter is τ there
      refine (reach_map_single hnd hj fun k hk hkj => ?_).2 (hT j)
      have e1 := hhome k ((hmem k).1 hk)
      have e2 := hhome j ((hmem j).1 hj)
      have hne : a j ≠ a k := fun e => hkj (by rw [← e1, ← e, e2])
      exact e2 ▸ h.tau (a k) (ha k) (a j) (ha j) hne
    · have hsm : m j = s j := by
        by_contra hc; exact hj ((hmem j).2 (Ne.symm hc))
      rw [hsm]
      by_cases hc : ∃ c ∈ A, home c = j
      · -- `j` is the home of a member that did not move: every letter is τ there
        obtain ⟨c, hcA, rfl⟩ := hc
        refine (reach_of_tau fun x hx => ?_).2 rfl
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        have e1 := hhome k ((hmem k).1 hk)
        exact h.tau (a k) (ha k) c hcA fun e => hj (by rw [e, e1]; exact hk)
      · -- a guard factor: every letter has the common self-loop
        push Not at hc
        refine reach_self_of_loops fun x hx => ?_
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
        have := hT j
        rw [hsm] at this
        exact (h.guard (a k) (ha k) (a j) (ha j) j hc _ _).2 this

/-- **Guarded union, then drop the members: plan correspondence.** -/
theorem guardedUnion_correspondence [Fintype ι] (h : F.GuardedUnion home A) :
    let L : Unit → Language α := fun _ => nodupLang A
    (∀ π', ((F.extendE (unionE F A)).restrict (keepNot A)).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extendE (unionE F A)).restrict (keepNot A)).IsPlan π' ∧
      π ∈ expand L π') :=
  extendE_drop_correspondence (syncE_guardedUnion h) A fun d hd =>
    ⟨(), ⟨fun x hx => by rw [List.mem_singleton.1 hx]; exact hd, List.nodup_singleton d⟩,
      fun _ _ _ hT => ⟨d, hd, hT⟩⟩

/-- The guarded union generalises the (unguarded) multi-label union: single-home labels with
pairwise different homes satisfy its conditions. -/
theorem guardedUnion_of_homeTau (h : F.HomeTau home A) (hinj : Set.InjOn home A) :
    F.GuardedUnion home A where
  inj := hinj
  loop a ha j hj s t hT := (h a ha j hj s t).1 hT
  tau a ha b hb hba := h a ha (home b) fun e => hba (hinj hb ha e)
  guard a ha b hb j hj s t := by
    rw [h a ha j fun e => hj a ha e.symm, h b hb j fun e => hj b hb e.symm]

end Union

/-! ## The new notions are strictly stronger -/

section Examples

/-- Elastic example (two copies of `0 ↺, 0 → 1, 1 → 2`). -/
def stepX (s t : Fin 3) : Bool := (s = 0 ∧ t = 0) || (s = 0 ∧ t = 1) || (s = 1 ∧ t = 2)

def elasticEx : FTS Bool Unit (fun _ => Fin 3) where
  factor _ := ⟨fun s _ => {t | stepX s t = true}, Set.univ, Set.univ⟩

theorem elasticEx_T {i : Bool} {s t : Fin 3} {u : Unit} :
    elasticEx.T i s u t ↔ stepX s t = true := Iff.rfl

/-- The elastic closure is a sound guarded macro here and adds the pair `0 → 2` ... -/
theorem elasticEx_sound :
    elasticEx.SyncE (fun (_ : Unit) i s t => elasticEx.ElasticPair i () s t) (fun _ => lplus ()) :=
  syncE_elastic fun _ _ _ _ h => h

theorem elasticEx_new : elasticEx.ElasticPair true () 0 2 ∧ ¬ elasticEx.T true 0 () 2 :=
  ⟨⟨0, 0, 2, elasticEx_T.2 (by decide), reach_nil.2 rfl,
      reach_cons.2 ⟨1, elasticEx_T.2 (by decide), reach_cons.2 ⟨2, elasticEx_T.2 (by decide),
        reach_nil.2 rfl⟩⟩, by decide⟩,
    fun h => absurd (elasticEx_T.1 h) (by decide)⟩

/-- ... while the ordinary macro `l⁺` is not sound. -/
theorem not_synchronisable_lplus_elasticEx : ¬ elasticEx.Synchronisable (lplus ()) := by
  intro h
  have hex : ∀ i, ∃ w ∈ lplus (), elasticEx.Reach i ((fun i : Bool => if i then 0 else 1) i) w
      ((fun _ => (2 : Fin 3)) i) := by
    intro i
    cases i
    · exact ⟨[()], singleton_mem_lplus (), reach_singleton.2 (elasticEx_T.2 (by decide))⟩
    · exact ⟨[(), ()], ⟨2, by decide, rfl⟩,
        reach_cons.2 ⟨1, elasticEx_T.2 (by decide), reach_singleton.2 (elasticEx_T.2 (by decide))⟩⟩
  obtain ⟨w, ⟨k, hk, rfl⟩, hw⟩ := h _ _ hex
  have h0 : ∀ x : Fin 3, stepX 1 x = true → x = 2 := by decide
  have h2 : ∀ x : Fin 3, stepX 2 x = false := by decide
  rcases k with _ | _ | k
  · omega
  · have := reach_singleton.1 (hw true)
    exact absurd (show stepX 0 2 = true from this) (by decide)
  · obtain ⟨x, hx, hr⟩ := reach_cons.1 (hw false)
    obtain rfl := h0 x hx
    obtain ⟨y, hy, -⟩ := reach_cons.1 hr
    exact absurd (show stepX 2 y = true from hy) (by rw [h2]; decide)

/-- Rigid example: factor `true` is `0 → 1 → 2`; factor `false` is `0 → 1 → 2` with
self-loops on `1` and `2`. -/
def stepR : Bool → Fin 3 → Fin 3 → Bool
  | true, s, t => (s = 0 ∧ t = 1) || (s = 1 ∧ t = 2)
  | false, s, t => (s = 0 ∧ t = 1) || (s = 1 ∧ t = 2) || (s = 1 ∧ t = 1) || (s = 2 ∧ t = 2)

def rigidEx : FTS Bool Unit (fun _ => Fin 3) where
  factor i := ⟨fun s _ => {t | stepR i s t = true}, Set.univ, Set.univ⟩

theorem rigidEx_T {i : Bool} {s t : Fin 3} {u : Unit} :
    rigidEx.T i s u t ↔ stepR i s t = true := Iff.rfl

/-- FD case 3 applies (rigid factor `true`) ... -/
theorem rigidEx_hyp : ∀ i ≠ true, ∀ s t : Fin 3, rigidEx.T i s () t → rigidEx.Stretchable i () s t := by
  intro i hi s t h
  cases i
  · have key : ∀ s t : Fin 3, stepR false s t = true →
        stepR false s s = true ∨ stepR false t t = true := by decide
    exact stretchable_of_touch h (key s t h)
  · exact absurd rfl hi

/-- ... the old idempotent closure does not (`l` is idempotent in neither factor) ... -/
theorem rigidEx_not_idem (i : Bool) : ¬ rigidEx.IsIdem i () := by
  intro h
  have := (h 0 2).1 (reach_cons.2 ⟨1, rigidEx_T.2 (by cases i <;> decide),
    reach_cons.2 ⟨2, rigidEx_T.2 (by cases i <;> decide), reach_nil.2 rfl⟩⟩)
  revert this
  cases i <;> exact fun h => absurd (show stepR _ 0 2 = true from h) (by decide)

/-- ... and the ordinary macro `l⁺` is not sound. -/
theorem not_synchronisable_lplus_rigidEx : ¬ rigidEx.Synchronisable (lplus ()) := by
  intro h
  have hex : ∀ i, ∃ w ∈ lplus (), rigidEx.Reach i ((fun _ => (0 : Fin 3)) i) w
      ((fun i : Bool => if i then 1 else 2) i) := by
    intro i
    cases i
    · exact ⟨[(), ()], ⟨2, by decide, rfl⟩,
        reach_cons.2 ⟨1, rigidEx_T.2 (by decide), reach_singleton.2 (rigidEx_T.2 (by decide))⟩⟩
    · exact ⟨[()], singleton_mem_lplus (), reach_singleton.2 (rigidEx_T.2 (by decide))⟩
  obtain ⟨w, ⟨k, hk, rfl⟩, hw⟩ := h _ _ hex
  have h0 : ∀ x : Fin 3, stepR true 0 x = true → x = 1 := by decide
  have h1 : ∀ x : Fin 3, stepR true 1 x = true → x = 2 := by decide
  have h2 : ∀ x : Fin 3, stepR true 2 x = false := by decide
  rcases k with _ | _ | k
  · omega
  · have := reach_singleton.1 (hw false)
    exact absurd (show stepR false 0 2 = true from this) (by decide)
  · obtain ⟨x, hx, hr⟩ := reach_cons.1 (hw true)
    obtain rfl := h0 x hx
    obtain ⟨y, hy, hr⟩ := reach_cons.1 hr
    obtain rfl := h1 y hy
    rcases k with _ | k
    · exact absurd (reach_nil.1 hr) (by decide)
    · obtain ⟨z, hz, -⟩ := reach_cons.1 hr
      exact absurd (show stepR true 2 z = true from hz) (by rw [h2]; decide)

/-- Guarded union example: labels `0`, `1` move factors `0`, `1` (`false → true`); factor `2`
is a guard that both labels require to be `true`. -/
def stepU (i : Fin 3) (s : Bool) (a : Fin 2) (t : Bool) : Bool :=
  if i = a.castSucc then (!s && t) else if i = 2 then (s && t) else (t == s)

def unionEx : FTS (Fin 3) (Fin 2) (fun _ => Bool) where
  factor i := ⟨fun s a => {t | stepU i s a t = true}, Set.univ, Set.univ⟩

theorem unionEx_T {i : Fin 3} {s t : Bool} {a : Fin 2} :
    unionEx.T i s a t ↔ stepU i s a t = true := Iff.rfl

theorem guardedUnion_unionEx : unionEx.GuardedUnion Fin.castSucc Set.univ := by
  have hloop : ∀ (a : Fin 2) (j : Fin 3), j ≠ a.castSucc → ∀ s t : Bool,
      stepU j s a t = true → t = s := by decide
  have htau : ∀ a b : Fin 2, b ≠ a → ∀ s t : Bool, (stepU b.castSucc s a t = true ↔ t = s) := by
    decide
  have hguard : ∀ (a b : Fin 2) (j : Fin 3), (∀ c : Fin 2, c.castSucc ≠ j) → ∀ s t : Bool,
      (stepU j s a t = true ↔ stepU j s b t = true) := by decide
  exact
    { inj := fun a _ b _ e => Fin.castSucc_injective _ e
      loop := fun a _ j hj s t h => hloop a j hj s t h
      tau := fun a _ b _ hba => htau a b hba
      guard := fun a _ b _ j hj => hguard a b j fun c => hj c trivial }

/-- The ordinary union macro is not sound here (the members are not τ in the guard factor). -/
theorem not_synchronisable_nodup_unionEx :
    ¬ unionEx.Synchronisable (nodupLang (Set.univ : Set (Fin 2))) := by
  intro h
  have hex : ∀ i, ∃ w ∈ nodupLang (Set.univ : Set (Fin 2)),
      unionEx.Reach i ((fun _ => false) i) w ((fun i : Fin 3 => decide (i = 0)) i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      exact ⟨[0], ⟨fun _ _ => trivial, List.nodup_singleton 0⟩,
        reach_singleton.2 (unionEx_T.2 (by decide))⟩
    · exact ⟨[], ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩,
        reach_nil.2 (by simp [hi])⟩
  obtain ⟨w, -, hw⟩ := h _ _ hex
  have h2 : ∀ (a : Fin 2) (x : Bool), stepU 2 false a x = false := by decide
  cases w with
  | nil => have := reach_nil.1 (hw 0); simp at this
  | cons a w =>
    obtain ⟨x, hx, -⟩ := reach_cons.1 (hw 2)
    exact absurd (show stepU 2 false a x = true from hx) (by rw [h2]; decide)

end Examples

/-! ## Goal relaxation and selective τ-baking (FD `tau_baking`) -/

section Bake

variable {F : FTS ι α σ}

/-- **Goal relaxation**: a state is a goal if a goal is reachable from it by local labels
(τ outside the factor). -/
def relaxGoal (F : FTS ι α σ) : FTS ι α σ where
  factor i :=
    { step := (F.factor i).step
      start := (F.factor i).start
      accept := {s | ∃ w ∈ F.localWords i, ∃ t ∈ (F.factor i).accept, F.Reach i s w t} }

@[simp] theorem reach_relaxGoal {i : ι} {s t : σ i} {w : List α} :
    F.relaxGoal.Reach i s w t ↔ F.Reach i s w t := Iff.rfl

theorem nil_mem_localWords (i : ι) : [] ∈ F.localWords i := fun _ h => absurd h List.not_mem_nil

theorem append_mem_localWords {i : ι} {u v : List α} (hu : u ∈ F.localWords i)
    (hv : v ∈ F.localWords i) : u ++ v ∈ F.localWords i := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact hu a h
  · exact hv a h

theorem reach_flatten_not_mem {w : ι → List α} (hw : ∀ i, w i ∈ F.localWords i) {l : List ι}
    {j : ι} (hj : j ∉ l) {x : σ j} : F.Reach j x (l.map w).flatten x := by
  refine (reach_of_tau fun a ha => ?_).2 rfl
  obtain ⟨y, hy, hay⟩ := List.mem_flatten.1 ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
  exact hw k a hay j fun e => hj (e ▸ hk)

/-- Concatenating local words of all factors: in factor `j` only `w j` acts. -/
theorem reach_flatten_mem {w : ι → List α} (hw : ∀ i, w i ∈ F.localWords i) :
    ∀ {l : List ι}, l.Nodup → ∀ {j : ι}, j ∈ l → ∀ {x y : σ j}, F.Reach j x (w j) y →
      F.Reach j x (l.map w).flatten y
  | [], _, _, h, _, _, _ => absurd h List.not_mem_nil
  | k :: l, hnd, j, hj, x, y, h => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.flatten_cons]
    by_cases hk : k = j
    · subst hk
      exact reach_append.2 ⟨y, h, reach_flatten_not_mem hw hnd.1⟩
    · refine reach_append.2 ⟨x, (reach_of_tau fun a ha => hw k a ha j (Ne.symm hk)).2 rfl, ?_⟩
      exact reach_flatten_mem hw hnd.2 ((List.mem_cons.1 hj).resolve_left (Ne.symm hk)) h

theorem IsPlan.relaxGoal {π : List α} (h : F.IsPlan π) : F.relaxGoal.IsPlan π := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 h
  exact isPlan_iff_reach.2 ⟨s, t, hs, fun i => ⟨[], nil_mem_localWords i, t i, ht i,
    reach_nil.2 rfl⟩, hr⟩

/-- **Goal relaxation is sound**: a plan for the relaxed goal, followed by local words of all
factors, is a plan. -/
theorem exists_isPlan_of_relaxGoal [Fintype ι] {π : List α} (h : F.relaxGoal.IsPlan π) :
    ∃ u : ι → List α, (∀ i, u i ∈ F.localWords i) ∧
      F.IsPlan (π ++ (Finset.univ.toList.map u).flatten) := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 h
  have ht' : ∀ i, ∃ w ∈ F.localWords i, ∃ g ∈ (F.factor i).accept, F.Reach i (t i) w g := ht
  choose u hu g hg hug using ht'
  exact ⟨u, hu, isPlan_iff_reach.2 ⟨s, g, hs, hg, fun j => reach_append.2 ⟨t j, hr j,
    reach_flatten_mem hu (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ j))
      (hug j)⟩⟩⟩

theorem exists_plan_relaxGoal_iff [Fintype ι] :
    (∃ π, F.relaxGoal.IsPlan π) ↔ ∃ π, F.IsPlan π :=
  ⟨fun ⟨_, h⟩ => let ⟨_, _, h'⟩ := exists_isPlan_of_relaxGoal h; ⟨_, h'⟩,
    fun ⟨π, h⟩ => ⟨π, h.relaxGoal⟩⟩

/-- A label is *local* if it is τ outside some factor (FD: τ-labels and no-op labels). -/
def IsLocal (F : FTS ι α σ) (x : α) : Prop := ∃ i, ∀ j ≠ i, F.IsTau j x

/-- Selective baking, per factor: in factors where `x` is not τ, local words of that factor
before `x`; in factors where `x` is τ, just `x`. -/
def selLf (F : FTS ι α σ) : α → ι → Language α :=
  fun x j => {w | ∃ v ∈ F.localWords j, w = v ++ [x] ∧ (F.IsTau j x → v = [])}

/-- Selective baking, globally: local words of factors in which `x` is not τ, then `x`. -/
def selL (F : FTS ι α σ) : α → Language α :=
  fun x => {w | ∃ u, w = u ++ [x] ∧ ∀ a ∈ u, ∃ k, ¬ F.IsTau k x ∧ ∀ j ≠ k, F.IsTau j a}

/-- Only baked versions of non-local labels are kept; all original labels are dropped. -/
def keepSel (F : FTS ι α σ) : Set (α ⊕ α) := {y | ∃ x, y = Sum.inr x ∧ ¬ F.IsLocal x}

/-- The selectively baked task with relaxed goal. -/
def selTask (F : FTS ι α σ) : FTS ι (α ⊕ α) σ :=
  (F.relaxGoal.extendF (selLf F)).restrict (keepSel F)

theorem syncF_sel [Fintype ι] : F.SyncF (selLf F) (selL F) := by
  intro x s m hm
  choose w hw hr using hm
  choose v hv hwv himp using hw
  have hr' : ∀ j, ∃ o, F.Reach j (s j) (v j) o ∧ F.T j o x (m j) := by
    intro j
    have := hr j
    rw [hwv j, reach_append] at this
    obtain ⟨o, h1, h2⟩ := this
    exact ⟨o, h1, reach_singleton.1 h2⟩
  choose o ho hox using hr'
  refine ⟨(Finset.univ.toList.map v).flatten ++ [x], ⟨_, rfl, fun a ha => ?_⟩, fun j => ?_⟩
  · obtain ⟨y, hy, hay⟩ := List.mem_flatten.1 ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    refine ⟨k, fun hk => ?_, hv k a hay⟩
    rw [himp k hk] at hay
    exact absurd hay List.not_mem_nil
  · exact reach_append.2 ⟨o j, reach_flatten_mem hv (Finset.nodup_toList _)
      (Finset.mem_toList.2 (Finset.mem_univ j)) (ho j), reach_singleton.2 (hox j)⟩

/-- Completeness invariant: the transformed run lags behind the original one, in every
factor, by a local word of that factor. -/
theorem sel_key :
    ∀ (π : List α) (t o g : ∀ i, σ i), (∀ j, ∃ w ∈ F.localWords j, F.Reach j (t j) w (o j)) →
      F.PReach o π g →
      ∃ π' : List (α ⊕ α), Over (keepSel F) π' ∧ ∃ t' : ∀ i, σ i,
        (∀ j, (F.extendF (selLf F)).Reach j (t j) π' (t' j)) ∧
        ∀ j, ∃ w ∈ F.localWords j, F.Reach j (t' j) w (g j)
  | [], t, o, g, hlag, hr => by
    rw [pReach_nil] at hr
    subst hr
    exact ⟨[], fun _ h => absurd h List.not_mem_nil, t, fun _ => reach_nil.2 rfl, hlag⟩
  | a :: π, t, o, g, hlag, hr => by
    classical
    obtain ⟨o', ho', hr'⟩ := pReach_cons.1 hr
    choose w hw hwr using hlag
    by_cases ha : F.IsLocal a
    · -- a local label is postponed: the lag grows in its factor
      obtain ⟨i, hi⟩ := ha
      refine sel_key π t o' g (fun j => ?_) hr'
      by_cases hj : j = i
      · subst hj
        exact ⟨w j ++ [a], append_mem_localWords (hw j) fun b hb k hk => by
            rw [List.mem_singleton.1 hb]; exact hi k hk,
          reach_append.2 ⟨o j, hwr j, reach_singleton.2 (ho' j)⟩⟩
      · have : o' j = o j := ((hi j hj) _ _).1 (ho' j)
        exact ⟨w j, hw j, this ▸ hwr j⟩
    · -- a non-local label: its baked version catches up where it is not τ
      let t₁ : ∀ i, σ i := fun j => if F.IsTau j a then t j else o' j
      have hlag₁ : ∀ j, ∃ w ∈ F.localWords j, F.Reach j (t₁ j) w (o' j) := by
        intro j
        by_cases hj : F.IsTau j a
        · have : o' j = o j := ((hj _ _).1 (ho' j))
          simp only [t₁, hj, ↓reduceIte]
          exact ⟨w j, hw j, this ▸ hwr j⟩
        · simp only [t₁, hj, ↓reduceIte]
          exact ⟨[], nil_mem_localWords j, reach_nil.2 rfl⟩
      obtain ⟨π', hK, t', hreach, hlag'⟩ := sel_key π t₁ o' g hlag₁ hr'
      refine ⟨Sum.inr a :: π', over_cons.2 ⟨⟨a, rfl, ha⟩, hK⟩, t', fun j => ?_, hlag'⟩
      refine reach_cons.2 ⟨t₁ j, ?_, hreach j⟩
      by_cases hj : F.IsTau j a
      · refine ⟨[a], ⟨[], nil_mem_localWords j, rfl, fun _ => rfl⟩, ?_⟩
        simp only [t₁, hj, ↓reduceIte]
        exact reach_singleton.2 ((hj _ _).2 rfl)
      · refine ⟨w j ++ [a], ⟨w j, hw j, rfl, fun h => absurd h hj⟩, ?_⟩
        simp only [t₁, hj, ↓reduceIte]
        exact reach_append.2 ⟨o j, hwr j, reach_singleton.2 (ho' j)⟩

/-- **Selective τ-baking with goal relaxation (FD `tau_baking`).**  Bake the local words of a
factor into exactly those labels that are not τ there, relax the goal, and drop all local
labels and all original labels.  Transformed plans expand (plus a local suffix) to plans, and
every solvable task stays solvable. -/
theorem selective_bake_correspondence [Fintype ι] :
    (∀ π', (selTask F).IsPlan π' → ∃ π ∈ expand (selL F) π', ∃ u : ι → List α,
      (∀ i, u i ∈ F.localWords i) ∧ F.IsPlan (π ++ (Finset.univ.toList.map u).flatten)) ∧
    (∀ π, F.IsPlan π → ∃ π', (selTask F).IsPlan π') := by
  refine ⟨fun π' hp => ?_, fun π hπ => ?_⟩
  · obtain ⟨π, hπ, hplan⟩ := soundF (F := F.relaxGoal) (Lf := selLf F) (L := selL F)
      syncF_sel hp.of_restrict
    exact ⟨π, hπ, exists_isPlan_of_relaxGoal hplan⟩
  · obtain ⟨s, g, hs, hg, hr⟩ := isPlan_iff_reach.1 hπ
    obtain ⟨π', hK, t', hreach, hlag⟩ :=
      sel_key π s s g (fun j => ⟨[], nil_mem_localWords j, reach_nil.2 rfl⟩) hr
    refine ⟨π', (?_ : (F.relaxGoal.extendF (selLf F)).IsPlan π').restrict hK⟩
    refine isPlan_iff_reach.2 ⟨s, t', hs, fun j => ?_, hreach⟩
    obtain ⟨w, hw, hwr⟩ := hlag j
    exact ⟨w, hw, g j, hg j, hwr⟩

end Bake

end FTS
