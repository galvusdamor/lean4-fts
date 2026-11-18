/-
# Per-factor macros and weak τ-labels

So far a new label `b` has, in *every* factor, the transitions of the words of one language
`L b`.  More generally, factor `i` may use its own language `Lf b i` (`FTS.extendF`), while plans
are still expanded with a global language `L b`.  Back-inference is possible iff the factor-wise
choices can always be realised by one global word (`SyncF`); this is again exact for all initial
and goal states (`soundF_iff`).  `extend` is the special case `Lf b i = L b`.

Application: **weak τ-labels** in the sense of Torralba and Sievers (IJCAI 2019) – labels with
a self-loop on *every* state of every factor except `i`, but possibly further transitions there
(`IsWeakTau`).  For them `l∗` is not synchronisable in the sense of `FTS.extend`, but the
per-factor macro "`K` in factor `i`, nothing elsewhere" is sound, and so is baking `K` in front
of a label `l₂` in factor `i` only (`syncF_weakBake`): back-inference re-inserts the `K`-word,
which other factors can follow by their self-loops.  Adding the weak baked labels for all `l₂`
and dropping all original labels gives a plan correspondence (`weak_bake_correspondence`).
-/
import FtsSat.Phase

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {β : Type*} {σ : ι → Type*}

section PerFactor

variable (F : FTS ι α σ) (Lf : β → ι → Language α)

/-- Per-factor transformation: in factor `i`, the new label `b` has the transitions of the words
of `Lf b i`. -/
def extendF : FTS ι (α ⊕ β) σ where
  factor i :=
    { step := fun s x => Sum.elim (fun a => (F.factor i).step s a)
        (fun b => {t | ∃ w ∈ Lf b i, F.Reach i s w t}) x
      start := (F.factor i).start
      accept := (F.factor i).accept }

/-- Back-inference for per-factor macros: whenever every factor `i` can go from `s i` to `m i`
by some word of its own language, one word of the global language `L b` does it everywhere. -/
def SyncF (L : β → Language α) : Prop :=
  ∀ b (s m : ∀ i, σ i), (∀ i, ∃ w ∈ Lf b i, F.Reach i (s i) w (m i)) → ∃ w ∈ L b, F.PReach s w m

variable {F Lf} {L : β → Language α}

theorem extend_eq_extendF : F.extend L = F.extendF (fun b _ => L b) := rfl

theorem exists_reach_of_reach_extendF (h : F.SyncF Lf L) :
    ∀ (π' : List (α ⊕ β)) (s t : ∀ i, σ i), (∀ i, (F.extendF Lf).Reach i (s i) π' (t i)) →
      ∃ π ∈ expand L π', F.PReach s π t
  | [], s, t, h' => ⟨[], (Language.mem_one _).2 rfl, h'⟩
  | x :: π', s, t, h' => by
    choose m hm hmt using fun i => reach_cons.1 (h' i)
    obtain ⟨π, hπ, hr⟩ := exists_reach_of_reach_extendF h π' m t hmt
    cases x with
    | inl a =>
      exact ⟨a :: π, mem_expand_cons.2 ⟨[a], rfl, π, hπ, rfl⟩,
        pReach_cons.2 ⟨m, hm, hr⟩⟩
    | inr b =>
      obtain ⟨w, hw, hwr⟩ := h b s m hm
      exact ⟨w ++ π, mem_expand_cons.2 ⟨w, hw, π, hπ, rfl⟩, pReach_append.2 ⟨m, hwr, hr⟩⟩

/-- **Soundness of per-factor macros.** -/
theorem soundF (h : F.SyncF Lf L) {π' : List (α ⊕ β)} (hπ' : (F.extendF Lf).IsPlan π') :
    ∃ π ∈ expand L π', F.IsPlan π := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ'
  obtain ⟨π, hπ, hr'⟩ := exists_reach_of_reach_extendF h π' s t hr
  exact ⟨π, hπ, isPlan_iff_reach.2 ⟨s, t, hs, ht, hr'⟩⟩

/-- **Exact characterisation** for all initial and goal states. -/
theorem soundF_iff :
    (∀ S G : ∀ i, Set (σ i), ∀ π', ((F.withInitGoal S G).extendF Lf).IsPlan π' →
        ∃ π ∈ expand L π', (F.withInitGoal S G).IsPlan π) ↔ F.SyncF Lf L := by
  constructor
  · intro h b s t hst
    have hp : ((F.withInitGoal (fun i => {s i}) (fun i => {t i})).extendF Lf).IsPlan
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
    exact soundF (F := F.withInitGoal S G) h hπ'

/-- Plans of `F` survive dropping the labels of `D` after a per-factor transformation, provided
every dropped label is a one-letter word of some new label, in every factor and globally. -/
theorem exists_plan_dropF (D : Set α)
    (hD : ∀ d ∈ D, ∃ b, [d] ∈ L b ∧ ∀ i, [d] ∈ Lf b i) {π : List α} (hπ : F.IsPlan π) :
    ∃ π', ((F.extendF Lf).restrict (keepNot D)).IsPlan π' ∧ π ∈ expand L π' := by
  have key : ∀ π : List α, ∃ π' : List (α ⊕ β), Over (keepNot D) π' ∧ π ∈ expand L π' ∧
      ∀ i (s t : σ i), F.Reach i s π t → (F.extendF Lf).Reach i s π' t := by
    intro π
    induction π with
    | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, (Language.mem_one _).2 rfl,
        fun _ _ _ h => h⟩
    | cons a π ih =>
      obtain ⟨π', hK, hexp, hr⟩ := ih
      by_cases ha : a ∈ D
      · obtain ⟨b, hbL, hbf⟩ := hD a ha
        refine ⟨Sum.inr b :: π', over_cons.2 ⟨fun d _ h => Sum.inr_ne_inl h, hK⟩,
          mem_expand_cons.2 ⟨[a], hbL, π, hexp, rfl⟩, fun i s t h => ?_⟩
        obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
        exact reach_cons.2 ⟨m, ⟨[a], hbf i, reach_singleton.2 hm⟩, hr i m t hmt⟩
      · refine ⟨Sum.inl a :: π', over_cons.2 ⟨fun d hd h => ha (Sum.inl.inj h ▸ hd), hK⟩,
          mem_expand_cons.2 ⟨[a], rfl, π, hexp, rfl⟩, fun i s t h => ?_⟩
        obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
        exact reach_cons.2 ⟨m, hm, hr i m t hmt⟩
  obtain ⟨π', hK, hexp, hr⟩ := key π
  refine ⟨π', ?_, hexp⟩
  obtain ⟨s, t, hs, ht, hst⟩ := isPlan_iff_reach.1 hπ
  exact (isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => hr i _ _ (hst i)⟩ :
    (F.extendF Lf).IsPlan π').restrict hK

/-- **Per-factor transform, then drop: plan correspondence.** -/
theorem extendF_drop_correspondence (h : F.SyncF Lf L) (D : Set α)
    (hD : ∀ d ∈ D, ∃ b, [d] ∈ L b ∧ ∀ i, [d] ∈ Lf b i) :
    (∀ π', ((F.extendF Lf).restrict (keepNot D)).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extendF Lf).restrict (keepNot D)).IsPlan π' ∧
      π ∈ expand L π') :=
  ⟨fun _ hp => soundF h hp.of_restrict, fun _ hπ => exists_plan_dropF D hD hπ⟩

end PerFactor

/-! ## Weak τ-labels -/

section WeakTau

variable {F : FTS ι α σ}

/-- `l` is a weak τ-label of factor `j` (Torralba and Sievers 2019): it has a self-loop on every
state of `j` (and possibly other transitions). -/
def IsWeakTau (F : FTS ι α σ) (j : ι) (l : α) : Prop := ∀ s : σ j, F.T j s l s

theorem reach_self_of_weakTau {j : ι} {u : List α} (hu : ∀ a ∈ u, F.IsWeakTau j a) (s : σ j) :
    F.Reach j s u s := by
  induction u with
  | nil => exact reach_nil.2 rfl
  | cons a u ih =>
    exact reach_cons.2 ⟨s, hu a (by simp) s, ih fun b hb => hu b (by simp [hb])⟩

theorem reach_append_of_weakTau {j : ι} {u v : List α} (hu : ∀ a ∈ u, F.IsWeakTau j a)
    {s t : σ j} (h : F.Reach j s v t) : F.Reach j s (u ++ v) t :=
  reach_append.2 ⟨s, reach_self_of_weakTau hu s, h⟩

theorem isWeakTau_of_isTau {j : ι} {l : α} (h : F.IsTau j l) : F.IsWeakTau j l :=
  fun s => (h s s).2 rfl

/-- Words over a weak τ-label `l` (weak τ outside `i`). -/
theorem weakTau_kstar {i : ι} {l : α} (hl : ∀ j ≠ i, F.IsWeakTau j l) :
    ∀ w ∈ ({[l]} : Language α)∗, ∀ a ∈ w, ∀ j ≠ i, F.IsWeakTau j a :=
  fun _ hw _ ha j hj => mem_of_mem_kstar_singleton hw ha ▸ hl j hj

variable [DecidableEq ι]

/-- **Weak baking.**  Let `K` consist of words over labels that are weak τ outside factor `i`,
and let `M` be synchronisable.  The per-factor macro with language `K M` in factor `i` and `M`
in every other factor is sound with global language `K M`. -/
theorem syncF_weakBake {i : ι} {K : Language α}
    (hK : ∀ w ∈ K, ∀ a ∈ w, ∀ j ≠ i, F.IsWeakTau j a) {M : Language α}
    (hM : F.Synchronisable M) :
    F.SyncF (fun (_ : Unit) j => if j = i then K * M else M) (fun _ => K * M) := by
  intro b s m hsm
  -- factor `i` uses `k ++ mᵢ`; split at the intermediate state `x`
  obtain ⟨wi, hwi, hri⟩ := hsm i
  have hwi : wi ∈ K * M := by simpa using hwi
  obtain ⟨k, hk, mi, hmi, rfl⟩ := Language.mem_mul.1 hwi
  obtain ⟨x, hkx, hxm⟩ := reach_append.1 hri
  -- all factors now need an `M`-word from `update s i x` to `m`
  obtain ⟨mw, hmw, hmr⟩ := hM (Function.update s i x) m fun j => by
    by_cases hj : j = i
    · subst hj; exact ⟨mi, hmi, by simpa using hxm⟩
    · obtain ⟨w, hw, hr⟩ := hsm j
      have hw : w ∈ M := by simpa [hj] using hw
      exact ⟨w, hw, by simpa [Function.update_of_ne hj] using hr⟩
  refine ⟨k ++ mw, Language.mem_mul.2 ⟨k, hk, mw, hmw, rfl⟩, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    exact reach_append.2 ⟨x, hkx, by simpa using hmr j⟩
  · exact reach_append_of_weakTau (fun a ha => hK k hk a ha j hj)
      (by simpa [Function.update_of_ne hj] using hmr j)

/-- **Weak closure.**  `l` weak τ outside `i`: the per-factor macro "`l∗` in factor `i`, nothing
elsewhere" is sound. -/
theorem syncF_weakClosure {i : ι} {l : α} (hl : ∀ j ≠ i, F.IsWeakTau j l) :
    F.SyncF (fun (_ : Unit) j => if j = i then ({[l]} : Language α)∗ * 1 else 1)
      (fun _ => ({[l]} : Language α)∗ * 1) :=
  syncF_weakBake (weakTau_kstar hl) synchronisable_one

/-- **Weak baking, then drop all original labels.**  `l` weak τ outside `i`: for every label
`l₂` add the per-factor macro `l∗ l₂` (in factor `i`) / `l₂` (elsewhere), and drop all original
labels.  Plans correspond. -/
theorem weak_bake_correspondence {i : ι} {l : α} (hl : ∀ j ≠ i, F.IsWeakTau j l) :
    let Lf : α → ι → Language α := fun l₂ j =>
      if j = i then ({[l]} : Language α)∗ * {[l₂]} else {[l₂]}
    let L : α → Language α := fun l₂ => ({[l]} : Language α)∗ * {[l₂]}
    (∀ π', ((F.extendF Lf).restrict (keepNot Set.univ)).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extendF Lf).restrict (keepNot Set.univ)).IsPlan π' ∧
      π ∈ expand L π') := by
  intro Lf L
  have hmem : ∀ d : α, [d] ∈ ({[l]} : Language α)∗ * {[d]} :=
    fun d => Language.mem_mul.2 ⟨[], Language.nil_mem_kstar _, [d], rfl, rfl⟩
  refine extendF_drop_correspondence (fun l₂ s m h => ?_) Set.univ fun d _ =>
    ⟨d, hmem d, fun j => ?_⟩
  · exact syncF_weakBake (weakTau_kstar hl) (synchronisable_singleton [l₂]) () s m h
  · show [d] ∈ (if j = i then _ else _)
    split_ifs
    · exact hmem d
    · rfl

end WeakTau

end FTS
