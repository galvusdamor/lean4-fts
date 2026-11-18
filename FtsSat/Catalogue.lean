/-
# A catalogue of sound transformations

All transformations here add new labels for synchronisable languages (hence are sound for every
choice of initial and goal states, `FTS.Sound.of_synchronisable`), except §5 which uses the
refined condition for fixed initial/goal states.  Where possible we also drop original labels.

1. **Transform, then drop – plan correspondence** (`extend_drop_correspondence`): if every
   dropped original label `d` is a one-letter word of some new label (`[d] ∈ L b`), then plans
   of the resulting task expand to plans of `F`, and every plan `π` of `F` is an expansion of a
   plan of the resulting task.
2. **The two special cases**, with correspondence:
   * `closure_correspondence`: `l` τ outside factor `i` – add `l⁺`, drop `l`;
   * `bake_correspondence`: `l` τ outside factor `i` – add `l∗ l₂` for every label `l₂`, drop
     all original labels.
   and generalisations:
   * `bake_general_correspondence`: add `P · l₂ · Q` for every label `l₂`, where `P`, `Q` are
     synchronisable and contain the empty word; drop all original labels.  Instances:
     `bake_multi_correspondence` (bake the τ-closures of local labels of *several* factors in
     front of every label), postfix baking.
3. **Idempotent closures** (`synchronisable_plus_of_idem`, `idem_closure_correspondence`): `l⁺`
   is synchronisable as soon as `l` is *idempotent* (`l l ≡ l`) outside factor `i`.  This covers
   τ-labels, labels that only have self-loops ("prevail" labels, `isIdem_of_loopOnly`), and
   precondition-free labels whose effect does not depend on the source state
   (`isIdem_of_const`).  (For such labels `l∗` is in general *not* synchronisable.)
   More generally `LocalTo.plus`: `K⁺` for a language `K` local to `i` with idempotent
   behaviour outside `i`, and `LocalTo.kstar_of_id`: `K∗` if `K` acts as the identity outside
   `i` (e.g. `[l, l⁻¹]` for a label and its inverse).
4. **Commuting labels** (`synchronisable_perm`): all orderings of a word whose labels pairwise
   commute in every factor; more generally any nonempty `Uniform` language (all words induce the
   same transitions in every factor).
5. **Goal-irrelevant factors** (`synchronisableAt_of_free`, fixed initial/goal states): factors in
   which every label is applicable everywhere and every state is a goal can be ignored when
   checking synchronisation.
-/
import FtsSat.DropAt

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {β : Type*} {σ : ι → Type*}

theorem reach_singleton {F : FTS ι α σ} {i : ι} {s t : σ i} {a : α} :
    F.Reach i s [a] t ↔ F.T i s a t := by
  rw [reach_cons]
  constructor
  · rintro ⟨m, hm, hr⟩; rw [reach_nil] at hr; subst hr; exact hm
  · intro h; exact ⟨t, h, reach_nil.2 rfl⟩

/-! ## 1. Transform, then drop: plan correspondence -/

section Correspondence

variable {F : FTS ι α σ} {L : β → Language α}

/-- The labels kept when dropping the original labels in `D`. -/
def keepNot (D : Set α) : Set (α ⊕ β) := {x | ∀ d ∈ D, x ≠ Sum.inl d}

/-- Every plan of `F` is an expansion of a plan of the transformed task in which the original
labels of `D` are not used.  No synchronisability is needed for this direction. -/
theorem exists_plan_drop_of_isPlan (D : Set α) (hD : ∀ d ∈ D, ∃ b, [d] ∈ L b) {π : List α}
    (hπ : F.IsPlan π) :
    ∃ π', ((F.extend L).restrict (keepNot D)).IsPlan π' ∧ π ∈ expand L π' := by
  -- build the transformed word letter by letter
  have key : ∀ π : List α, ∃ π' : List (α ⊕ β), Over (keepNot D) π' ∧ π ∈ expand L π' ∧
      ∀ i (s t : σ i), F.Reach i s π t → (F.extend L).Reach i s π' t := by
    intro π
    induction π with
    | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, (Language.mem_one _).2 rfl,
        fun _ _ _ h => h⟩
    | cons a π ih =>
      obtain ⟨π', hK, hexp, hr⟩ := ih
      by_cases ha : a ∈ D
      · obtain ⟨b, hb⟩ := hD a ha
        refine ⟨Sum.inr b :: π', over_cons.2 ⟨fun d _ h => Sum.inr_ne_inl h, hK⟩,
          mem_expand_cons.2 ⟨[a], hb, π, hexp, rfl⟩, fun i s t h => ?_⟩
        obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
        exact reach_cons.2 ⟨m, ⟨[a], hb, reach_singleton.2 hm⟩, hr i m t hmt⟩
      · refine ⟨Sum.inl a :: π', over_cons.2 ⟨fun d hd h => ha (Sum.inl.inj h ▸ hd), hK⟩,
          mem_expand_cons.2 ⟨[a], rfl, π, hexp, rfl⟩, fun i s t h => ?_⟩
        obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
        exact reach_cons.2 ⟨m, hm, hr i m t hmt⟩
  obtain ⟨π', hK, hexp, hr⟩ := key π
  refine ⟨π', ?_, hexp⟩
  obtain ⟨s, t, hs, ht, hst⟩ := isPlan_iff_reach.1 hπ
  exact (isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => hr i _ _ (hst i)⟩ : (F.extend L).IsPlan π').restrict hK

/-- **Transform, then drop: plan correspondence.**  Add synchronisable macros `L`, and drop the
original labels in `D`, each of which is a one-letter word of some macro.  Then the plans of the
resulting task and of `F` correspond via expansion, in both directions. -/
theorem extend_drop_correspondence (hL : ∀ b, F.Synchronisable (L b)) (D : Set α)
    (hD : ∀ d ∈ D, ∃ b, [d] ∈ L b) :
    (∀ π', ((F.extend L).restrict (keepNot D)).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot D)).IsPlan π' ∧
      π ∈ expand L π') :=
  ⟨fun π' h => Sound.of_synchronisable hL π' h.of_restrict,
   fun _ h => exists_plan_drop_of_isPlan D hD h⟩

/-- The same with the refined, exact condition for the given initial and goal states. -/
theorem extend_drop_correspondence_at (hL : F.SynchronisableAt L) (D : Set α)
    (hD : ∀ d ∈ D, ∃ b, [d] ∈ L b) :
    (∀ π', ((F.extend L).restrict (keepNot D)).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot D)).IsPlan π' ∧
      π ∈ expand L π') :=
  ⟨fun π' h => sound_iff_synchronisableAt.2 hL π' h.of_restrict,
   fun _ h => exists_plan_drop_of_isPlan D hD h⟩

end Correspondence

/-! ## 2. The special cases: closure and baking -/

section Special

variable {F : FTS ι α σ} {i : ι} {l : α}

theorem singleton_mem_plus : [l] ∈ ({[l]} : Language α) * ({[l]} : Language α)∗ :=
  Language.mem_mul.2 ⟨[l], rfl, [], Language.nil_mem_kstar _, rfl⟩

/-- **Transitive closure.**  `l` τ outside factor `i`: add `l⁺`, drop `l`. -/
theorem closure_correspondence (hl : ∀ j ≠ i, F.IsTau j l) :
    let L : Unit → Language α := fun _ => ({[l]} : Language α) * ({[l]} : Language α)∗
    (∀ π', ((F.extend L).restrict (keepNot {l})).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot {l})).IsPlan π' ∧
      π ∈ expand L π') :=
  extend_drop_correspondence (fun _ => synchronisable_plus_of_tau hl) {l}
    fun d hd => ⟨(), by rw [Set.mem_singleton_iff.1 hd]; exact singleton_mem_plus⟩

/-- **General baking.**  For synchronisable `P`, `Q` containing the empty word, add `P l₂ Q` for
every label `l₂` and drop *all* original labels: plans correspond. -/
theorem bake_general_correspondence {P Q : Language α} (hP : F.Synchronisable P)
    (hQ : F.Synchronisable Q) (hP0 : [] ∈ P) (hQ0 : [] ∈ Q) :
    let L : α → Language α := fun l₂ => P * {[l₂]} * Q
    (∀ π', ((F.extend L).restrict (keepNot Set.univ)).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot Set.univ)).IsPlan π' ∧
      π ∈ expand L π') :=
  extend_drop_correspondence (fun _ => (hP.mul (synchronisable_singleton _)).mul hQ) Set.univ
    fun d _ => ⟨d, Language.mem_mul.2 ⟨[d], Language.mem_mul.2 ⟨[], hP0, [d], rfl, rfl⟩,
      [], hQ0, by simp⟩⟩

/-- **Baking** (the special case asked for).  `l` τ outside factor `i`: add `l∗ l₂` for every
label `l₂`, drop all original labels: plans correspond. -/
theorem bake_correspondence (hl : ∀ j ≠ i, F.IsTau j l) :
    let L : α → Language α := fun l₂ => ({[l]} : Language α)∗ * {[l₂]} * 1
    (∀ π', ((F.extend L).restrict (keepNot Set.univ)).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot Set.univ)).IsPlan π' ∧
      π ∈ expand L π') :=
  bake_general_correspondence (synchronisable_kstar_of_tau hl) synchronisable_one
    (Language.nil_mem_kstar _) ((Language.mem_one _).2 rfl)

/-- Postfix baking: `l₂ l∗`. -/
theorem bake_postfix_correspondence (hl : ∀ j ≠ i, F.IsTau j l) :
    let L : α → Language α := fun l₂ => 1 * {[l₂]} * ({[l]} : Language α)∗
    (∀ π', ((F.extend L).restrict (keepNot Set.univ)).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot Set.univ)).IsPlan π' ∧
      π ∈ expand L π') :=
  bake_general_correspondence synchronisable_one (synchronisable_kstar_of_tau hl)
    ((Language.mem_one _).2 rfl) (Language.nil_mem_kstar _)

/-- Words over the labels that are τ outside factor `i`. -/
def localWords (F : FTS ι α σ) (i : ι) : Language α := {w | ∀ a ∈ w, ∀ j ≠ i, F.IsTau j a}

theorem synchronisable_localWords (i : ι) : F.Synchronisable (F.localWords i) :=
  synchronisable_of_words_local fun _ hw => hw

theorem nil_mem_list_prod {l : List (Language α)} (h : ∀ L ∈ l, [] ∈ L) : [] ∈ l.prod := by
  induction l with
  | nil => exact (Language.mem_one _).2 rfl
  | cons L l ih =>
    rw [List.prod_cons]
    exact Language.mem_mul.2 ⟨[], h L (by simp), [], ih fun K hK => h K (by simp [hK]), rfl⟩

/-- **Multi-factor baking.**  For a list of factors `is`, bake all sequences of local labels of
these factors (in the given order of factors) in front of every label, and drop all original
labels: plans correspond. -/
theorem bake_multi_correspondence (is : List ι) :
    let L : α → Language α := fun l₂ => (is.map F.localWords).prod * {[l₂]} * 1
    (∀ π', ((F.extend L).restrict (keepNot Set.univ)).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot Set.univ)).IsPlan π' ∧
      π ∈ expand L π') :=
  bake_general_correspondence
    (Synchronisable.list_prod fun K hK => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hK
      exact synchronisable_localWords j)
    synchronisable_one
    (nil_mem_list_prod fun K hK => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hK
      exact fun a ha => absurd ha List.not_mem_nil)
    ((Language.mem_one _).2 rfl)

end Special

/-! ## 3. Idempotent closures -/

section Idem

variable {F : FTS ι α σ} {i : ι}

/-- `LocalTo` gives equal relations (both directions). -/
theorem LocalTo.reach_iff {K : Language α} (h : F.LocalTo i K) {j : ι} (hj : j ≠ i)
    {u v : List α} (hu : u ∈ K) (hv : v ∈ K) {s t : σ j} :
    F.Reach j s u t ↔ F.Reach j s v t :=
  ⟨h j hj u hu v hv s t, h j hj v hv u hu s t⟩

theorem reach_append_congr_right {j : ι} {u v v' : List α}
    (h : ∀ s t : σ j, F.Reach j s v t ↔ F.Reach j s v' t) {s t : σ j} :
    F.Reach j s (u ++ v) t ↔ F.Reach j s (u ++ v') t := by
  simp only [reach_append, h]

/-- **Idempotent closure of a local language.**  If `K` is local to `i` and its (common)
behaviour outside `i` is idempotent, then `K⁺ = K K∗` is local to `i`. -/
theorem LocalTo.plus {K : Language α} (h : F.LocalTo i K)
    (hidem : ∀ j ≠ i, ∀ u ∈ K, ∀ s t : σ j, F.Reach j s (u ++ u) t ↔ F.Reach j s u t) :
    F.LocalTo i (K * K∗) := by
  -- appending a word of `K∗` to a word of `K` does not change the behaviour outside `i`
  have key : ∀ j ≠ i, ∀ u ∈ K, ∀ (Ys : List (List α)), (∀ y ∈ Ys, y ∈ K) →
      ∀ s t : σ j, F.Reach j s (u ++ Ys.flatten) t ↔ F.Reach j s u t := by
    intro j hj u hu Ys
    induction Ys generalizing u with
    | nil => intro _ s t; simp
    | cons y Ys ih =>
      intro hY s t
      have hy : y ∈ K := hY y (by simp)
      rw [List.flatten_cons, reach_append_congr_right (ih y hy fun z hz => hY z (by simp [hz])),
        reach_append_congr_right fun s t => h.reach_iff hj hy hu]
      exact hidem j hj u hu s t
  intro j hj w hw w' hw' s t hr
  obtain ⟨u, hu, x, hx, rfl⟩ := Language.mem_mul.1 hw
  obtain ⟨u', hu', x', hx', rfl⟩ := Language.mem_mul.1 hw'
  obtain ⟨Ys, rfl, hYs⟩ := Language.mem_kstar.1 hx
  obtain ⟨Ys', rfl, hYs'⟩ := Language.mem_kstar.1 hx'
  rw [key j hj u hu Ys hYs] at hr
  rw [key j hj u' hu' Ys' hYs']
  exact (h.reach_iff hj hu hu').1 hr

/-- **Identity closure of a local language.**  If every word of `K` acts as the identity outside
`i`, then `K∗` is local to `i`. -/
theorem LocalTo.kstar_of_id {K : Language α}
    (hid : ∀ j ≠ i, ∀ u ∈ K, ∀ s t : σ j, F.Reach j s u t ↔ t = s) : F.LocalTo i K∗ := by
  have key : ∀ j ≠ i, ∀ x ∈ K∗, ∀ s t : σ j, F.Reach j s x t ↔ t = s := by
    intro j hj x hx
    obtain ⟨Ys, rfl, hYs⟩ := Language.mem_kstar.1 hx
    induction Ys with
    | nil => intro s t; simp
    | cons y Ys ih =>
      intro s t
      have ih' := ih (fun z hz => hYs z (by simp [hz]))
        (Language.join_mem_kstar fun z hz => hYs z (by simp [hz]))
      have hy := hid j hj y (hYs y (by simp))
      rw [List.flatten_cons, reach_append]
      constructor
      · rintro ⟨m, h1, h2⟩
        rw [hy] at h1; rw [ih'] at h2; rw [h2, h1]
      · intro h; exact ⟨s, (hy s s).2 rfl, (ih' s t).2 h⟩
  intro j hj u hu v hv s t hr
  rw [key j hj u hu] at hr
  rw [key j hj v hv]
  exact hr

theorem localTo_singleton (w : List α) : F.LocalTo i {w} := by
  intro j _ u hu v hv s t hr
  rw [show u = w from hu] at hr
  rwa [show v = w from hv]

/-- `l` is idempotent in factor `j`: doing it twice is the same as doing it once. -/
def IsIdem (F : FTS ι α σ) (j : ι) (l : α) : Prop := ∀ s t : σ j, F.Reach j s [l, l] t ↔ F.T j s l t

/-- **Idempotent closure.**  If `l` is idempotent in all factors but `i`, then `l⁺` is
synchronisable. -/
theorem synchronisable_plus_of_idem {l : α} (hl : ∀ j ≠ i, F.IsIdem j l) :
    F.Synchronisable (({[l]} : Language α) * ({[l]} : Language α)∗) :=
  (LocalTo.plus (localTo_singleton [l]) fun j hj u hu s t => by
    rw [show u = [l] from hu, reach_singleton]; exact hl j hj s t).synchronisable

/-- τ-labels are idempotent. -/
theorem isIdem_of_tau {j : ι} {l : α} (h : F.IsTau j l) : F.IsIdem j l := by
  intro s t
  rw [reach_cons]
  simp only [reach_singleton]
  constructor
  · rintro ⟨m, h1, h2⟩
    rw [h] at h1 h2; rw [h, h2, h1]
  · intro ht
    rw [h] at ht; subst ht
    exact ⟨t, (h t t).2 rfl, (h t t).2 rfl⟩

/-- Labels with only self-loops ("prevail" labels: a precondition, no effect) are idempotent. -/
theorem isIdem_of_loopOnly {j : ι} {l : α} (h : ∀ s t : σ j, F.T j s l t → t = s) :
    F.IsIdem j l := by
  intro s t
  rw [reach_cons]
  simp only [reach_singleton]
  constructor
  · rintro ⟨m, h1, h2⟩
    have e := h _ _ h1; subst e; exact h2
  · intro ht
    have e := h _ _ ht; subst e; exact ⟨t, ht, ht⟩

/-- Labels whose successors do not depend on the source state (no precondition; e.g. an effect
assigning a fixed value) are idempotent. -/
theorem isIdem_of_const {j : ι} {l : α} (h : ∀ s s' t : σ j, F.T j s l t → F.T j s' l t) :
    F.IsIdem j l := by
  intro s t
  rw [reach_cons]
  simp only [reach_singleton]
  constructor
  · rintro ⟨m, -, h2⟩; exact h _ _ _ h2
  · intro ht; exact ⟨t, ht, h _ _ _ ht⟩

/-- **Idempotent closure, then drop `l`.** -/
theorem idem_closure_correspondence {l : α} (hl : ∀ j ≠ i, F.IsIdem j l) :
    let L : Unit → Language α := fun _ => ({[l]} : Language α) * ({[l]} : Language α)∗
    (∀ π', ((F.extend L).restrict (keepNot {l})).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot {l})).IsPlan π' ∧
      π ∈ expand L π') :=
  extend_drop_correspondence (fun _ => synchronisable_plus_of_idem hl) {l}
    fun d hd => ⟨(), by rw [Set.mem_singleton_iff.1 hd]; exact singleton_mem_plus⟩

/-- Baking an idempotent closure: `l⁺ l₂` (here the original `l₂` cannot be dropped in
general, since `l∗ l₂` is not synchronisable). -/
theorem synchronisable_bake_idem {l : α} (hl : ∀ j ≠ i, F.IsIdem j l) (l₂ : α) :
    F.Synchronisable (({[l]} : Language α) * ({[l]} : Language α)∗ * {[l₂]}) :=
  (synchronisable_plus_of_idem hl).mul (synchronisable_singleton _)

end Idem

/-! ## 4. Uniform languages and commuting labels -/

section Uniform

variable {F : FTS ι α σ}

/-- All words of `L` induce the same transitions in every factor. -/
def Uniform (F : FTS ι α σ) (L : Language α) : Prop :=
  ∀ j, ∀ u ∈ L, ∀ v ∈ L, ∀ s t : σ j, F.Reach j s u t → F.Reach j s v t

theorem Uniform.combinable {L : Language α} (h : F.Uniform L) (hne : L.Nonempty) :
    F.Combinable L := by
  intro f hf
  obtain ⟨w, hw⟩ := hne
  exact ⟨w, hw, fun j s t hr => h j _ (hf j) _ hw s t hr⟩

theorem Uniform.synchronisable {L : Language α} (h : F.Uniform L) (hne : L.Nonempty) :
    F.Synchronisable L :=
  (h.combinable hne).synchronisable

/-- Labels `a` and `b` commute in every factor. -/
def Commute (F : FTS ι α σ) (a b : α) : Prop :=
  ∀ j (s t : σ j), F.Reach j s [a, b] t ↔ F.Reach j s [b, a] t

theorem reach_perm {A : Set α} (hA : ∀ a ∈ A, ∀ b ∈ A, F.Commute a b) {u v : List α}
    (huv : u.Perm v) (hu : Over A u) {j : ι} {s t : σ j} :
    F.Reach j s u t ↔ F.Reach j s v t := by
  induction huv generalizing s t with
  | nil => rfl
  | cons x _ ih =>
    rw [over_cons] at hu
    simp only [reach_cons, ih hu.2]
  | swap x y l =>
    rw [over_cons, over_cons] at hu
    have h1 : y :: x :: l = [y, x] ++ l := rfl
    have h2 : x :: y :: l = [x, y] ++ l := rfl
    rw [h1, h2, reach_append, reach_append]
    simp only [hA y hu.1 x hu.2.1 j]
  | trans h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hu).trans (ih₂ fun a ha => hu a (h₁₂.symm.subset ha))

/-- **Commuting labels in any order.**  If the labels of `u` pairwise commute (in every factor),
then the language of all permutations of `u` is synchronisable. -/
theorem synchronisable_perm {A : Set α} (hA : ∀ a ∈ A, ∀ b ∈ A, F.Commute a b) {u : List α}
    (hu : Over A u) : F.Synchronisable {w | w.Perm u} :=
  Uniform.synchronisable (fun j v (hv : v.Perm u) w (hw : w.Perm u) s t hr => by
    have hvA : Over A v := fun a ha => hu a (hv.subset ha)
    exact (reach_perm hA (hv.trans hw.symm) hvA).1 hr) ⟨u, List.Perm.refl u⟩

/-- Labels that are τ outside two *different* factors commute.  (In factor `i` the label `b`
is τ, in factor `i'` the label `a` is τ, elsewhere both are τ.) -/
theorem commute_of_tau {a b : α} {i i' : ι} (hii' : i ≠ i') (ha : ∀ j ≠ i, F.IsTau j a)
    (hb : ∀ j ≠ i', F.IsTau j b) : F.Commute a b := by
  intro j s t
  -- a τ-letter can be removed from either end
  have left : ∀ {x : α} {w : List α} {s t : σ j}, F.IsTau j x →
      (F.Reach j s (x :: w) t ↔ F.Reach j s w t) := by
    intro x w s t hx
    rw [reach_cons]
    constructor
    · rintro ⟨m, h1, h2⟩; rw [hx] at h1; subst h1; exact h2
    · intro h; exact ⟨s, (hx s s).2 rfl, h⟩
  have right : ∀ {x y : α} {s t : σ j}, F.IsTau j x →
      (F.Reach j s [y, x] t ↔ F.Reach j s [y] t) := by
    intro x y s t hx
    rw [show [y, x] = [y] ++ [x] from rfl, reach_append]
    constructor
    · rintro ⟨m, h1, h2⟩; rw [reach_singleton, hx] at h2; subst h2; exact h1
    · intro h; exact ⟨t, h, reach_singleton.2 ((hx t t).2 rfl)⟩
  have hab : ∀ x y : α, F.IsTau j x ∨ F.IsTau j y →
      (F.Reach j s [x, y] t ↔ F.Reach j s [y, x] t) := by
    intro x y hxy
    rcases hxy with hx | hy
    · rw [left hx, right hx]
    · rw [right hy, left hy]
  by_cases hj : j = i
  · subst hj; exact hab a b (Or.inr (hb j hii'))
  · exact hab a b (Or.inl (ha j hj))

end Uniform

/-! ## 5. Goal-irrelevant factors (fixed initial and goal states) -/

section Free

variable {F : FTS ι α σ} {L : β → Language α}

theorem exists_reach_of_total {j : ι} (htot : ∀ (s : σ j) a, ∃ t, F.T j s a t) :
    ∀ (w : List α) (s : σ j), ∃ t, F.Reach j s w t
  | [], s => ⟨s, reach_nil.2 rfl⟩
  | a :: w, s => by
    obtain ⟨m, hm⟩ := htot s a
    obtain ⟨t, ht⟩ := exists_reach_of_total htot w m
    exact ⟨t, reach_cons.2 ⟨m, hm, ht⟩⟩

/-- **Goal-irrelevant factors.**  Let `J` be a set of factors in which every label is
applicable in every state and every state is a goal state, and let all `L b` be nonempty.
Then for the given initial and goal states it suffices that `L` is synchronisable on the
factors *outside* `J`. -/
theorem synchronisableAt_of_free (J : Set ι)
    (htot : ∀ j ∈ J, ∀ (s : σ j) a, ∃ t, F.T j s a t)
    (hgoal : ∀ j ∈ J, ∀ s : σ j, s ∈ (F.factor j).accept) (hne : ∀ b, (L b).Nonempty)
    (hsync : ∀ b (s m : ∀ i, σ i), (∀ i ∉ J, ∃ w ∈ L b, F.Reach i (s i) w (m i)) →
      ∃ w ∈ L b, ∀ i ∉ J, F.Reach i (s i) w (m i)) :
    F.SynchronisableAt L := by
  classical
  have htot' : ∀ j ∈ J, ∀ (s : σ j) x, ∃ t, (F.extend L).T j s x t := by
    intro j hj s x
    cases x with
    | inl a => exact htot j hj s a
    | inr b =>
      obtain ⟨w, hw⟩ := hne b
      obtain ⟨t, ht⟩ := exists_reach_of_total (htot j hj) w s
      exact ⟨t, w, hw, ht⟩
  intro b p s m v hs hm hmv
  obtain ⟨g, hg, hr⟩ := hmv
  obtain ⟨w, hw, hwr⟩ := hsync b s m fun i _ => hm i
  have e1 := fun j (hj : j ∈ J) => exists_reach_of_total (htot j hj) w (s j)
  let t : ∀ i, σ i := fun i => if h : i ∈ J then (e1 i h).choose else m i
  have e2 := fun j (hj : j ∈ J) => exists_reach_of_total (htot' j hj) v (t j)
  let g' : ∀ i, σ i := fun i => if h : i ∈ J then (e2 i h).choose else g i
  refine ⟨s, hs, w, hw, t, fun i => ?_, g', fun i => ?_, fun i => ?_⟩
  · by_cases h : i ∈ J
    · simp only [t, h, dite_true]; exact (e1 i h).choose_spec
    · simp only [t, h, dite_false]; exact hwr i h
  · by_cases h : i ∈ J
    · exact hgoal i h _
    · simp only [g', h, dite_false]; exact hg i
  · by_cases h : i ∈ J
    · simp only [g', h, dite_true]; exact (e2 i h).choose_spec
    · simp only [g', t, h, dite_false]; exact hr i

end Free

/-! ## 6. Label reduction (merge-and-shrink) -/

section LabelReduction

variable {F : FTS ι α σ}

/-- The macro consisting of the one-letter words of a set of labels. -/
def letters (A : Set α) : Language α := {w | ∃ a ∈ A, w = [a]}

/-- Labels with the same transitions in all factors but `i` form a language local to `i`. -/
theorem localTo_letters {i : ι} {A : Set α}
    (h : ∀ j ≠ i, ∀ a ∈ A, ∀ a' ∈ A, ∀ s t : σ j, F.T j s a t → F.T j s a' t) :
    F.LocalTo i (letters A) := by
  rintro j hj _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ s t hr
  exact reach_singleton.2 (h j hj a ha a' ha' s t (reach_singleton.1 hr))

/-- **Label reduction.**  Let `A b` (for `b : β`) be sets of labels such that the labels in
`A b` are locally equivalent in all factors but `owner b` (the condition of exact label reduction
in merge-and-shrink).  Replace every class `A b` by one new label and drop all labels of the
classes: plans correspond. -/
theorem label_reduction_correspondence (A : β → Set α) (owner : β → ι)
    (h : ∀ b, ∀ j ≠ owner b, ∀ a ∈ A b, ∀ a' ∈ A b, ∀ s t : σ j, F.T j s a t → F.T j s a' t) :
    let L : β → Language α := fun b => letters (A b)
    let D : Set α := {a | ∃ b, a ∈ A b}
    (∀ π', ((F.extend L).restrict (keepNot D)).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot D)).IsPlan π' ∧
      π ∈ expand L π') :=
  extend_drop_correspondence (fun b => (localTo_letters (h b)).synchronisable) _
    fun _ ⟨b, hb⟩ => ⟨b, _, hb, rfl⟩

end LabelReduction

end FTS
