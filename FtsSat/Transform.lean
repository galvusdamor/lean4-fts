/-
# Macro-label transformations of factored transition systems

A *transformation* adds new labels to an FTS.  Each new label `b : β` stands for a set of label
sequences `L b : Language α` of the original task: in every factor `i`, the new label has a
transition `s →b t` iff some word `w ∈ L b` leads from `s` to `t` in factor `i`
(`FTS.extend`).

Because the product is *synchronised*, factor `i` may realise `b` by a word `w₁ ∈ L b` and
factor `j` by a different word `w₂ ∈ L b`; then the product transition of `b` does not
correspond to any single label sequence of the original task.  Hence not every `L` is
admissible.

Main definitions

* `FTS.extend F L`       : the transformed FTS over labels `α ⊕ β`.
* `FTS.expand L π'`      : the original label sequences represented by a transformed sequence
  `π'` (old labels stay, each new label `b` is replaced by some word of `L b`).
* `FTS.Sound F L`        : every plan `π'` of `F.extend L` has an expansion `π ∈ expand L π'`
  that is a plan of `F`.
* `FTS.Synchronisable F L` : the local condition on states: if each factor can go from `s i`
  to `t i` by *some* word of `L`, then *one* word of `L` does it in all factors.
* `FTS.Combinable F L`   : a state-free sufficient condition: for any choice of words
  `f i ∈ L`, one word of `L` simulates all of them (each in its own factor).
* `FTS.LocalTo F i L`    : all words of `L` behave identically in every factor `j ≠ i`.

Main results

* `FTS.isPlan_extend_of_mem_expand` : expansions of plans of `F` are plans of `F.extend L`
  (no assumption on `L`); in particular `FTS.IsPlan.extend`: plans of `F` are plans of `F.extend L`.
* `FTS.Sound.of_synchronisable`  : synchronisable languages give sound transformations, and then
  `FTS.isPlan_extend_iff`: `π'` is a plan of `F.extend L` iff some expansion is a plan of `F`.
* `FTS.sound_iff_synchronisable` : **characterisation**: `L` is sound for every choice of initial
  and goal states (i.e. for the transition structure of `F`) iff every `L b` is synchronisable.
* closure: `Synchronisable.mul` (concatenation), `synchronisable_singleton`,
  `Combinable.synchronisable`, `Combinable.mul`, `LocalTo.combinable`.
* examples: if `l` is a τ-label (self-loop on every state, nothing else) in all factors but `i`:
  - `synchronisable_kstar_of_tau`, `synchronisable_plus_of_tau`, `synchronisable_pow_of_tau`:
    `l∗`, `l⁺` (the transitive closure) and `{lⁿ | n ∈ N}` may be added;
  - `synchronisable_bake`: `l∗ l₂` may be added for every label `l₂` (baking `l` into `l₂`);
  - `synchronisable_of_words_local`: any language over labels that are τ outside `i`.
-/
import FtsSat.FTS
import Mathlib.Computability.Language

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {β : Type*} {σ : ι → Type*}

/-! ## Reachability in a factor -/

section Reach

variable (F : FTS ι α σ)

/-- `F.Reach i s w t`: the word `w` leads from `s` to `t` in factor `i`. -/
def Reach (i : ι) (s : σ i) (w : List α) (t : σ i) : Prop := t ∈ (F.factor i).evalFrom {s} w

variable {F} {i : ι}

@[simp] theorem reach_nil {s t : σ i} : F.Reach i s [] t ↔ t = s := by simp [Reach]

theorem reach_cons {s t : σ i} {a : α} {w : List α} :
    F.Reach i s (a :: w) t ↔ ∃ m, F.T i s a m ∧ F.Reach i m w t := by
  simp only [Reach, evalFrom_cons, stepSet_singleton, mem_evalFrom_iff_exists (S := (F.factor i).step s a)]

theorem reach_append {s t : σ i} {u v : List α} :
    F.Reach i s (u ++ v) t ↔ ∃ m, F.Reach i s u m ∧ F.Reach i m v t := by
  simp only [Reach, evalFrom_append, mem_evalFrom_iff_exists (S := (F.factor i).evalFrom {s} u)]

/-- Plans, phrased with `Reach`: a family of initial and a family of goal states, connected in
every factor by the word. -/
theorem isPlan_iff_reach {π : List α} :
    F.IsPlan π ↔ ∃ s t : ∀ i, σ i, (∀ i, s i ∈ (F.factor i).start) ∧
      (∀ i, t i ∈ (F.factor i).accept) ∧ ∀ i, F.Reach i (s i) π (t i) := by
  rw [isPlan_iff_forall_factor]
  simp only [Reach, mem_evalFrom_iff_nonempty_path]
  constructor
  · intro h
    choose s hs t ht hp using h
    exact ⟨s, t, hs, ht, hp⟩
  · rintro ⟨s, t, hs, ht, hp⟩ i
    exact ⟨s i, hs i, t i, ht i, hp i⟩

end Reach

/-! ## The transformation -/

section Extend

variable (F : FTS ι α σ) (L : β → Language α)

/-- The transformed FTS: the original labels `Sum.inl a` keep their transitions, the new label
`Sum.inr b` gets, in every factor, a transition `s → t` iff some word of `L b` leads from `s` to
`t` in that factor.  Initial and goal states are unchanged. -/
def extend : FTS ι (α ⊕ β) σ where
  factor i :=
    { step := fun s x => Sum.elim (fun a => (F.factor i).step s a)
        (fun b => {t | ∃ w ∈ L b, F.Reach i s w t}) x
      start := (F.factor i).start
      accept := (F.factor i).accept }

/-- The language a single transformed label stands for. -/
def letter : α ⊕ β → Language α := Sum.elim (fun a => {[a]}) L

/-- The original label sequences represented by a transformed label sequence: concatenation of
the languages of its letters. -/
def expand : List (α ⊕ β) → Language α
  | [] => 1
  | x :: π => letter L x * expand π

/-- Soundness of a transformation: every plan of the transformed task is represented by a plan
of the original task. -/
def Sound : Prop := ∀ π', (F.extend L).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π

/-- The local, synchronisation condition on a language `L` of label sequences: whenever every
factor can go from `s i` to `t i` by some word of `L` (possibly a different one per factor),
then a single word of `L` does so in all factors simultaneously. -/
def Synchronisable (L : Language α) : Prop :=
  ∀ s t : ∀ i, σ i, (∀ i, ∃ w ∈ L, F.Reach i (s i) w (t i)) → ∃ w ∈ L, ∀ i, F.Reach i (s i) w (t i)

/-- The same task with other initial and goal states. -/
def withInitGoal (S G : ∀ i, Set (σ i)) : FTS ι α σ where
  factor i := { step := (F.factor i).step, start := S i, accept := G i }

variable {F L}

@[simp] theorem extend_start (i : ι) : ((F.extend L).factor i).start = (F.factor i).start := rfl
@[simp] theorem extend_accept (i : ι) : ((F.extend L).factor i).accept = (F.factor i).accept := rfl

@[simp] theorem extend_T_inl {i : ι} {s t : σ i} {a : α} :
    (F.extend L).T i s (Sum.inl a) t ↔ F.T i s a t := Iff.rfl

@[simp] theorem extend_T_inr {i : ι} {s t : σ i} {b : β} :
    (F.extend L).T i s (Sum.inr b) t ↔ ∃ w ∈ L b, F.Reach i s w t := Iff.rfl

@[simp] theorem reach_withInitGoal {S G : ∀ i, Set (σ i)} {i : ι} {s t : σ i} {w : List α} :
    (F.withInitGoal S G).Reach i s w t ↔ F.Reach i s w t := Iff.rfl

theorem withInitGoal_self : F.withInitGoal (fun i => (F.factor i).start)
    (fun i => (F.factor i).accept) = F := rfl

@[simp] theorem expand_nil : expand L [] = 1 := rfl

theorem mem_expand_cons {x : α ⊕ β} {π' : List (α ⊕ β)} {w : List α} :
    w ∈ expand L (x :: π') ↔ ∃ u ∈ letter L x, ∃ v ∈ expand L π', u ++ v = w :=
  Language.mem_mul

/-- The new labels of `F.extend L` are simulated, in every single factor, by their expansion.
No assumption on `L` is needed for this direction. -/
theorem reach_extend_of_mem_expand {i : ι} :
    ∀ {π' : List (α ⊕ β)} {π : List α}, π ∈ expand L π' → ∀ {s t : σ i},
      F.Reach i s π t → (F.extend L).Reach i s π' t
  | [], π, h, s, t, hr => by
    rw [expand_nil, Language.mem_one] at h
    subst h; simpa using hr
  | x :: π', π, h, s, t, hr => by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_expand_cons.1 h
    obtain ⟨m, hu', hv'⟩ := reach_append.1 hr
    refine reach_cons.2 ⟨m, ?_, reach_extend_of_mem_expand hv hv'⟩
    cases x with
    | inl a =>
      have : u = [a] := hu
      subst this
      obtain ⟨m', hm', hm⟩ := reach_cons.1 hu'
      rw [reach_nil] at hm; subst hm; exact hm'
    | inr b => exact ⟨u, hu, hu'⟩

theorem isPlan_extend_of_mem_expand {π' : List (α ⊕ β)} {π : List α} (h : π ∈ expand L π')
    (hπ : F.IsPlan π) : (F.extend L).IsPlan π' := by
  rw [isPlan_iff_reach] at hπ ⊢
  obtain ⟨s, t, hs, ht, hr⟩ := hπ
  exact ⟨s, t, hs, ht, fun i => reach_extend_of_mem_expand h (hr i)⟩

theorem mem_expand_map_inl (π : List α) : π ∈ expand L (π.map Sum.inl) := by
  induction π with
  | nil => exact (Language.mem_one _).2 rfl
  | cons a π ih => exact mem_expand_cons.2 ⟨[a], rfl, π, ih, rfl⟩

/-- The "obvious" direction: plans of the original task are plans of the transformed task. -/
theorem IsPlan.extend {π : List α} (h : F.IsPlan π) : (F.extend L).IsPlan (π.map Sum.inl) :=
  isPlan_extend_of_mem_expand (mem_expand_map_inl π) h

/-- Under synchronisability, runs of the product of the transformed task are simulated by runs
of the product of the original task along a single expansion. -/
theorem exists_reach_of_reach_extend (hL : ∀ b, F.Synchronisable (L b)) :
    ∀ (π' : List (α ⊕ β)) (s t : ∀ i, σ i), (∀ i, (F.extend L).Reach i (s i) π' (t i)) →
      ∃ π ∈ expand L π', ∀ i, F.Reach i (s i) π (t i)
  | [], s, t, h => ⟨[], (Language.mem_one _).2 rfl, h⟩
  | x :: π', s, t, h => by
    choose m hm hmt using fun i => reach_cons.1 (h i)
    obtain ⟨π, hπ, hr⟩ := exists_reach_of_reach_extend hL π' m t hmt
    cases x with
    | inl a =>
      refine ⟨a :: π, mem_expand_cons.2 ⟨[a], rfl, π, hπ, rfl⟩, fun i => ?_⟩
      exact reach_cons.2 ⟨m i, hm i, hr i⟩
    | inr b =>
      obtain ⟨w, hw, hwr⟩ := hL b s m hm
      exact ⟨w ++ π, mem_expand_cons.2 ⟨w, hw, π, hπ, rfl⟩,
        fun i => reach_append.2 ⟨m i, hwr i, hr i⟩⟩

/-- **Soundness.** If every new label stands for a synchronisable language, the transformation
is sound. -/
theorem Sound.of_synchronisable (hL : ∀ b, F.Synchronisable (L b)) : F.Sound L := by
  intro π' hπ'
  rw [isPlan_iff_reach] at hπ'
  obtain ⟨s, t, hs, ht, hr⟩ := hπ'
  obtain ⟨π, hπ, hr'⟩ := exists_reach_of_reach_extend hL π' s t hr
  exact ⟨π, hπ, isPlan_iff_reach.2 ⟨s, t, hs, ht, hr'⟩⟩

/-- For a synchronisable transformation, the plans of the transformed task are exactly the
label sequences that have an expansion which is a plan of the original task. -/
theorem isPlan_extend_iff (hL : ∀ b, F.Synchronisable (L b)) {π' : List (α ⊕ β)} :
    (F.extend L).IsPlan π' ↔ ∃ π ∈ expand L π', F.IsPlan π :=
  ⟨Sound.of_synchronisable hL π', fun ⟨_, h, hπ⟩ => isPlan_extend_of_mem_expand h hπ⟩

/-- Plan existence is unchanged by a synchronisable transformation. -/
theorem exists_plan_extend_iff (hL : ∀ b, F.Synchronisable (L b)) :
    (∃ π', (F.extend L).IsPlan π') ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π', h⟩
    obtain ⟨π, -, hπ⟩ := Sound.of_synchronisable hL π' h
    exact ⟨π, hπ⟩
  · rintro ⟨π, h⟩
    exact ⟨_, h.extend⟩

/-- **Characterisation.** A transformation is sound for every choice of initial and goal states
iff each new label stands for a synchronisable language.  (Synchronisability only depends on
the transitions of the factors.) -/
theorem sound_iff_synchronisable :
    (∀ S G : ∀ i, Set (σ i), (F.withInitGoal S G).Sound L) ↔ ∀ b, F.Synchronisable (L b) := by
  constructor
  · intro h b s t hst
    have hp : ((F.withInitGoal (fun i => {s i}) (fun i => {t i})).extend L).IsPlan [Sum.inr b] :=
      isPlan_iff_reach.2 ⟨s, t, fun i => rfl, fun i => rfl, fun i =>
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
  · intro hL S G
    exact Sound.of_synchronisable (F := F.withInitGoal S G) hL

/-- Synchronisability, phrased on the synchronised product: the product transitions of the new
label are exactly the product runs of the words of `L`. -/
theorem synchronisable_iff_product {L : Language α} :
    F.Synchronisable L ↔ ∀ s t : ∀ i, σ i,
      t ∈ (F.extend (fun _ : Unit => L)).product.step s (Sum.inr ()) →
        ∃ w ∈ L, t ∈ F.product.evalFrom {s} w := by
  simp only [product, NFA.mem_sync_step, NFA.mem_sync_evalFrom_singleton]
  rfl

end Extend

/-! ## Synchronisable languages -/

section Closure

variable {F : FTS ι α σ}

theorem synchronisable_singleton (w : List α) : F.Synchronisable {w} := by
  intro s t h
  refine ⟨w, rfl, fun i => ?_⟩
  obtain ⟨w', hw', hr⟩ := h i
  rw [show w' = w from hw'] at hr
  exact hr

theorem synchronisable_one : F.Synchronisable 1 := synchronisable_singleton []

/-- Synchronisable languages are closed under concatenation. -/
theorem Synchronisable.mul {L K : Language α} (hL : F.Synchronisable L)
    (hK : F.Synchronisable K) : F.Synchronisable (L * K) := by
  intro s t h
  have h' : ∀ i, ∃ m, (∃ u ∈ L, F.Reach i (s i) u m) ∧ ∃ v ∈ K, F.Reach i m v (t i) := by
    intro i
    obtain ⟨w, hw, hr⟩ := h i
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.1 hw
    obtain ⟨m, hum, hmv⟩ := reach_append.1 hr
    exact ⟨m, ⟨u, hu, hum⟩, ⟨v, hv, hmv⟩⟩
  choose m hm1 hm2 using h'
  obtain ⟨u, hu, hur⟩ := hL s m hm1
  obtain ⟨v, hv, hvr⟩ := hK m t hm2
  exact ⟨u ++ v, Language.mem_mul.2 ⟨u, hu, v, hv, rfl⟩,
    fun i => reach_append.2 ⟨m i, hur i, hvr i⟩⟩

theorem Synchronisable.list_prod {l : List (Language α)} (h : ∀ L ∈ l, F.Synchronisable L) :
    F.Synchronisable l.prod := by
  induction l with
  | nil => exact synchronisable_one
  | cons L l ih =>
    rw [List.prod_cons]
    exact (h L (by simp)).mul (ih fun K hK => h K (by simp [hK]))

/-- Synchronisability only depends on the relations the words induce: enlarging a language by
words that are simulated by one of its words (in all factors simultaneously) preserves it. -/
theorem Synchronisable.of_subset_of_sim {L K : Language α} (hL : F.Synchronisable L)
    (hK : L ≤ K) (hsim : ∀ v ∈ K, ∃ u ∈ L, ∀ i s t, F.Reach i s v t → F.Reach i s u t) :
    F.Synchronisable K := by
  intro s t h
  refine (hL s t fun i => ?_).imp fun w ⟨hw, hr⟩ => ⟨hK hw, hr⟩
  obtain ⟨v, hv, hr⟩ := h i
  obtain ⟨u, hu, hsu⟩ := hsim v hv
  exact ⟨u, hu, hsu _ _ _ hr⟩

variable (F) in
/-- A state-free sufficient condition: any choice of words of `L`, one per factor, is simulated
(each in its own factor) by a single word of `L`. -/
def Combinable (L : Language α) : Prop :=
  ∀ f : ι → List α, (∀ i, f i ∈ L) → ∃ w ∈ L, ∀ i s t, F.Reach i s (f i) t → F.Reach i s w t

theorem Combinable.synchronisable {L : Language α} (h : F.Combinable L) : F.Synchronisable L := by
  intro s t hst
  choose f hf hr using hst
  obtain ⟨w, hw, hsim⟩ := h f hf
  exact ⟨w, hw, fun i => hsim i _ _ (hr i)⟩

theorem combinable_singleton (w : List α) : F.Combinable {w} :=
  fun f _ => ⟨w, rfl, fun i s t hr => by rwa [show f i = w from ‹∀ i, f i ∈ _› i] at hr⟩

theorem Combinable.mul {L K : Language α} (hL : F.Combinable L) (hK : F.Combinable K) :
    F.Combinable (L * K) := by
  intro f hf
  choose u hu v hv huv using fun i => Language.mem_mul.1 (hf i)
  obtain ⟨u', hu', hsu⟩ := hL u hu
  obtain ⟨v', hv', hsv⟩ := hK v hv
  refine ⟨u' ++ v', Language.mem_mul.2 ⟨u', hu', v', hv', rfl⟩, fun i s t hr => ?_⟩
  rw [← huv i] at hr
  obtain ⟨m, h1, h2⟩ := reach_append.1 hr
  exact reach_append.2 ⟨m, hsu i _ _ h1, hsv i _ _ h2⟩

variable (F) in
/-- `L` is local to factor `i`: in every other factor all words of `L` induce the same
transitions. -/
def LocalTo (i : ι) (L : Language α) : Prop :=
  ∀ j ≠ i, ∀ u ∈ L, ∀ v ∈ L, ∀ s t, F.Reach j s u t → F.Reach j s v t

theorem LocalTo.combinable {i : ι} {L : Language α} (h : F.LocalTo i L) : F.Combinable L := by
  intro f hf
  refine ⟨f i, hf i, fun j s t hr => ?_⟩
  by_cases hji : j = i
  · subst hji; exact hr
  · exact h j hji _ (hf j) _ (hf i) s t hr

theorem LocalTo.synchronisable {i : ι} {L : Language α} (h : F.LocalTo i L) :
    F.Synchronisable L :=
  h.combinable.synchronisable

/-! ## τ-labels -/

variable (F) in
/-- `l` is a τ-label of factor `j`: it induces a self-loop on every state and nothing else. -/
def IsTau (j : ι) (l : α) : Prop := ∀ s t : σ j, F.T j s l t ↔ t = s

theorem reach_of_tau {j : ι} {w : List α} (hw : ∀ a ∈ w, F.IsTau j a) {s t : σ j} :
    F.Reach j s w t ↔ t = s := by
  induction w generalizing s with
  | nil => exact reach_nil
  | cons a w ih =>
    rw [reach_cons]
    constructor
    · rintro ⟨m, hm, hr⟩
      rw [(hw a (by simp)) s m] at hm
      subst hm
      exact (ih (fun b hb => hw b (by simp [hb]))).1 hr
    · rintro rfl
      exact ⟨t, ((hw a (by simp)) t t).2 rfl, (ih (fun b hb => hw b (by simp [hb]))).2 rfl⟩

/-- Any language all of whose words only use labels that are τ outside factor `i` is local to
`i`, hence synchronisable. -/
theorem localTo_of_words {i : ι} {L : Language α}
    (h : ∀ w ∈ L, ∀ a ∈ w, ∀ j ≠ i, F.IsTau j a) : F.LocalTo i L := by
  intro j hj u hu v hv s t hr
  rw [reach_of_tau (fun a ha => h u hu a ha j hj)] at hr
  rw [reach_of_tau (fun a ha => h v hv a ha j hj)]
  exact hr

theorem synchronisable_of_words_local {i : ι} {L : Language α}
    (h : ∀ w ∈ L, ∀ a ∈ w, ∀ j ≠ i, F.IsTau j a) : F.Synchronisable L :=
  (localTo_of_words h).synchronisable

theorem mem_of_mem_kstar_singleton {l a : α} {w : List α} (hw : w ∈ ({[l]} : Language α)∗)
    (ha : a ∈ w) : a = l := by
  obtain ⟨W, rfl, hW⟩ := Language.mem_kstar.1 hw
  obtain ⟨y, hy, hay⟩ := List.mem_flatten.1 ha
  rw [show y = [l] from hW y hy] at hay
  simpa using hay

variable {i : ι} {l : α}

/-- If `l` is τ in all factors but `i`, then `l∗` may be added. -/
theorem synchronisable_kstar_of_tau (hl : ∀ j ≠ i, F.IsTau j l) :
    F.Synchronisable ({[l]} : Language α)∗ :=
  synchronisable_of_words_local fun _ hw _ ha j hj => mem_of_mem_kstar_singleton hw ha ▸ hl j hj

/-- If `l` is τ in all factors but `i`, then the transitive closure `l⁺ = l l∗` may be added. -/
theorem synchronisable_plus_of_tau (hl : ∀ j ≠ i, F.IsTau j l) :
    F.Synchronisable (({[l]} : Language α) * ({[l]} : Language α)∗) := by
  refine synchronisable_of_words_local (i := i) fun w hw a ha j hj => ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.1 hw
  rcases List.mem_append.1 ha with ha | ha
  · rw [show u = [l] from hu, List.mem_singleton] at ha
    exact ha ▸ hl j hj
  · exact mem_of_mem_kstar_singleton hv ha ▸ hl j hj

/-- If `l` is τ in all factors but `i`, then `{lⁿ | n ∈ N}` may be added, for any set `N`. -/
theorem synchronisable_pow_of_tau (hl : ∀ j ≠ i, F.IsTau j l) (N : Set ℕ) :
    F.Synchronisable {w | ∃ n ∈ N, w = List.replicate n l} :=
  synchronisable_of_words_local fun _ ⟨_, _, hw⟩ a ha j hj => by
    rw [hw, List.mem_replicate] at ha
    exact ha.2 ▸ hl j hj

/-- **Baking.** If `l` is τ in all factors but `i`, then for every label `l₂` the macro `l∗ l₂`
may be added. -/
theorem synchronisable_bake (hl : ∀ j ≠ i, F.IsTau j l) (l₂ : α) :
    F.Synchronisable (({[l]} : Language α)∗ * {[l₂]}) :=
  (synchronisable_kstar_of_tau hl).mul (synchronisable_singleton _)

/-- Baking all at once: for every label `l₂`, add `l∗ l₂` as a new label. -/
theorem sound_bake (hl : ∀ j ≠ i, F.IsTau j l) :
    F.Sound (fun l₂ : α => ({[l]} : Language α)∗ * {[l₂]}) :=
  Sound.of_synchronisable fun l₂ => synchronisable_bake hl l₂

/-! ## Counterexample: not every language is synchronisable -/

/-- Two factors, each with states `Bool`; label `true` flips factor 0 only, label `false` flips
factor 1 only.  The union `{[true], [false]}` is not synchronisable. -/
def flipFTS : FTS Bool Bool (fun _ => Bool) where
  factor i :=
    { step := fun s a => if a = i then {!s} else {s}
      start := {false}
      accept := {true} }

theorem flip_no_word {w : List Bool} (hw : w ∈ ({[true], [false]} : Language Bool)) :
    ¬ ∀ i, flipFTS.Reach i false w true := by
  intro hr
  rcases hw with rfl | rfl
  · obtain ⟨m, hm, hm'⟩ := reach_cons.1 (hr false)
    rw [reach_nil] at hm'; subst hm'
    simp [flipFTS, FTS.T] at hm
  · obtain ⟨m, hm, hm'⟩ := reach_cons.1 (hr true)
    rw [reach_nil] at hm'; subst hm'
    simp [flipFTS, FTS.T] at hm

theorem flip_reach (i : Bool) : flipFTS.Reach i false [i] true :=
  reach_cons.2 ⟨true, by cases i <;> exact rfl, reach_nil.2 rfl⟩

theorem not_synchronisable_flip :
    ¬ flipFTS.Synchronisable ({[true], [false]} : Language Bool) := by
  intro h
  obtain ⟨w, hw, hr⟩ := h (fun _ => false) (fun _ => true) (fun i =>
    ⟨[i], by cases i; exacts [Or.inr rfl, Or.inl rfl], flip_reach i⟩)
  exact flip_no_word hw hr

/-- … and indeed adding it is unsound: the new label alone is a plan, but neither expansion is
(in fact `flipFTS` has the plans `[true, false]` and `[false, true]`, but no plan of length 1). -/
theorem not_sound_flip :
    ¬ flipFTS.Sound (fun _ : Unit => ({[true], [false]} : Language Bool)) := by
  intro h
  have hp : (flipFTS.extend fun _ : Unit => ({[true], [false]} : Language Bool)).IsPlan
      [Sum.inr ()] :=
    isPlan_iff_reach.2 ⟨fun _ => false, fun _ => true, fun _ => rfl, fun _ => rfl, fun i =>
      reach_cons.2 ⟨true, ⟨[i], by cases i; exacts [Or.inr rfl, Or.inl rfl], flip_reach i⟩, reach_nil.2 rfl⟩⟩
  obtain ⟨π, hπ, hplan⟩ := h _ hp
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_expand_cons.1 hπ
  rw [expand_nil, Language.mem_one] at hv
  subst hv
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hplan
  have e1 : s = fun _ => false := funext hs
  have e2 : t = fun _ => true := funext ht
  subst e1 e2
  exact flip_no_word hu (fun i => by simpa using hr i)

end Closure

end FTS
