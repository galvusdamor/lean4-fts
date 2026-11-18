/-
# Dropping labels: exact characterisation for fixed initial and goal states

We keep the labels of `K` and drop the others.  A plan `π` of `F` is *replaced* by a plan `π'`
if `π'` arises from `π` by keeping every kept label and replacing every dropped label by a word
over `K` (`π' ∈ subst (repl K) π`, with `repl K a = {[a]} ∪ (if a ∉ K: all K-words)`).

* `FTS.DropSound F K` : every plan of `F` has a replacement that is a plan using only `K`.
* `FTS.DroppableAt F K` : the local condition.  Let `s` be reached from an initial state by a
  `K`-word `p`, let `s →d m` be a product transition of a dropped label, and let the (original)
  word `v` lead from `m` to a goal.  Then some state `s'` reached by the same `p` has a `K`-word
  `w` to a state `t` from which some replacement `v'` of `v` leads to a goal.  (The replacement
  `v'` may keep dropped labels; they are handled later.)

* `FTS.dropSound_iff_droppableAt` : **exact characterisation**: `DropSound ↔ DroppableAt`.
* `FTS.DroppableAt.of_cover` : the contextual cover condition of `FTS.Drop` implies it, and
  hence also the factored (synchronisable cover) condition does (`DroppableAt.of_sync_cover`).
* `FTS.exists_plan_restrict_iff_of_droppableAt` : plan existence is preserved.
-/
import FtsSat.TransformAt

namespace FTS

open NFA

variable {ι : Type*} {α : Type*} {σ : ι → Type*}

/-! ## Replacements -/

section Repl

variable {K : Set α}

/-- Admissible replacements of a label: itself, or, if it is dropped, any `K`-word. -/
def repl (K : Set α) (a : α) : Language α := {w | w = [a] ∨ (a ∉ K ∧ Over K w)}

theorem self_mem_repl (a : α) : [a] ∈ repl K a := Or.inl rfl

theorem mem_subst_append {W : α → Language α} {u v x : List α} :
    x ∈ subst W (u ++ v) ↔ ∃ a ∈ subst W u, ∃ b ∈ subst W v, a ++ b = x := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append, subst_nil, Language.mem_one]
    exact ⟨fun h => ⟨[], rfl, x, h, rfl⟩, by rintro ⟨_, rfl, b, hb, rfl⟩; exact hb⟩
  | cons c u ih =>
    rw [List.cons_append, mem_subst_cons]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := ih.1 hz
      exact ⟨y ++ a, mem_subst_cons.2 ⟨y, hy, a, ha, rfl⟩, b, hb, by simp⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨y, hy, a', ha', rfl⟩ := mem_subst_cons.1 ha
      exact ⟨y, hy, a' ++ b, ih.2 ⟨a', ha', b, hb, rfl⟩, by simp⟩

theorem self_mem_subst (u : List α) : u ∈ subst (repl K) u := by
  induction u with
  | nil => exact (Language.mem_one _).2 rfl
  | cons a u ih => exact mem_subst_cons.2 ⟨[a], self_mem_repl a, u, ih, rfl⟩

theorem eq_of_mem_subst_of_over {u y : List α} (hu : Over K u) (hy : y ∈ subst (repl K) u) :
    y = u := by
  induction u generalizing y with
  | nil => exact (Language.mem_one _).1 hy
  | cons a u ih =>
    rw [over_cons] at hu
    obtain ⟨c, hc, y', hy', rfl⟩ := mem_subst_cons.1 hy
    rcases hc with rfl | ⟨ha, -⟩
    · rw [ih hu.2 hy']; rfl
    · exact absurd hu.1 ha

theorem mem_repl_of_mem_subst_singleton {a : α} {y : List α}
    (hy : y ∈ subst (repl K) [a]) : y ∈ repl K a := by
  obtain ⟨c, hc, y', hy', rfl⟩ := mem_subst_cons.1 hy
  rw [subst_nil, Language.mem_one] at hy'
  subst hy'
  simpa using hc

/-- Replacing twice is replacing once. -/
theorem subst_trans {v x y : List α} (hx : x ∈ subst (repl K) v) (hy : y ∈ subst (repl K) x) :
    y ∈ subst (repl K) v := by
  induction v generalizing x y with
  | nil =>
    rw [subst_nil, Language.mem_one] at hx; subst hx
    exact hy
  | cons a v ih =>
    obtain ⟨u, hu, x', hx', rfl⟩ := mem_subst_cons.1 hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := mem_subst_append.1 hy
    refine mem_subst_cons.2 ⟨y₁, ?_, y₂, ih hx' hy₂, rfl⟩
    rcases hu with rfl | ⟨ha, huK⟩
    · exact mem_repl_of_mem_subst_singleton hy₁
    · rw [eq_of_mem_subst_of_over huK hy₁]; exact Or.inr ⟨ha, huK⟩

open Classical in
/-- Number of dropped labels in a word. -/
noncomputable def dcount (K : Set α) : List α → ℕ
  | [] => 0
  | a :: v => (if a ∈ K then 0 else 1) + dcount K v

theorem dcount_cons_of_mem {a : α} {v : List α} (ha : a ∈ K) : dcount K (a :: v) = dcount K v := by
  simp [dcount, ha]

theorem dcount_cons_of_not_mem {a : α} {v : List α} (ha : a ∉ K) :
    dcount K (a :: v) = dcount K v + 1 := by
  simp [dcount, ha, Nat.add_comm]

theorem dcount_append (u v : List α) : dcount K (u ++ v) = dcount K u + dcount K v := by
  induction u with
  | nil => simp [dcount]
  | cons a u ih => simp only [List.cons_append, dcount, ih, Nat.add_assoc]

theorem dcount_of_over {u : List α} (hu : Over K u) : dcount K u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [over_cons] at hu
    rw [dcount_cons_of_mem hu.1, ih hu.2]

theorem dcount_le_of_mem_subst {v x : List α} (hx : x ∈ subst (repl K) v) :
    dcount K x ≤ dcount K v := by
  induction v generalizing x with
  | nil => rw [subst_nil, Language.mem_one] at hx; subst hx; exact le_rfl
  | cons a v ih =>
    obtain ⟨u, hu, x', hx', rfl⟩ := mem_subst_cons.1 hx
    rw [dcount_append]
    have : dcount K (a :: v) = dcount K [a] + dcount K v := by
      rw [← dcount_append]; rfl
    rw [this]
    refine Nat.add_le_add ?_ (ih hx')
    rcases hu with rfl | ⟨-, huK⟩
    · exact le_rfl
    · rw [dcount_of_over huK]; exact Nat.zero_le _

end Repl

/-! ## The exact condition -/

section DropAt

variable {F : FTS ι α σ} {K : Set α}

variable (F K) in
/-- Dropping all labels outside `K` is sound: every plan has a replacement that is a plan over
`K`. -/
def DropSound : Prop :=
  ∀ π, F.IsPlan π → ∃ π' ∈ subst (repl K) π, Over K π' ∧ F.IsPlan π'

variable (F K) in
/-- The local condition for dropping, relative to the initial and goal states of `F`. -/
def DroppableAt : Prop :=
  ∀ d ∉ K, ∀ (p : List α) (s m : ∀ i, σ i) (v : List α), Over K p → F.ReachBy p s →
    (∀ i, F.T i (s i) d (m i)) → F.AccFrom m v →
      ∃ s', F.ReachBy p s' ∧ ∃ w, Over K w ∧ ∃ t, F.PReach s' w t ∧
        ∃ v' ∈ subst (repl K) v, F.AccFrom t v'

/-- The induction behind sufficiency: by the number of dropped labels in the remaining suffix,
then along the suffix. -/
theorem exists_replacement_of_droppableAt (h : F.DroppableAt K) :
    ∀ (n : ℕ) (v : List α), dcount K v ≤ n → ∀ (q p : List α) (s : ∀ i, σ i),
      p ∈ subst (repl K) q → Over K p → F.ReachBy p s → F.AccFrom s v →
        ∃ π' ∈ subst (repl K) (q ++ v), Over K π' ∧ F.IsPlan π' := by
  intro n
  induction n with
  | zero => ?_
  | succ n ihn => ?_
  all_goals
    intro v
    induction v with
    | nil =>
      intro _ q p s hpq hp hs hv
      obtain ⟨s₀, hs₀, hr⟩ := hs
      exact ⟨p, by simpa using hpq, hp, isPlan_iff_pReach.2 ⟨s₀, s, hs₀, accFrom_nil.1 hv, hr⟩⟩
    | cons a v ihv =>
      intro hn q p s hpq hp hs hv
      obtain ⟨m, hm, hmv⟩ := accFrom_cons.1 hv
      by_cases ha : a ∈ K
      · -- kept label: keep it
        rw [dcount_cons_of_mem ha] at hn
        obtain ⟨π', hπ', h1, h2⟩ := ihv hn (q ++ [a]) (p ++ [a]) m
          (mem_subst_append.2 ⟨p, hpq, [a], self_mem_subst [a], rfl⟩)
          (over_append.2 ⟨hp, by simpa [Over] using ha⟩) (hs.snoc (pReach_singleton.2 hm)) hmv
        exact ⟨π', by simpa using hπ', h1, h2⟩
      · -- dropped label: use the condition
        rw [dcount_cons_of_not_mem ha] at hn
        first
        | omega
        | obtain ⟨s', hs', w, hw, t, hwt, v', hv', htv⟩ := h a ha p s m v hp hs hm hmv
          have hn' : dcount K v' ≤ n := (dcount_le_of_mem_subst hv').trans (by omega)
          obtain ⟨π', hπ', h1, h2⟩ := ihn v' hn' (q ++ [a]) (p ++ w) t
            (mem_subst_append.2 ⟨p, hpq, w, mem_subst_cons.2 ⟨w, Or.inr ⟨ha, hw⟩, [],
              (Language.mem_one _).2 rfl, by simp⟩, rfl⟩)
            (over_append.2 ⟨hp, hw⟩) (hs'.snoc hwt) htv
          obtain ⟨x, hx, y, hy, rfl⟩ := mem_subst_append.1 hπ'
          refine ⟨x ++ y, ?_, h1, h2⟩
          have : q ++ a :: v = (q ++ [a]) ++ v := by simp
          rw [this]
          exact mem_subst_append.2 ⟨x, hx, y, subst_trans hv' hy, rfl⟩

/-- **Exact characterisation of sound dropping, for fixed initial and goal states.** -/
theorem dropSound_iff_droppableAt : F.DropSound K ↔ F.DroppableAt K := by
  constructor
  · intro hS d hd p s m v hp hs hm hmv
    obtain ⟨s₀, hs₀, hr⟩ := hs
    obtain ⟨g, hg, hmg⟩ := hmv
    have hplan : F.IsPlan (p ++ d :: v) :=
      isPlan_iff_pReach.2 ⟨s₀, g, hs₀, hg, pReach_append.2 ⟨s, hr, pReach_cons.2 ⟨m, hm, hmg⟩⟩⟩
    obtain ⟨π', hπ', hK, hplan'⟩ := hS _ hplan
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_subst_append.1 hπ'
    rw [eq_of_mem_subst_of_over hp hx] at hK hplan'
    obtain ⟨w, hw, v', hv', rfl⟩ := mem_subst_cons.1 hy
    have hwK : Over K w := (over_append.1 (over_append.1 hK).2).1
    obtain ⟨s₀', g', hs₀', hg', hr'⟩ := isPlan_iff_pReach.1 hplan'
    obtain ⟨s', hps', hr''⟩ := pReach_append.1 hr'
    obtain ⟨t, hwt, htg⟩ := pReach_append.1 hr''
    exact ⟨s', ⟨s₀', hs₀', hps'⟩, w, hwK, t, hwt, v', hv', g', hg', htg⟩
  · intro h π hπ
    obtain ⟨s₀, hs₀, hv⟩ := isPlan_iff_accFrom.1 hπ
    simpa using exists_replacement_of_droppableAt h _ π le_rfl [] [] s₀
      ((Language.mem_one _).2 rfl) (fun _ h => absurd h List.not_mem_nil)
      ⟨s₀, hs₀, pReach_refl _⟩ hv

theorem exists_plan_restrict_iff_of_droppableAt (h : F.DroppableAt K) :
    (∃ π, (F.restrict K).IsPlan π) ↔ ∃ π, F.IsPlan π := by
  constructor
  · rintro ⟨π, h⟩; exact ⟨π, h.of_restrict⟩
  · rintro ⟨π, hπ⟩
    obtain ⟨π', -, hK, h'⟩ := dropSound_iff_droppableAt.2 h π hπ
    exact ⟨π', h'.restrict hK⟩

/-! ## Sufficient conditions -/

/-- The contextual cover condition implies the exact condition. -/
theorem DroppableAt.of_cover
    (hcov : ∀ d ∉ K, ∀ s m : ∀ i, σ i, F.ReachableOver K s → F.CoReachable m →
      (∀ i, F.T i (s i) d (m i)) → ∃ w, Over K w ∧ F.PReach s w m) : F.DroppableAt K := by
  intro d hd p s m v hp hs hm hmv
  obtain ⟨g, hg, hr⟩ := hmv
  obtain ⟨s₀, hs₀, hps⟩ := hs
  obtain ⟨w, hw, hwr⟩ := hcov d hd s m ⟨s₀, hs₀, p, hp, hps⟩ ⟨g, hg, v, hr⟩ hm
  exact ⟨s, ⟨s₀, hs₀, hps⟩, w, hw, m, hwr, v, self_mem_subst v, g, hg, hr⟩

/-- The factored condition (covering by synchronisable languages of `K`-words) implies the
exact condition. -/
theorem DroppableAt.of_sync_cover (W : α → Language α)
    (hW : ∀ d ∉ K, ∀ w ∈ W d, Over K w) (hsync : ∀ d ∉ K, F.Synchronisable (W d))
    (hcov : ∀ d ∉ K, F.Covers (W d) d) : F.DroppableAt K :=
  .of_cover fun d hd s m _ _ hsm => by
    obtain ⟨w, hw, hr⟩ := hsync d hd s m fun i => hcov d hd i _ _ (hsm i)
    exact ⟨w, hW d hd w hw, hr⟩

/-- A dropped label that is dead in some factor (no transitions at all) can always be
dropped. -/
theorem DroppableAt.of_dead (hdead : ∀ d ∉ K, ∃ j, ∀ s t : σ j, ¬ F.T j s d t) :
    F.DroppableAt K := by
  intro d hd _ s m _ _ _ hm _
  obtain ⟨j, hj⟩ := hdead d hd
  exact absurd (hm j) (hj _ _)

end DropAt

end FTS
