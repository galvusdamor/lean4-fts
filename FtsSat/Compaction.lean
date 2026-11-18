/-
# Compaction: forced successors and fixed-word macros

Transformations that shorten plans (the horizon) rather than merely adding alternatives.

* **Forced successors** (`Forced`, `Forced.rearrange`, `forced_contraction_correspondence`):
  if after `k` the task is in a region `P` that is not a goal region and that only `l` can
  leave, and `l` can be moved forward over every other label that may fire inside `P`, then
  every plan can be rearranged (a permutation, same end state) so that every `k` is immediately
  followed by `l`.  Hence `k` can be *replaced* by the macro `k l`: the transformed task has a
  plan with `|π| - #k(π)` labels whenever the original task has a plan `π`.
  All conditions are relative to an inductive invariant `Inv` (e.g. pairwise co-reachability).
* `forced_of_factor`: a sufficient condition that can be checked factor by factor (one home
  factor `j`, commutation with `l` only at states that are co-reachable with the `k`-targets).
* **Fixed-word macros** (`isPlan_extend_words`, `hasExStepPlan_extend_words`): adding macros for
  fixed words is always sound and complete, and a plan that splits into macro words and single
  labels gives a plan with one label per block, and an `∃`-step plan whose makespan is the
  number of increasing runs of the blocks.
-/
import FtsSat.OpenQuestions

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {β : Type*} {σ : ι → Type*}

/-! ## Forced successors -/

section Forced

variable {F : FTS ι α σ}

/-- Every occurrence of `k` is immediately followed by `l`. -/
def KFollow (k l : α) : List α → Prop
  | [] => True
  | a :: π => (a = k → π.head? = some l) ∧ KFollow k l π

/-- `k` is forced to be followed by `l`: relative to the inductive invariant `Inv`, after `k` the
task is in the region `P`; `P` contains no goal state and is left only by `l`; and `l` can be
moved forward over any other label that fires inside `P`. -/
structure Forced (F : FTS ι α σ) (Inv P : (∀ i, σ i) → Prop) (k l : α) : Prop where
  init : ∀ s, (∀ i, s i ∈ (F.factor i).start) → Inv s
  inv : ∀ a x y, Inv x → F.PReach x [a] y → Inv y
  after : ∀ s x, Inv s → F.PReach s [k] x → P x
  nogoal : ∀ x, Inv x → P x → ¬ ∀ i, x i ∈ (F.factor i).accept
  stay : ∀ c, c ≠ l → ∀ x y, Inv x → P x → F.PReach x [c] y → P y
  swap : ∀ c, c ≠ l → ∀ x y z, Inv x → P x → F.PReach x [c] y → F.PReach y [l] z →
    ∃ y', F.PReach x [l] y' ∧ F.PReach y' [c] z

variable {Inv P : (∀ i, σ i) → Prop} {k l : α}

theorem Forced.inv_reach (h : F.Forced Inv P k l) :
    ∀ {w : List α} {x y : ∀ i, σ i}, Inv x → F.PReach x w y → Inv y
  | [], x, y, hx, hr => by rw [pReach_nil] at hr; exact hr ▸ hx
  | a :: w, x, y, hx, hr => by
    obtain ⟨m, hm, hmy⟩ := pReach_cons.1 hr
    exact h.inv_reach (h.inv a x m hx (pReach_singleton.2 hm)) hmy

/-- Inside `P`, a goal can only be reached by using `l`. -/
theorem Forced.mem_of_goal (h : F.Forced Inv P k l) :
    ∀ {ρ : List α} {x t : ∀ i, σ i}, Inv x → P x → F.PReach x ρ t →
      (∀ i, t i ∈ (F.factor i).accept) → l ∈ ρ
  | [], x, t, hx, hP, hr, ht => by
    rw [pReach_nil] at hr; subst hr; exact absurd ht (h.nogoal _ hx hP)
  | c :: ρ, x, t, hx, hP, hr, ht => by
    by_cases hc : c = l
    · subst hc; simp
    · obtain ⟨m, hm, hmt⟩ := pReach_cons.1 hr
      have hm' := pReach_singleton.2 hm
      exact List.mem_cons_of_mem _
        (h.mem_of_goal (h.inv c x m hx hm') (h.stay c hc x m hx hP hm') hmt ht)

theorem exists_first_split {l : α} :
    ∀ {ρ : List α}, l ∈ ρ → ∃ v₁ v₂, ρ = v₁ ++ l :: v₂ ∧ l ∉ v₁
  | [], hl => by simp at hl
  | c :: ρ, hl => by
    by_cases hc : c = l
    · exact ⟨[], ρ, by rw [hc]; rfl, by simp⟩
    · have : l ∈ ρ := by
        rcases List.mem_cons.1 hl with e | e
        · exact absurd e.symm hc
        · exact e
      obtain ⟨v₁, v₂, rfl, hv⟩ := exists_first_split this
      exact ⟨c :: v₁, v₂, rfl, by
        simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hc, hv⟩⟩

/-- `l` moves forward over a whole block of other labels. -/
theorem Forced.swap_list (h : F.Forced Inv P k l) :
    ∀ {v : List α} {x y z : ∀ i, σ i}, Inv x → P x → l ∉ v → F.PReach x v y →
      F.PReach y [l] z → ∃ y', F.PReach x [l] y' ∧ F.PReach y' v z
  | [], x, y, z, _, _, _, hr, hl => by
    rw [pReach_nil] at hr; subst hr; exact ⟨z, hl, pReach_refl _⟩
  | c :: v, x, y, z, hx, hP, hv, hr, hl => by
    simp only [List.mem_cons, not_or] at hv
    obtain ⟨m, hm, hmy⟩ := pReach_cons.1 hr
    have hm' := pReach_singleton.2 hm
    have hc : c ≠ l := Ne.symm hv.1
    obtain ⟨y₁, hy₁, hy₁z⟩ := h.swap_list (h.inv c x m hx hm') (h.stay c hc x m hx hP hm')
      hv.2 hmy hl
    obtain ⟨y', hy', hy'c⟩ := h.swap c hc x m y₁ hx hP hm' hy₁
    exact ⟨y', hy', pReach_cons.2 ⟨y₁, pReach_singleton.1 hy'c, hy₁z⟩⟩

/-- **Forced successors: rearrangement.**  Every path to a goal can be permuted, keeping its
end state, so that every `k` is immediately followed by `l`. -/
theorem Forced.rearrange (h : F.Forced Inv P k l) (hkl : k ≠ l) :
    ∀ (n : ℕ) (π : List α) (s t : ∀ i, σ i), π.length = n → Inv s → F.PReach s π t →
      (∀ i, t i ∈ (F.factor i).accept) →
      ∃ π', π'.Perm π ∧ KFollow k l π' ∧ F.PReach s π' t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro π s t hn hs hr ht
  cases π with
  | nil => exact ⟨[], List.Perm.refl _, trivial, hr⟩
  | cons a ρ =>
    obtain ⟨x, hx, hxt⟩ := pReach_cons.1 hr
    have hx' := pReach_singleton.2 hx
    have hInvx := h.inv a s x hs hx'
    by_cases ha : a = k
    · subst ha
      have hP := h.after s x hs hx'
      obtain ⟨v₁, v₂, rfl, hv₁⟩ := exists_first_split (h.mem_of_goal hInvx hP hxt ht)
      obtain ⟨y, hy, hyt⟩ := pReach_append.1 hxt
      obtain ⟨y₂, hy₂, hy₂t⟩ := pReach_cons.1 hyt
      obtain ⟨y', hy', hy'y₂⟩ := h.swap_list hInvx hP hv₁ hy (pReach_singleton.2 hy₂)
      have hr' : F.PReach y' (v₁ ++ v₂) t := pReach_append.2 ⟨y₂, hy'y₂, hy₂t⟩
      have hlen : (v₁ ++ v₂).length < n := by
        rw [← hn]; simp only [List.length_cons, List.length_append]; omega
      obtain ⟨ρ', hperm, hK, hρ'⟩ := ih _ hlen _ y' t rfl
        (h.inv l x y' hInvx hy') hr' ht
      refine ⟨a :: l :: ρ', ?_, ⟨fun _ => rfl, fun e => absurd e.symm hkl, hK⟩, ?_⟩
      · exact List.Perm.cons _ ((List.Perm.cons _ hperm).trans List.perm_middle.symm)
      · exact pReach_cons.2 ⟨x, hx, pReach_cons.2 ⟨y', pReach_singleton.1 hy', hρ'⟩⟩
    · have hlen : ρ.length < n := by rw [← hn]; simp
      obtain ⟨ρ', hperm, hK, hρ'⟩ := ih _ hlen ρ x t rfl hInvx hxt ht
      exact ⟨a :: ρ', hperm.cons _, ⟨fun e => absurd e ha, hK⟩, pReach_cons.2 ⟨x, hx, hρ'⟩⟩

/-- Plan version of the rearrangement. -/
theorem Forced.exists_plan (h : F.Forced Inv P k l) (hkl : k ≠ l) {π : List α}
    (hπ : F.IsPlan π) : ∃ π', π'.Perm π ∧ KFollow k l π' ∧ F.IsPlan π' := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_pReach.1 hπ
  obtain ⟨π', hp, hK, hr'⟩ := h.rearrange hkl _ π s t rfl (h.init s hs) hr ht
  exact ⟨π', hp, hK, isPlan_iff_pReach.2 ⟨s, t, hs, ht, hr'⟩⟩

/-! ### Contraction -/

variable [DecidableEq α]

/-- Replace every adjacent pair `k l` by the macro label. -/
def contract (k l : α) : List α → List (α ⊕ Unit)
  | [] => []
  | [a] => [Sum.inl a]
  | a :: b :: π => if a = k ∧ b = l then Sum.inr () :: contract k l π
      else Sum.inl a :: contract k l (b :: π)

/-- The macro language of the contraction. -/
def pairL (k l : α) : Unit → Language α := fun _ => {[k, l]}

theorem mem_expand_contract (k l : α) :
    ∀ π : List α, π ∈ expand (pairL k l) (contract k l π)
  | [] => (Language.mem_one _).2 rfl
  | [a] => mem_expand_cons.2 ⟨[a], rfl, [], (Language.mem_one _).2 rfl, rfl⟩
  | a :: b :: π => by
    unfold contract
    split_ifs with hab
    · obtain ⟨rfl, rfl⟩ := hab
      exact mem_expand_cons.2 ⟨[a, b], rfl, π, mem_expand_contract _ _ π, rfl⟩
    · exact mem_expand_cons.2 ⟨[a], rfl, b :: π, mem_expand_contract k l (b :: π), rfl⟩

omit [DecidableEq α] in
theorem inl_mem_keepNot {a k : α} (h : a ≠ k) : (Sum.inl a : α ⊕ β) ∈ keepNot {k} := by
  intro d hd e
  rw [Set.mem_singleton_iff] at hd
  exact h (hd ▸ Sum.inl.inj e)

omit [DecidableEq α] in
theorem inr_mem_keepNot {b : β} {k : α} : (Sum.inr b : α ⊕ β) ∈ keepNot {k} :=
  fun _ _ e => Sum.inr_ne_inl e

theorem over_contract (k l : α) :
    ∀ π : List α, KFollow k l π → Over (keepNot {k}) (contract k l π)
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | [a], hK => by
    have ha : a ≠ k := fun e => by simpa using hK.1 e
    intro x hx
    simp only [contract, List.mem_singleton] at hx
    subst hx
    exact inl_mem_keepNot ha
  | a :: b :: π, hK => by
    unfold contract
    split_ifs with hab
    · exact over_cons.2 ⟨inr_mem_keepNot, over_contract k l π hK.2.2⟩
    · have ha : a ≠ k := fun e => hab ⟨e, by simpa using hK.1 e⟩
      exact over_cons.2 ⟨inl_mem_keepNot ha, over_contract k l (b :: π) hK.2⟩

theorem length_contract (k l : α) (hkl : k ≠ l) :
    ∀ π : List α, KFollow k l π → (contract k l π).length + π.count k = π.length
  | [], _ => rfl
  | [a], hK => by
    have ha : a ≠ k := fun e => by simpa using hK.1 e
    simp [contract, ha]
  | a :: b :: π, hK => by
    unfold contract
    split_ifs with hab
    · obtain ⟨rfl, rfl⟩ := hab
      have := length_contract a b hkl π hK.2.2
      simp only [List.length_cons, List.count_cons, beq_self_eq_true, ite_true,
        beq_iff_eq, Ne.symm hkl, ite_false] at this ⊢
      omega
    · have ha : a ≠ k := fun e => hab ⟨e, by simpa using hK.1 e⟩
      have := length_contract k l hkl (b :: π) hK.2
      simp only [List.length_cons, List.count_cons, beq_iff_eq, ha, ite_false] at this ⊢
      omega

/-- **Forced-successor contraction: plan correspondence.**  Add the macro `k l` and drop `k`.
Every plan of the result expands to a plan of `F`; every plan `π` of `F` yields a plan of the
result with `|π| - #k(π)` labels. -/
theorem forced_contraction_correspondence (h : F.Forced Inv P k l) (hkl : k ≠ l) :
    (∀ π', ((F.extend (pairL k l)).restrict (keepNot {k})).IsPlan π' →
        ∃ π ∈ expand (pairL k l) π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend (pairL k l)).restrict (keepNot {k})).IsPlan π' ∧
        π'.length + π.count k = π.length) := by
  refine ⟨fun π' hπ' => Sound.of_synchronisable (fun _ => synchronisable_singleton [k, l]) π'
    hπ'.of_restrict, fun π hπ => ?_⟩
  obtain ⟨π₀, hperm, hK, h₀⟩ := h.exists_plan hkl hπ
  refine ⟨contract k l π₀, (isPlan_extend_of_mem_expand (mem_expand_contract k l π₀) h₀).restrict
    (over_contract k l π₀ hK), ?_⟩
  rw [← hperm.count_eq, ← hperm.length_eq]
  exact length_contract k l hkl π₀ hK

end Forced

/-! ### A factor-wise sufficient condition -/

section ForcedFactor

variable {F : FTS ι α σ} {k l : α}

theorem reach_pair {i : ι} {s t : σ i} {a b : α} :
    F.Reach i s [a, b] t ↔ ∃ m, F.T i s a m ∧ F.T i m b t := by
  rw [reach_cons]; simp only [reach_singleton]

/-- **Forced successor in one factor.**  In factor `j`, every `k`-transition ends in a non-goal
state `m` that only `l` leaves (all other labels loop at `m`); labels looping at `m` also loop at
the `l`-targets; and in every other factor `i` such labels commute with `l` (`[c,l] ⇒ [l,c]`) at
all states co-reachable with `m`.  `CoR i` is any inductive over-approximation of the reachable
pairs of factors `j` and `i` (e.g. the reachable states of their product). -/
theorem forced_of_factor (j : ι) (CoR : ∀ i, σ j → σ i → Prop)
    (hinit : ∀ s : ∀ i, σ i, (∀ i, s i ∈ (F.factor i).start) → ∀ i, i ≠ j → CoR i (s j) (s i))
    (hclosed : ∀ i, i ≠ j → ∀ a (x x' : σ j) (y y' : σ i), CoR i x y → F.T j x a x' →
      F.T i y a y' → CoR i x' y')
    (hgoal : ∀ s m, F.T j s k m → m ∉ (F.factor j).accept)
    (hout : ∀ s m, F.T j s k m → ∀ c t, c ≠ l → F.T j m c t → t = m)
    (hj : ∀ s m, F.T j s k m → ∀ c, c ≠ l → F.T j m c m → ∀ t, F.T j m l t → F.T j t c t)
    (hi : ∀ i, i ≠ j → ∀ s m, F.T j s k m → ∀ c, c ≠ l → F.T j m c m → ∀ b u, CoR i m b →
      F.Reach i b [c, l] u → F.Reach i b [l, c] u) :
    F.Forced (fun x => ∀ i, i ≠ j → CoR i (x j) (x i)) (fun x => ∃ s, F.T j s k (x j)) k l where
  init := hinit
  inv a x y hx hr i hij := by
    rw [pReach_singleton] at hr
    exact hclosed i hij a _ _ _ _ (hx i hij) (hr j) (hr i)
  after s x _ hr := ⟨s j, pReach_singleton.1 hr j⟩
  nogoal x _ hP hg := by obtain ⟨s, hs⟩ := hP; exact hgoal s _ hs (hg j)
  stay c hc x y _ hP hr := by
    obtain ⟨s, hs⟩ := hP
    rw [pReach_singleton] at hr
    exact ⟨s, (hout s _ hs c _ hc (hr j)) ▸ hs⟩
  swap c hc x y z hx hP hxy hyz := by
    obtain ⟨s, hs⟩ := hP
    rw [pReach_singleton] at hxy hyz
    have hyj : y j = x j := hout s _ hs c _ hc (hxy j)
    have hloop : F.T j (x j) c (x j) := hyj ▸ hxy j
    have hl : F.T j (x j) l (z j) := hyj ▸ hyz j
    have key : ∀ i, ∃ w, F.T i (x i) l w ∧ F.T i w c (z i) := by
      intro i
      by_cases hij : i = j
      · subst hij
        exact ⟨z i, hl, hj s _ hs c hc hloop _ hl⟩
      · exact reach_pair.1 (hi i hij s _ hs c hc hloop _ _ (hx i hij)
          (reach_pair.2 ⟨y i, hxy i, hyz i⟩))
    choose w hw hwc using key
    exact ⟨w, pReach_singleton.2 hw, pReach_singleton.2 hwc⟩

end ForcedFactor

/-! ## Fixed-word macros -/

section Words

variable {F : FTS ι α σ} (W : β → List α)

/-- Macro language of fixed words. -/
def wordL : β → Language α := fun b => {W b}

/-- Expansion of a block sequence by the fixed words. -/
def expandW : α ⊕ β → List α := Sum.elim (fun a => [a]) W

theorem mem_expand_words : ∀ π' : List (α ⊕ β), (π'.map (expandW W)).flatten ∈ expand (wordL W) π'
  | [] => (Language.mem_one _).2 rfl
  | x :: π' => mem_expand_cons.2 ⟨expandW W x, by cases x <;> rfl, _, mem_expand_words π', rfl⟩

variable {W}

/-- **Fixed-word macros.**  Adding macros for fixed words is sound and complete, and a plan that
splits into blocks (single labels and macro words) yields a plan with one label per block. -/
theorem isPlan_extend_words_iff {π' : List (α ⊕ β)} :
    (F.extend (wordL W)).IsPlan π' ↔ F.IsPlan (π'.map (expandW W)).flatten := by
  constructor
  · intro h
    obtain ⟨π, hπ, hp⟩ := Sound.of_synchronisable (fun b => synchronisable_singleton (W b)) π' h
    suffices e : ∀ π' : List (α ⊕ β), ∀ π ∈ expand (wordL W) π', π = (π'.map (expandW W)).flatten
      from e π' π hπ ▸ hp
    intro π'
    induction π' with
    | nil => intro π h; exact (Language.mem_one _).1 h
    | cons x π' ih =>
      intro π h
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_expand_cons.1 h
      rw [ih v hv]
      cases x with
      | inl a => rw [show u = [a] from hu]; rfl
      | inr b => rw [show u = W b from hu]; rfl
  · exact isPlan_extend_of_mem_expand (mem_expand_words W π')

/-- **Makespan with fixed-word macros.**  If the blocks of a plan split into `N` strictly
increasing runs (w.r.t. a linear order on the extended label set), the extended task has an
`∃`-step plan of makespan `N`. -/
theorem hasExStepPlan_extend_words [LinearOrder (α ⊕ β)] {steps : List (List (α ⊕ β))}
    (hsorted : ∀ w ∈ steps, w.SortedLT)
    (hπ : F.IsPlan ((steps.flatten).map (expandW W)).flatten) :
    (F.extend (wordL W)).HasExStepPlan steps.length :=
  ⟨steps, rfl, hsorted, isPlan_extend_words_iff.2 hπ⟩

end Words

end FTS
