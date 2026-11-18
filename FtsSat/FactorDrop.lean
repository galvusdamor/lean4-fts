/-
# Dropping a factor that is determined by the others

`F.dropFactor j` forgets factor `j`.  This is always a relaxation (`isPlan_dropFactor`).  It is
*exact* -- the two tasks have the same plans, so no plan reconstruction is needed -- if factor
`j` is the image of the remaining factors under a map `h` that is a homomorphism on an inductive
invariant (`dropFactor_isPlan_iff`): initial states map to initial states, every synchronised
transition of the other factors is matched by a transition of `j` with the same label, and goal
states map to goal states.  Then `j` never blocks a label and never rejects a goal.

`dropFactor_of_abstraction` is the special case checked in the implementation: `j` is an
abstraction of a single other factor `i₀` on the reachable states of `i₀`.
-/
import FtsSat.OpenQuestions

namespace FTS

open NFA

variable {ι : Type*} {α : Type*} {σ : ι → Type*}

section DropFactor

variable (F : FTS ι α σ) (j : ι)

/-- Forget factor `j`. -/
def dropFactor : FTS {i // i ≠ j} α (fun i => σ i.1) where
  factor i := F.factor i.1

variable {F j}

/-- Dropping a factor is a relaxation. -/
theorem isPlan_dropFactor {π : List α} (h : F.IsPlan π) : (F.dropFactor j).IsPlan π := by
  rw [isPlan_iff_forall_factor] at h ⊢
  exact fun i => h i.1

/-- Extend a state of the remaining factors by a state of factor `j`. -/
def extendState [DecidableEq ι] (x : ∀ i : {i // i ≠ j}, σ i.1) (v : σ j) : ∀ i, σ i :=
  fun i => if hi : i = j then hi ▸ v else x ⟨i, hi⟩

theorem extendState_self [DecidableEq ι] (x : ∀ i : {i // i ≠ j}, σ i.1) (v : σ j) :
    extendState x v j = v := by simp [extendState]

theorem extendState_ne [DecidableEq ι] (x : ∀ i : {i // i ≠ j}, σ i.1) (v : σ j) {i : ι}
    (hi : i ≠ j) : extendState x v i = x ⟨i, hi⟩ := by simp [extendState, hi]

/-- **Dropping a determined factor is exact.** -/
theorem dropFactor_isPlan_iff (Inv : (∀ i : {i // i ≠ j}, σ i.1) → Prop)
    (h : (∀ i : {i // i ≠ j}, σ i.1) → σ j)
    (hinit : ∀ x, (∀ i, x i ∈ (F.factor i.1).start) → Inv x ∧ h x ∈ (F.factor j).start)
    (hstep : ∀ a x y, Inv x → (∀ i, F.T i.1 (x i) a (y i)) → Inv y ∧ F.T j (h x) a (h y))
    (hgoal : ∀ x, Inv x → (∀ i, x i ∈ (F.factor i.1).accept) → h x ∈ (F.factor j).accept)
    {π : List α} : (F.dropFactor j).IsPlan π ↔ F.IsPlan π := by
  classical
  refine ⟨fun hπ => ?_, isPlan_dropFactor⟩
  have key : ∀ (π : List α) x y, Inv x → (F.dropFactor j).PReach x π y →
      Inv y ∧ F.Reach j (h x) π (h y) := by
    intro π
    induction π with
    | nil =>
      intro x y hx hr
      rw [pReach_nil] at hr; subst hr
      exact ⟨hx, reach_nil.2 rfl⟩
    | cons a π ih =>
      intro x y hx hr
      obtain ⟨m, hm, hmy⟩ := pReach_cons.1 hr
      obtain ⟨hInv, hT⟩ := hstep a x m hx hm
      obtain ⟨hy, hr'⟩ := ih m y hInv hmy
      exact ⟨hy, reach_cons.2 ⟨h m, hT, hr'⟩⟩
  obtain ⟨x, y, hx, hy, hr⟩ := isPlan_iff_pReach.1 hπ
  obtain ⟨hInv, hst⟩ := hinit x hx
  obtain ⟨hInvy, hrj⟩ := key π x y hInv hr
  refine isPlan_iff_reach.2 ⟨extendState x (h x), extendState y (h y), fun i => ?_,
    fun i => ?_, fun i => ?_⟩
  · by_cases hi : i = j
    · subst hi; rw [extendState_self]; exact hst
    · rw [extendState_ne _ _ hi]; exact hx ⟨i, hi⟩
  · by_cases hi : i = j
    · subst hi; rw [extendState_self]; exact hgoal y hInvy hy
    · rw [extendState_ne _ _ hi]; exact hy ⟨i, hi⟩
  · by_cases hi : i = j
    · subst hi; rw [extendState_self, extendState_self]; exact hrj
    · rw [extendState_ne _ _ hi, extendState_ne _ _ hi]; exact hr ⟨i, hi⟩

/-- **Factor `j` is an abstraction of factor `i₀`.**  On the states `R` of `i₀` (any inductive
set containing the initial states, e.g. the reachable ones) a map `f` sends initial states to
initial states, transitions to transitions with the same label, and goal states to goal states.
Then `j` can be dropped without changing the set of plans. -/
theorem dropFactor_of_abstraction {i₀ : ι} (hi₀ : i₀ ≠ j) (f : σ i₀ → σ j) (R : σ i₀ → Prop)
    (hR₀ : ∀ s ∈ (F.factor i₀).start, R s) (hR : ∀ a s t, R s → F.T i₀ s a t → R t)
    (hfinit : ∀ s ∈ (F.factor i₀).start, f s ∈ (F.factor j).start)
    (hfstep : ∀ a s t, R s → F.T i₀ s a t → F.T j (f s) a (f t))
    (hfgoal : ∀ s, R s → s ∈ (F.factor i₀).accept → f s ∈ (F.factor j).accept)
    {π : List α} : (F.dropFactor j).IsPlan π ↔ F.IsPlan π :=
  dropFactor_isPlan_iff (fun x => R (x ⟨i₀, hi₀⟩)) (fun x => f (x ⟨i₀, hi₀⟩))
    (fun _ hx => ⟨hR₀ _ (hx ⟨i₀, hi₀⟩), hfinit _ (hx ⟨i₀, hi₀⟩)⟩)
    (fun a _ _ hx hT => ⟨hR a _ _ hx (hT ⟨i₀, hi₀⟩), hfstep a _ _ hx (hT ⟨i₀, hi₀⟩)⟩)
    (fun _ hx hg => hfgoal _ hx (hg ⟨i₀, hi₀⟩))

end DropFactor

end FTS
