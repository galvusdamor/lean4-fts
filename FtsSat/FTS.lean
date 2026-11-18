/-
# Factored transition systems as synchronised products of NFAs

A factored transition system (FTS) `⟨Θ₁, …, Θₙ⟩` is a family of transition systems over a
common label set.  Each factor is a (mathlib) `NFA α (σ i)`: its states are `σ i`, its
transitions are given by `step`, its initial states by `start` and its goal states by `accept`.

The state space of the task is the *synchronised product* of the factors, which is again an
NFA, over the product state space `∀ i, σ i`.  A *plan* is a word accepted by the product, i.e.
(by `NFA.accepts_iff_exists_path`) a label sequence labelling an `NFA.Path` from an initial
state to a goal state of the product.

We also define `∃`-step plans of makespan `N` w.r.t. a fixed linear order on the labels: a
sequence of `N` steps, each a *strictly increasing* list of labels, whose concatenation is a
plan.  This is the semantics captured by the SAT encodings of the paper.

Compared to the paper we allow a set of initial states per factor (the paper has a single
initial state); this is the natural NFA generalisation and costs nothing.
-/
import Mathlib.Computability.NFA
import Mathlib.Data.List.Sort

namespace NFA

variable {α : Type*} {ι : Type*} {σ : ι → Type*}

/-- The synchronised product of a family of NFAs over a common alphabet: a transition labelled
`a` exists iff every component has a transition labelled `a`. -/
def sync (M : ∀ i, NFA α (σ i)) : NFA α (∀ i, σ i) where
  step s a := {t | ∀ i, t i ∈ (M i).step (s i) a}
  start := {s | ∀ i, s i ∈ (M i).start}
  accept := {s | ∀ i, s i ∈ (M i).accept}

variable {M : ∀ i, NFA α (σ i)}

@[simp] theorem mem_sync_step {s t : ∀ i, σ i} {a : α} :
    t ∈ (sync M).step s a ↔ ∀ i, t i ∈ (M i).step (s i) a := Iff.rfl

@[simp] theorem mem_sync_start {s : ∀ i, σ i} : s ∈ (sync M).start ↔ ∀ i, s i ∈ (M i).start :=
  Iff.rfl

@[simp] theorem mem_sync_accept {s : ∀ i, σ i} :
    s ∈ (sync M).accept ↔ ∀ i, s i ∈ (M i).accept := Iff.rfl

/-- Runs of the synchronised product are exactly the families of runs of the components. -/
theorem mem_sync_evalFrom_singleton {s t : ∀ i, σ i} {w : List α} :
    t ∈ (sync M).evalFrom {s} w ↔ ∀ i, t i ∈ (M i).evalFrom {s i} w := by
  induction w generalizing s with
  | nil => simp [funext_iff]
  | cons a w ih =>
    simp only [evalFrom_cons, stepSet_singleton]
    rw [mem_evalFrom_iff_exists]
    simp_rw [ih]
    constructor
    · rintro ⟨u, hu, hut⟩ i
      exact mem_evalFrom_iff_exists.2 ⟨u i, mem_sync_step.1 hu i, hut i⟩
    · intro h
      choose u hu hut using fun i => mem_evalFrom_iff_exists.1 (h i)
      exact ⟨u, mem_sync_step.2 hu, hut⟩

/-- A path in the synchronised product exists iff a path exists in every component
(for the same word). -/
theorem nonempty_sync_path_iff {s t : ∀ i, σ i} {w : List α} :
    Nonempty ((sync M).Path s t w) ↔ ∀ i, Nonempty ((M i).Path (s i) (t i) w) := by
  simp_rw [← mem_evalFrom_iff_nonempty_path]
  exact mem_sync_evalFrom_singleton

end NFA

/-- A factored transition system: a family of NFAs (the factors) over a common label set `α`.
Factor `i` has state type `σ i`. -/
structure FTS (ι : Type*) (α : Type*) (σ : ι → Type*) where
  /-- The factors of the FTS. -/
  factor : ∀ i, NFA α (σ i)

namespace FTS

variable {ι : Type*} {α : Type*} {σ : ι → Type*} (F : FTS ι α σ)

/-- The state space of the task: the synchronised product of all factors. -/
def product : NFA α (∀ i, σ i) := NFA.sync F.factor

/-- `F.T i s l s'`: `(s, l, s')` is a transition of factor `i`. -/
abbrev T (i : ι) (s : σ i) (l : α) (s' : σ i) : Prop := s' ∈ (F.factor i).step s l

/-- A plan is a label sequence labelling a path in the product from an initial to a goal
state. -/
def IsPlan (π : List α) : Prop := π ∈ F.product.accepts

theorem isPlan_iff_exists_path {π : List α} :
    F.IsPlan π ↔ ∃ s ∈ F.product.start, ∃ t ∈ F.product.accept, Nonempty (F.product.Path s t π) :=
  NFA.accepts_iff_exists_path

/-- A plan, phrased factor-wise: every factor has a path labelled with the same word from one
of its initial states to one of its goal states. -/
theorem isPlan_iff_forall_factor {π : List α} :
    F.IsPlan π ↔ ∀ i, ∃ s ∈ (F.factor i).start, ∃ t ∈ (F.factor i).accept,
      Nonempty ((F.factor i).Path s t π) := by
  rw [isPlan_iff_exists_path]
  simp only [product, NFA.mem_sync_start, NFA.mem_sync_accept, NFA.nonempty_sync_path_iff]
  constructor
  · rintro ⟨s, hs, t, ht, h⟩ i
    exact ⟨s i, hs i, t i, ht i, h i⟩
  · intro h
    choose s hs t ht hp using h
    exact ⟨s, hs, t, ht, hp⟩

/-! ### `∃`-step plans -/

variable [LinearOrder α]

/-- An `∃`-step plan of makespan `N`: `N` steps, each a strictly increasing (w.r.t. the fixed
label order) list of labels, whose concatenation is a plan. -/
def HasExStepPlan (N : ℕ) : Prop :=
  ∃ steps : List (List α), steps.length = N ∧ (∀ w ∈ steps, w.SortedLT) ∧ F.IsPlan steps.flatten

variable {F}

/-- Every `∃`-step plan yields a (sequential) plan. -/
theorem HasExStepPlan.exists_plan {N : ℕ} (h : F.HasExStepPlan N) : ∃ π, F.IsPlan π := by
  obtain ⟨steps, -, -, h⟩ := h
  exact ⟨_, h⟩

/-- Every sequential plan of length at most `N` gives an `∃`-step plan of makespan `N`
(one label per step, padded with empty steps). -/
theorem IsPlan.hasExStepPlan {π : List α} (h : F.IsPlan π) {N : ℕ} (hN : π.length ≤ N) :
    F.HasExStepPlan N := by
  refine ⟨π.map (fun a => [a]) ++ List.replicate (N - π.length) [], ?_, ?_, ?_⟩
  · simp; omega
  · intro w hw
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at hw
    rcases hw with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · exact List.sortedLT_iff_pairwise.2 (List.pairwise_singleton _ _)
    · exact List.sortedLT_iff_pairwise.2 List.Pairwise.nil
  · have : ∀ π : List α, (π.map (fun a => [a])).flatten = π := by
      intro π
      induction π with
      | nil => rfl
      | cons a π ih => simp [ih]
    simpa [List.flatten_append, List.flatten_replicate_nil, this] using h

end FTS
