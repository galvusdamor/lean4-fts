/-
# The part of the SAT encoding common to all encodings

For a horizon `N` the paper uses variables `s^t` (factor is in state `s` at time `t`,
`0 ≤ t ≤ N`) and `l^t` (label `l` is selected at time step `t`, `0 ≤ t < N`).  Every encoding
contains

* `exactlyOne {s^t | s ∈ S_i}` for every factor `i` and `t ≤ N`
  (constraints (atLeastOneState) and (atMostOneState); we use the pairwise AMO encoding),
* the initial state constraint `s^0` for the initial state of every factor (with a set of
  initial states this becomes the clause `⋁_{s ∈ start} s^0`),
* the goal constraint `⋁_{s ∈ S^G_i} s^N` for every factor.

Each encoding has its own variable type; the base clauses are parameterised by the injection
`st` of state variables into it.

We also provide the glue between models and `∃`-step plans that is shared by all encodings:
`hasExStepPlan_of_runs` (assembling per-factor, per-step runs into a plan) and `PlanData`
(decomposing a plan into per-factor, per-step runs).
-/
import FtsSat.Basic
import FtsSat.CNF
import Mathlib.Data.Finset.Sort

namespace FtsSat

open SAT

/-! ## Exactly-one and at-most-one constraints -/

section Cardinality

variable {V β : Type*} {a : Assignment V}

/-- `atMostOne {x b | b ∈ S}` in the pairwise encoding. -/
def atMostOne (S : Set β) (x : β → V) : CNF V :=
  ⋃ (b ∈ S) (b' ∈ S) (_ : b ≠ b'), CNF.imp {x b, x b'} ∅

/-- `exactlyOne {x b | b}`: an at-least-one clause and pairwise at-most-one clauses. -/
def exactlyOne (x : β → V) : CNF V :=
  CNF.imp ∅ (Set.range x) ∪ atMostOne Set.univ x

@[simp] theorem sat_atMostOne {S : Set β} {x : β → V} :
    CNF.Sat a (atMostOne S x) ↔ ∀ b ∈ S, ∀ b' ∈ S, a (x b) → a (x b') → b = b' := by
  simp only [atMostOne, CNF.sat_iUnion, CNF.sat_imp, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.mem_empty_iff_false, false_and,
    exists_false, imp_false, not_and]
  refine forall₂_congr fun b _ => forall₂_congr fun b' _ => ?_
  constructor
  · intro h hb hb'; by_contra hne; exact h hne hb hb'
  · intro h hne hb hb'; exact hne (h hb hb')

@[simp] theorem sat_exactlyOne {x : β → V} : CNF.Sat a (exactlyOne x) ↔ ∃! b, a (x b) := by
  simp only [exactlyOne, CNF.sat_union, CNF.sat_imp, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, Set.mem_range, exists_exists_eq_and, true_implies,
    sat_atMostOne, Set.mem_univ]
  constructor
  · rintro ⟨⟨b, hb⟩, h⟩; exact ⟨b, hb, fun b' hb' => h _ _ hb' hb⟩
  · rintro ⟨b, hb, h⟩; exact ⟨⟨b, hb⟩, fun b₁ b₂ h₁ h₂ => (h _ h₁).trans (h _ h₂).symm⟩

end Cardinality

/-! ## Base clauses -/

variable {ι α : Type*} {σ : ι → Type*} {V : Type*}

/-- Clauses shared by all encodings: exactly one state per factor and time point, initial
states at time `0`, goal states at time `N`. -/
def baseCNF (F : FTS ι α σ) (N : ℕ) (st : ℕ → ∀ i, σ i → V) : CNF V :=
  (⋃ (t) (_ : t ≤ N) (i), exactlyOne (st t i)) ∪
  (⋃ i, CNF.imp ∅ (st 0 i '' (F.factor i).start)) ∪
  (⋃ i, CNF.imp ∅ (st N i '' (F.factor i).accept))

/-- The meaning of the base clauses. -/
structure BaseModel (F : FTS ι α σ) (N : ℕ) (st : ℕ → ∀ i, σ i → V) (a : Assignment V) :
    Prop where
  /-- (atLeastOneState) + (atMostOneState) -/
  eo : ∀ t ≤ N, ∀ i, ∃! s, a (st t i s)
  /-- (initState) -/
  init : ∀ i, ∃ s ∈ (F.factor i).start, a (st 0 i s)
  /-- (goalState) -/
  goal : ∀ i, ∃ s ∈ (F.factor i).accept, a (st N i s)

theorem sat_baseCNF_iff {F : FTS ι α σ} {N : ℕ} {st : ℕ → ∀ i, σ i → V} {a : Assignment V} :
    CNF.Sat a (baseCNF F N st) ↔ BaseModel F N st a := by
  simp only [baseCNF, CNF.sat_union, CNF.sat_iUnion, CNF.sat_imp, sat_exactlyOne,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, true_implies,
    Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-! ## From models to plans -/

section Sound

variable (F : FTS ι α σ) (N : ℕ) {st : ℕ → ∀ i, σ i → V} {a : Assignment V}

/-- The state of factor `i` at time `t` in a model of the base clauses. -/
noncomputable def BaseModel.state (h : BaseModel F N st a) (t : ℕ) (i : ι) : σ i :=
  if ht : t ≤ N then (h.eo t ht i).exists.choose else (h.eo N le_rfl i).exists.choose

variable {F N}

theorem BaseModel.state_spec (h : BaseModel F N st a) {t : ℕ} (ht : t ≤ N) (i : ι) :
    a (st t i (h.state F N t i)) := by
  simp only [BaseModel.state, ht, ↓reduceDIte]
  exact (h.eo t ht i).exists.choose_spec

theorem BaseModel.eq_state (h : BaseModel F N st a) {t : ℕ} (ht : t ≤ N) {i : ι} {s : σ i}
    (hs : a (st t i s)) : s = h.state F N t i :=
  (h.eo t ht i).unique hs (h.state_spec ht i)

theorem BaseModel.state_iff (h : BaseModel F N st a) {t : ℕ} (ht : t ≤ N) {i : ι} {s : σ i} :
    a (st t i s) ↔ s = h.state F N t i :=
  ⟨h.eq_state ht, fun hs => hs ▸ h.state_spec ht i⟩

variable [LinearOrder α] [Fintype α]

/-- The labels selected at time step `t`, in increasing order. -/
noncomputable def selected (lb : ℕ → α → V) (a : Assignment V) (t : ℕ) : List α := by
  classical
  exact (Finset.univ.filter (fun l => a (lb t l))).sort

theorem mem_selected {lb : ℕ → α → V} {t : ℕ} {l : α} : l ∈ selected lb a t ↔ a (lb t l) := by
  classical
  simp [selected]

theorem selected_pairwise {lb : ℕ → α → V} {t : ℕ} : (selected lb a t).Pairwise (· < ·) := by
  classical
  exact List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort _)

theorem selected_eq_nil {lb : ℕ → α → V} {t : ℕ} (h : ∀ l, ¬ a (lb t l)) :
    selected lb a t = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro l hl; exact h l (mem_selected.1 hl)

end Sound

/-- Words of `∃`-step plans, as a function of the time step. -/
theorem NFA.mem_evalFrom_flatten {S : Type*} (M : NFA α S) (ws : List (List α)) (x y : S) :
    y ∈ M.evalFrom {x} ws.flatten ↔ ∃ q : ℕ → S, q 0 = x ∧ q ws.length = y ∧
      ∀ t (h : t < ws.length), q (t + 1) ∈ M.evalFrom {q t} ws[t] := by
  induction ws generalizing x with
  | nil =>
    simp only [List.flatten_nil, NFA.evalFrom_nil, Set.mem_singleton_iff, List.length_nil,
      not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun h => ⟨fun _ => x, rfl, h.symm⟩, fun ⟨q, h0, h1⟩ => h1 ▸ h0 ▸ rfl⟩
  | cons w ws ih =>
    rw [List.flatten_cons, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
    simp_rw [ih]
    constructor
    · rintro ⟨u, hu, q, rfl, hq, hstep⟩
      refine ⟨fun t => Nat.casesOn t x q, rfl, hq, ?_⟩
      intro t ht
      cases t with
      | zero => exact hu
      | succ t => exact hstep t (by simpa using ht)
    · rintro ⟨q, rfl, hq, hstep⟩
      exact ⟨q 1, hstep 0 (by simp), fun t => q (t + 1), rfl, hq,
        fun t ht => hstep (t + 1) (by simpa using ht)⟩

variable [LinearOrder α]

/-- Assemble per-factor runs of every time step into an `∃`-step plan. -/
theorem hasExStepPlan_of_runs {F : FTS ι α σ} {N : ℕ} (q : ℕ → ∀ i, σ i) (ws : ℕ → List α)
    (h0 : ∀ i, q 0 i ∈ (F.factor i).start) (hN : ∀ i, q N i ∈ (F.factor i).accept)
    (hw : ∀ t < N, (ws t).Pairwise (· < ·))
    (hrun : ∀ t < N, ∀ i, q (t + 1) i ∈ (F.factor i).evalFrom {q t i} (ws t)) :
    F.HasExStepPlan N := by
  refine ⟨(List.range N).map ws, by simp, ?_, ?_⟩
  · simp only [List.mem_map, List.mem_range]
    rintro w ⟨t, ht, rfl⟩
    exact List.sortedLT_iff_pairwise.2 (hw t ht)
  · rw [FTS.IsPlan, NFA.mem_accepts]
    refine ⟨q N, NFA.mem_sync_accept.2 hN, NFA.mem_evalFrom_iff_exists.2
      ⟨q 0, NFA.mem_sync_start.2 h0, ?_⟩⟩
    rw [NFA.mem_evalFrom_flatten]
    refine ⟨q, rfl, by simp, ?_⟩
    intro t ht
    simp only [List.length_map, List.length_range] at ht
    simp only [List.getElem_map, List.getElem_range]
    exact NFA.mem_sync_evalFrom_singleton.2 (hrun t ht)

/-! ## From plans to models -/

/-- An `∃`-step plan of makespan `N`, decomposed into the states `q t` at the time points,
the words `ws t` of the steps, and for every factor and step a run along the step.
(For `t ≥ N` the steps are empty.) -/
structure PlanData (F : FTS ι α σ) (N : ℕ) where
  q : ℕ → ∀ i, σ i
  ws : ℕ → List α
  start : ∀ i, q 0 i ∈ (F.factor i).start
  goal : ∀ i, q N i ∈ (F.factor i).accept
  sorted : ∀ t, (ws t).Pairwise (· < ·)
  run : ∀ t i, StepRun (F.factor i) (ws t)
  run_start : ∀ t < N, ∀ i, (run t i).r 0 = q t i
  run_end : ∀ t < N, ∀ i, (run t i).r (ws t).length = q (t + 1) i
  ws_eq_nil : ∀ t, N ≤ t → ws t = []

theorem _root_.FTS.HasExStepPlan.planData {F : FTS ι α σ} {N : ℕ} (h : F.HasExStepPlan N) :
    Nonempty (PlanData F N) := by
  classical
  obtain ⟨steps, hlen, hsorted, hplan⟩ := h
  rw [FTS.IsPlan, NFA.mem_accepts] at hplan
  obtain ⟨y, hy, hx⟩ := hplan
  obtain ⟨x, hx0, hxy⟩ := NFA.mem_evalFrom_iff_exists.1 hx
  obtain ⟨q, rfl, rfl, hstep⟩ := (NFA.mem_evalFrom_flatten _ _ _ _).1 hxy
  let ws : ℕ → List α := fun t => steps.getD t []
  have hws : ∀ t (ht : t < steps.length), ws t = steps[t] := fun t ht => by
    simp only [ws, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  have hruns : ∀ t i, ∃ R : StepRun (F.factor i) (ws t),
      t < steps.length → R.r 0 = q t i ∧ R.r (ws t).length = q (t + 1) i := by
    intro t i
    by_cases ht : t < steps.length
    · have := NFA.mem_sync_evalFrom_singleton.1 (hstep t ht) i
      rw [← hws t ht, mem_evalFrom_iff_run] at this
      obtain ⟨r, h0, h1, hr⟩ := this
      exact ⟨⟨r, hr⟩, fun _ => ⟨h0, h1⟩⟩
    · exact ⟨⟨fun _ => q t i, fun j hj => by simp [ws, ht] at hj⟩, fun h => absurd h ht⟩
  choose R hR using hruns
  refine ⟨⟨q, ws, NFA.mem_sync_start.1 hx0, ?_, ?_, R, ?_, ?_, ?_⟩⟩
  · rw [← hlen]; exact NFA.mem_sync_accept.1 hy
  · intro t
    by_cases ht : t < steps.length
    · rw [hws t ht]
      exact List.sortedLT_iff_pairwise.1 (hsorted _ (List.getElem_mem ht))
    · simp [ws, ht]
  · intro t ht i; exact (hR t i (hlen ▸ ht)).1
  · intro t ht i; exact (hR t i (hlen ▸ ht)).2
  · intro t ht; simp [ws, show ¬ t < steps.length by omega]

namespace PlanData

variable {F : FTS ι α σ} {N : ℕ} (P : PlanData F N)

/-- The base assignment of a plan: the state variables follow `q`, a label is selected at
time step `t` iff it occurs in step `t`. -/
def stateVal (t : ℕ) (i : ι) (s : σ i) : Prop := s = P.q t i

def labelVal (t : ℕ) (l : α) : Prop := l ∈ P.ws t

theorem baseModel {st : ℕ → ∀ i, σ i → V} {a : Assignment V}
    (hst : ∀ t i s, a (st t i s) ↔ P.stateVal t i s) : BaseModel F N st a where
  eo t _ i := ⟨P.q t i, (hst _ _ _).2 rfl, fun _ hs => (hst _ _ _).1 hs⟩
  init i := ⟨P.q 0 i, P.start i, (hst _ _ _).2 rfl⟩
  goal i := ⟨P.q N i, P.goal i, (hst _ _ _).2 rfl⟩

end PlanData

end FtsSat
