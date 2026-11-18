/-
# Encoding 3: Micro-Steps (MS)

Section "Micro-Steps" (`layers_in_layers.tex`).  Every time step `t` is divided into `|L|`
micro-steps, one per label in the fixed order.  For every factor, time step `t` and label `k`
that is not the last label, there is a fresh copy `s^{t,k}` of the state variables ("layer"
`k`: the state after micro-step `k`).  Layer `0` (before the first label) is identified with
the state variables `s^t` and the layer of the last label with `s^{t+1}`.

Micro-step `l` relates its *input layer* (the layer of the predecessor of `l`, or `s^t` if `l` is
the first label) to its *output layer* (layer `l`, or `s^{t+1}` if `l` is the last label).

We formalise the basic encoding (constraints (ms-eo), (ms-frame), (ms-src), (ms-tgt),
(ms-pair), (ms-noloop)); the variable-sharing optimisation is not formalised.

The encoding needs at least one label (otherwise `s^t` and `s^{t+1}` would be the same layer,
which the paper's identification handles implicitly), hence `[Nonempty α]` for soundness.
-/
import FtsSat.Base

namespace FtsSat.MicroStep

open SAT

universe u v w

/-- The variables of the micro-step encoding. -/
inductive Var (ι : Type u) (α : Type v) (σ : ι → Type w) : Type (max u v w)
  /-- `s^t`: factor `i` is in state `s` at time `t`. -/
  | state (t : ℕ) (i : ι) (s : σ i)
  /-- `l^t`: label `l` is selected at time step `t`. -/
  | label (t : ℕ) (l : α)
  /-- `s^{t,k}`: factor `i` is in state `s` after micro-step `k` of time step `t`
  (only used for `k` not the last label). -/
  | layer (t : ℕ) (i : ι) (k : α) (s : σ i)

variable {ι : Type u} {α : Type v} {σ : ι → Type w} [LinearOrder α] [Fintype α]
  (F : FTS ι α σ)

open Var

open Classical in
/-- The output layer of micro-step `l`: `s^{t+1}` if `l` is the last label, else `s^{t,l}`. -/
noncomputable def outVar (t : ℕ) (i : ι) (l : α) (s : σ i) : Var ι α σ :=
  if IsMax l then state (t + 1) i s else layer t i l s

open Classical in
/-- The input layer of micro-step `l`: `s^t` if `l` is the first label, else the output layer of
its predecessor. -/
noncomputable def inVar (t : ℕ) (i : ι) (l : α) (s : σ i) : Var ι α σ :=
  if IsMin l then state t i s else layer t i (lpred l) s

/-- `x` has an outgoing `l`-transition in factor `i` (`x ∈ src(l)`). -/
def HasOut (i : ι) (x : σ i) (l : α) : Prop := ∃ y, F.T i x l y

/-- `y` has an incoming `l`-transition in factor `i` (`y ∈ tgt(l)`). -/
def HasIn (i : ι) (y : σ i) (l : α) : Prop := ∃ x, F.T i x l y

/-- The clauses of the micro-step encoding for factor `i` and time step `t`. -/
noncomputable def stepCNF (t : ℕ) (i : ι) : CNF (Var ι α σ) :=
  -- (ms-eo)
  (⋃ (k) (_ : ¬ IsMax k), exactlyOne (layer t i k)) ∪
  -- (ms-frame): `s^{t,k-1}_x ∧ ¬ l_k^t → s^{t,k}_x`
  (⋃ (l) (x), CNF.imp {inVar t i l x} {outVar t i l x, label t l}) ∪
  -- (ms-src): `s^{t,k-1}_x → ¬ l_k^t` for `x ∉ src(l_k)`
  (⋃ (l) (x) (_ : ¬ HasOut F i x l), CNF.imp {inVar t i l x, label t l} ∅) ∪
  -- (ms-tgt): `l_k^t → ¬ s^{t,k}_y` for `y ∉ tgt(l_k)`
  (⋃ (l) (y) (_ : ¬ HasIn F i y l), CNF.imp {label t l, outVar t i l y} ∅) ∪
  -- (ms-pair): `s^{t,k-1}_x → ¬ s^{t,k}_y` for `x ≠ y`, `(x, l_k, y) ∉ T`
  (⋃ (l) (x) (y) (_ : x ≠ y) (_ : ¬ F.T i x l y), CNF.imp {inVar t i l x, outVar t i l y} ∅) ∪
  -- (ms-noloop): `s^{t,k-1}_x ∧ l_k^t → ¬ s^{t,k}_x` for `x ∈ src(l_k)`, `(x, l_k, x) ∉ T`
  (⋃ (l) (x) (_ : HasOut F i x l) (_ : ¬ F.T i x l x),
    CNF.imp {inVar t i l x, label t l, outVar t i l x} ∅)

/-- The micro-step encoding for horizon `N`. -/
noncomputable def cnf (N : ℕ) : CNF (Var ι α σ) :=
  baseCNF F N state ∪ ⋃ (t) (_ : t < N) (i), stepCNF F t i

/-- The meaning of `stepCNF F t i`, constraint by constraint. -/
structure StepModel (t : ℕ) (i : ι) (a : Assignment (Var ι α σ)) : Prop where
  eo : ∀ k, ¬ IsMax k → ∃! s, a (layer t i k s)
  frame : ∀ l x, a (inVar t i l x) → ¬ a (label t l) → a (outVar t i l x)
  src : ∀ l x, ¬ HasOut F i x l → a (inVar t i l x) → ¬ a (label t l)
  tgt : ∀ l y, ¬ HasIn F i y l → a (label t l) → ¬ a (outVar t i l y)
  pair : ∀ l x y, x ≠ y → ¬ F.T i x l y → a (inVar t i l x) → ¬ a (outVar t i l y)
  noloop : ∀ l x, HasOut F i x l → ¬ F.T i x l x →
    a (inVar t i l x) → a (label t l) → ¬ a (outVar t i l x)

/-- The meaning of the whole encoding. -/
structure Model (N : ℕ) (a : Assignment (Var ι α σ)) : Prop where
  base : BaseModel F N state a
  step : ∀ t < N, ∀ i, StepModel F t i a

variable {F}

theorem sat_stepCNF_iff {t : ℕ} {i : ι} {a : Assignment (Var ι α σ)} :
    CNF.Sat a (stepCNF F t i) ↔ StepModel F t i a := by
  simp only [stepCNF, CNF.sat_union, CNF.sat_iUnion, CNF.sat_imp, sat_exactlyOne,
    Set.mem_singleton_iff, forall_eq, Set.mem_insert_iff, exists_eq_or_imp,
    Set.mem_empty_iff_false, false_and, exists_false, imp_false, forall_eq_or_imp, exists_eq_left,
    and_assoc, not_and]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, ?_, h3, h4, h5, h6⟩
    intro l x hx hl
    rcases h2 l x hx with h | h
    · exact h
    · exact absurd h hl
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, ?_, h3, h4, h5, h6⟩
    intro l x hx
    by_cases hl : a (label t l)
    · exact Or.inr hl
    · exact Or.inl (h2 l x hx hl)

/-- The clauses of the encoding mean exactly the constraints listed in `Model`. -/
theorem sat_cnf_iff {N : ℕ} {a : Assignment (Var ι α σ)} :
    CNF.Sat a (cnf F N) ↔ Model F N a := by
  simp only [cnf, CNF.sat_union, sat_baseCNF_iff, CNF.sat_iUnion, sat_stepCNF_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

omit [Fintype α] in
theorem outVar_of_isMax {t : ℕ} {i : ι} {l : α} {s : σ i} (h : IsMax l) :
    outVar t i l s = state (t + 1) i s := by
  simp [outVar, h]

omit [Fintype α] in
theorem outVar_of_not_isMax {t : ℕ} {i : ι} {l : α} {s : σ i} (h : ¬ IsMax l) :
    outVar t i l s = layer t i l s := by
  simp [outVar, h]

theorem inVar_of_isMin {t : ℕ} {i : ι} {l : α} {s : σ i} (h : IsMin l) :
    inVar t i l s = state t i s := by
  simp [inVar, h]

theorem inVar_of_not_isMin {t : ℕ} {i : ι} {l : α} {s : σ i} (h : ¬ IsMin l) :
    inVar t i l s = layer t i (lpred l) s := by
  simp [inVar, h]

theorem inVar_of_covBy {t : ℕ} {i : ι} {k l : α} {s : σ i} (h : k ⋖ l) :
    inVar t i l s = outVar t i k s := by
  rw [inVar_of_not_isMin (not_isMin_of_lt h.lt), lpred_eq_of_covBy h,
    outVar_of_not_isMax (not_isMax_of_lt h.lt)]

/-! ## Soundness -/

/-- Soundness for one factor and one time step. -/
theorem Model.step_run [Nonempty α] {N : ℕ} {a : Assignment (Var ι α σ)} (h : Model F N a)
    {t : ℕ} (ht : t < N) (i : ι) :
    h.base.state F N (t + 1) i ∈ (F.factor i).evalFrom {h.base.state F N t i}
      (selected label a t) := by
  classical
  have hs := h.step t ht i
  set s0 := h.base.state F N t i
  set w := selected label a t
  have hmem : ∀ {l}, l ∈ w ↔ a (label t l) := mem_selected
  -- the state after every micro-step
  have hex : ∀ l, ∃ c : σ i, ∀ s, a (outVar t i l s) ↔ s = c := fun l => by
    by_cases hl : IsMax l
    · exact ⟨_, fun s => by rw [outVar_of_isMax hl]; exact h.base.state_iff ht⟩
    · obtain ⟨c, hc, hu⟩ := hs.eo l hl
      exact ⟨c, fun s => by rw [outVar_of_not_isMax hl]; exact ⟨hu s, fun e => e ▸ hc⟩⟩
  choose c hc using hex
  -- the generic micro-step argument
  have micro : ∀ l (x : σ i), (∀ s, a (inVar t i l s) ↔ s = x) →
      (l ∈ w → F.T i x l (c l)) ∧ (l ∉ w → c l = x) := by
    intro l x hx
    have hin : a (inVar t i l x) := (hx x).2 rfl
    have hout : a (outVar t i l (c l)) := (hc l _).2 rfl
    constructor
    · intro hl
      by_contra hT
      by_cases hxy : x = c l
      · have hO : HasOut F i x l := by
          by_contra hO; exact hs.src l x hO hin (hmem.1 hl)
        exact hs.noloop l x hO (hxy ▸ hT) hin (hmem.1 hl) (hxy ▸ hout)
      · exact hs.pair l x (c l) hxy hT hin hout
    · intro hl
      exact ((hc l x).1 (hs.frame l x hin (fun h' => hl (hmem.2 h')))).symm
  have hrun := micro_sound (M := F.factor i) selected_pairwise s0 c
    (fun l hl => micro l s0 (fun s => by rw [inVar_of_isMin hl]; exact h.base.state_iff ht.le))
    (fun k l hkl => micro l (c k) (fun s => by rw [inVar_of_covBy hkl]; exact hc k s))
  obtain ⟨m, hm⟩ : ∃ m : α, IsMax m := ⟨Finset.univ.max' Finset.univ_nonempty,
    fun b _ => Finset.le_max' _ b (Finset.mem_univ b)⟩
  have := hrun m
  rw [filter_le_of_isMax hm] at this
  rwa [← (hc m _).1 (by rw [outVar_of_isMax hm]; exact h.base.state_spec ht i)] at this

theorem Model.hasExStepPlan [Nonempty α] {N : ℕ} {a : Assignment (Var ι α σ)}
    (h : Model F N a) : F.HasExStepPlan N := by
  refine hasExStepPlan_of_runs (h.base.state F N) (selected label a) ?_ ?_
    (fun _ _ => selected_pairwise) (fun t ht i => h.step_run ht i)
  · intro i
    obtain ⟨s, hs, ha⟩ := h.base.init i
    exact h.base.eq_state (Nat.zero_le _) ha ▸ hs
  · intro i
    obtain ⟨s, hs, ha⟩ := h.base.goal i
    exact h.base.eq_state le_rfl ha ▸ hs

/-- **Soundness of the micro-step encoding**: every model yields an `∃`-step plan of makespan
`N`. -/
theorem sound [Nonempty α] {N : ℕ} (h : (cnf F N).Satisfiable) : F.HasExStepPlan N := by
  obtain ⟨a, ha⟩ := h
  exact (sat_cnf_iff.1 ha).hasExStepPlan

/-! ## Completeness -/

/-- The assignment induced by an `∃`-step plan: layer `k` holds the state after executing the
selected labels up to `k`. -/
def assignmentOf {N : ℕ} (P : PlanData F N) : Assignment (Var ι α σ)
  | .state t i s => P.stateVal t i s
  | .label t l => P.labelVal t l
  | .layer t i k s => s = (P.run t i).after k

theorem model_assignmentOf {N : ℕ} (P : PlanData F N) : Model F N (assignmentOf P) := by
  refine ⟨P.baseModel (fun _ _ _ => Iff.rfl), fun t ht i => ?_⟩
  have hw := P.sorted t
  set R := P.run t i
  have hout : ∀ l s, assignmentOf P (outVar t i l s) ↔ s = R.after l := fun l s => by
    by_cases hl : IsMax l
    · rw [outVar_of_isMax hl, R.after_of_isMax hl, P.run_end t ht i]; rfl
    · rw [outVar_of_not_isMax hl]; rfl
  have hin : ∀ l s, assignmentOf P (inVar t i l s) ↔ s = R.before l := fun l s => by
    by_cases hl : IsMin l
    · rw [inVar_of_isMin hl, R.before_of_isMin hl, P.run_start t ht i]; rfl
    · rw [inVar_of_covBy (lpred_covBy hl), hout, R.before_of_covBy (lpred_covBy hl)]
  have hlab : ∀ l, assignmentOf P (label t l) ↔ l ∈ P.ws t := fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _; exact ⟨R.after k, rfl, fun s hs => hs⟩
  · intro l x hx hl
    rw [hin] at hx; rw [hout, hx, R.after_of_not_mem ((hlab l).not.1 hl)]
  · intro l x hO hx hl
    rw [hin] at hx; rw [hlab] at hl
    exact hO ⟨_, hx ▸ R.trans_mem hw hl⟩
  · intro l y hI hl hy
    rw [hlab] at hl; rw [hout] at hy
    exact hI ⟨_, hy ▸ R.trans_mem hw hl⟩
  · intro l x y hxy hT hx hy
    rw [hin] at hx; rw [hout] at hy
    by_cases hl : l ∈ P.ws t
    · exact hT (hx ▸ hy ▸ R.trans_mem hw hl)
    · exact hxy (by rw [hx, hy, R.after_of_not_mem hl])
  · intro l x _ hT hx hl hy
    rw [hin] at hx; rw [hlab] at hl; rw [hout] at hy
    exact hT (by have := R.trans_mem hw hl; rwa [← hx, ← hy] at this)

/-- **Completeness of the micro-step encoding**: every `∃`-step plan of makespan `N` yields a
model. -/
theorem complete {N : ℕ} (h : F.HasExStepPlan N) : (cnf F N).Satisfiable := by
  obtain ⟨P⟩ := h.planData
  exact ⟨assignmentOf P, sat_cnf_iff.2 (model_assignmentOf P)⟩

/-- **Correctness of the micro-step encoding.** -/
theorem correct [Nonempty α] {N : ℕ} : (cnf F N).Satisfiable ↔ F.HasExStepPlan N :=
  ⟨sound, complete⟩

theorem exists_plan_of_satisfiable [Nonempty α] {N : ℕ} (h : (cnf F N).Satisfiable) :
    ∃ π, F.IsPlan π :=
  (sound h).exists_plan

theorem satisfiable_of_plan {N : ℕ} {π : List α} (h : F.IsPlan π) (hN : π.length ≤ N) :
    (cnf F N).Satisfiable :=
  complete (h.hasExStepPlan hN)

end FtsSat.MicroStep
