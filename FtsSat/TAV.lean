/-
# Encoding 1: Transitions as SAT Variables (TAV)

Section "Encodings / Transitions as SAT Variables" of the paper.  Besides the base variables
there is a variable `(s, l, s')^t` for every transition of every factor and the auxiliary
variables `F^t_{l,s}`.  The label order is the linear order on `α`.

We formalise the encoding *without* the self-loop optimisation.  Indices `k < |L|` and
`k < |L| - 1` of the paper are rendered as "`k` is not the maximal label" and
"`k ⋖ k'` with `k'` not maximal" respectively.
-/
import FtsSat.Base

namespace FtsSat.TAV

open SAT

universe u v w

/-- The variables of the TAV encoding. -/
inductive Var (ι : Type u) (α : Type v) (σ : ι → Type w) : Type (max u v w)
  /-- `s^t`: factor `i` is in state `s` at time `t`. -/
  | state (t : ℕ) (i : ι) (s : σ i)
  /-- `l^t`: label `l` is selected at time step `t`. -/
  | label (t : ℕ) (l : α)
  /-- `(s, l, s')^t`: transition `(s, l, s')` of factor `i` is used at time step `t`. -/
  | trans (t : ℕ) (i : ι) (s : σ i) (l : α) (s' : σ i)
  /-- `F^t_{l,s}`: (for factor `i`) a transition of the label after `l` with source `s`
  cannot be selected. -/
  | aux (t : ℕ) (i : ι) (l : α) (s : σ i)

variable {ι : Type u} {α : Type v} {σ : ι → Type w} [LinearOrder α] (F : FTS ι α σ)

open Var

/-- The clauses of the TAV encoding for factor `i` and time step `t`. -/
def stepCNF (t : ℕ) (i : ι) : CNF (Var ι α σ) :=
  -- (atMostOneTransition)
  (⋃ l, atMostOne {p : σ i × σ i | F.T i p.1 l p.2} (fun p => trans t i p.1 l p.2)) ∪
  -- (labelConsistency), `→`
  (⋃ l, CNF.imp {label t l} {v | ∃ x y, F.T i x l y ∧ v = trans t i x l y}) ∪
  -- (labelConsistency), `←`
  (⋃ (x) (l) (y) (_ : F.T i x l y), CNF.imp {trans t i x l y} {label t l}) ∪
  -- (full_prec)
  (⋃ (x) (l) (y) (_ : F.T i x l y), CNF.imp {trans t i x l y}
    (insert (state t i x) {v | ∃ l' z, l' < l ∧ F.T i z l' x ∧ z ≠ x ∧ v = trans t i z l' x})) ∪
  -- (full_eff)
  (⋃ (x) (l) (y) (_ : F.T i x l y), CNF.imp {trans t i x l y}
    (insert (state (t + 1) i y)
      {v | ∃ l' z, l < l' ∧ F.T i y l' z ∧ z ≠ y ∧ v = trans t i y l' z})) ∪
  -- frame axiom
  (⋃ x, CNF.imp {state t i x} (insert (state (t + 1) i x) (Set.range (label t)))) ∪
  -- (opposers): `o^t → F^t_{k,x}` for `o ∈ O_{k,x}`
  (⋃ (k) (_ : ¬ IsMax k) (x) (y) (_ : F.T i x k y) (_ : y ≠ x),
    CNF.imp {trans t i x k y} {aux t i k x}) ∪
  -- (requirers): `F^t_{k,x} → ¬ r^t` for `r ∈ R_{k',x}`, `k'` the successor of `k`
  (⋃ (k) (k') (_ : k ⋖ k') (x) (y) (_ : F.T i x k' y),
    CNF.imp {aux t i k x, trans t i x k' y} ∅) ∪
  -- (achievers): `F^t_{k,x} → F^t_{k',x} ∨ ⋁_{a ∈ A_{k',x}} a^t`
  (⋃ (k) (k') (_ : k ⋖ k') (_ : ¬ IsMax k') (x),
    CNF.imp {aux t i k x}
      (insert (aux t i k' x) {v | ∃ z, F.T i z k' x ∧ z ≠ x ∧ v = trans t i z k' x}))

/-- The TAV encoding for horizon `N`. -/
def cnf (N : ℕ) : CNF (Var ι α σ) :=
  baseCNF F N state ∪ ⋃ (t) (_ : t < N) (i), stepCNF F t i

/-- The meaning of `stepCNF F t i`, constraint by constraint. -/
structure StepModel (t : ℕ) (i : ι) (a : Assignment (Var ι α σ)) : Prop where
  amo : ∀ l x y x' y', F.T i x l y → F.T i x' l y' →
    a (trans t i x l y) → a (trans t i x' l y') → x = x' ∧ y = y'
  label_trans : ∀ l, a (label t l) → ∃ x y, F.T i x l y ∧ a (trans t i x l y)
  trans_label : ∀ x l y, F.T i x l y → a (trans t i x l y) → a (label t l)
  prec : ∀ x l y, F.T i x l y → a (trans t i x l y) →
    a (state t i x) ∨ ∃ l' z, l' < l ∧ F.T i z l' x ∧ z ≠ x ∧ a (trans t i z l' x)
  eff : ∀ x l y, F.T i x l y → a (trans t i x l y) →
    a (state (t + 1) i y) ∨ ∃ l' z, l < l' ∧ F.T i y l' z ∧ z ≠ y ∧ a (trans t i y l' z)
  frame : ∀ x, a (state t i x) → (∀ l, ¬ a (label t l)) → a (state (t + 1) i x)
  opp : ∀ k, ¬ IsMax k → ∀ x y, F.T i x k y → y ≠ x → a (trans t i x k y) → a (aux t i k x)
  req : ∀ k k', k ⋖ k' → ∀ x y, F.T i x k' y → a (aux t i k x) → ¬ a (trans t i x k' y)
  ach : ∀ k k', k ⋖ k' → ¬ IsMax k' → ∀ x, a (aux t i k x) →
    a (aux t i k' x) ∨ ∃ z, F.T i z k' x ∧ z ≠ x ∧ a (trans t i z k' x)

/-- The meaning of the whole encoding. -/
structure Model (N : ℕ) (a : Assignment (Var ι α σ)) : Prop where
  base : BaseModel F N state a
  step : ∀ t < N, ∀ i, StepModel F t i a

variable {F}

theorem sat_stepCNF_iff {t : ℕ} {i : ι} {a : Assignment (Var ι α σ)} :
    CNF.Sat a (stepCNF F t i) ↔ StepModel F t i a := by
  simp only [stepCNF, CNF.sat_union, CNF.sat_iUnion, CNF.sat_imp,
    sat_atMostOne, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, Set.mem_insert_iff,
    exists_eq_or_imp, Set.mem_range, exists_exists_eq_and, Set.mem_empty_iff_false, false_and,
    exists_false, imp_false, forall_eq_or_imp, Prod.forall, Prod.mk.injEq, exists_eq_left]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l x y x' y' hT hT' ha ha'; exact h1 l x y hT x' y' hT' ha ha'
    · intro l hl
      obtain ⟨v, ⟨x, y, hT, rfl⟩, hv⟩ := h2 l hl
      exact ⟨x, y, hT, hv⟩
    · intro x l y hT ha; exact h3 x l y hT ha
    · intro x l y hT ha
      rcases h4 x l y hT ha with h | ⟨v, ⟨l', z, hl', hT', hz, rfl⟩, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨l', z, hl', hT', hz, hv⟩
    · intro x l y hT ha
      rcases h5 x l y hT ha with h | ⟨v, ⟨l', z, hl', hT', hz, rfl⟩, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨l', z, hl', hT', hz, hv⟩
    · intro x hx hl
      rcases h6 x hx with h | ⟨l, hl'⟩
      · exact h
      · exact absurd hl' (hl l)
    · intro k hk x y hT hne ha; exact h7 k hk x y hT hne ha
    · intro k k' hkk' x y hT hF ha; exact h8 k k' hkk' x y hT ⟨hF, ha⟩
    · intro k k' hkk' hk' x hF
      rcases h9 k k' hkk' hk' x hF with h | ⟨v, ⟨z, hT, hz, rfl⟩, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, hT, hz, hv⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro l x y hT x' y' hT' ha ha'; exact h1 l x y x' y' hT hT' ha ha'
    · intro l hl
      obtain ⟨x, y, hT, hv⟩ := h2 l hl
      exact ⟨_, ⟨x, y, hT, rfl⟩, hv⟩
    · intro x l y hT ha; exact h3 x l y hT ha
    · intro x l y hT ha
      rcases h4 x l y hT ha with h | ⟨l', z, hl', hT', hz, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨l', z, hl', hT', hz, rfl⟩, hv⟩
    · intro x l y hT ha
      rcases h5 x l y hT ha with h | ⟨l', z, hl', hT', hz, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨l', z, hl', hT', hz, rfl⟩, hv⟩
    · intro x hx
      by_cases hl : ∃ l, a (label t l)
      · exact Or.inr hl
      · push Not at hl; exact Or.inl (h6 x hx hl)
    · intro k hk x y hT hne ha; exact h7 k hk x y hT hne ha
    · intro k k' hkk' x y hT hF; exact h8 k k' hkk' x y hT hF.1 hF.2
    · intro k k' hkk' hk' x hF
      rcases h9 k k' hkk' hk' x hF with h | ⟨z, hT, hz, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨z, hT, hz, rfl⟩, hv⟩

/-- The clauses of the encoding mean exactly the constraints listed in `Model`. -/
theorem sat_cnf_iff {N : ℕ} {a : Assignment (Var ι α σ)} :
    CNF.Sat a (cnf F N) ↔ Model F N a := by
  simp only [cnf, CNF.sat_union, sat_baseCNF_iff, CNF.sat_iUnion, sat_stepCNF_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-! ## Soundness -/

variable [Fintype α]

/-- Soundness for one factor and one time step: in a model, the factor can move from its state
at time `t` to its state at time `t + 1` by executing the selected labels in order. -/
theorem Model.step_run {N : ℕ} {a : Assignment (Var ι α σ)} (h : Model F N a) {t : ℕ}
    (ht : t < N) (i : ι) :
    h.base.state F N (t + 1) i ∈ (F.factor i).evalFrom {h.base.state F N t i}
      (selected label a t) := by
  classical
  have hs := h.step t ht i
  set s0 := h.base.state F N t i
  set s1 := h.base.state F N (t + 1) i
  set w := selected label a t
  -- the transition chosen for every selected label
  have hex : ∀ l, ∃ p : σ i × σ i, a (label t l) → F.T i p.1 l p.2 ∧ a (trans t i p.1 l p.2) :=
    fun l => by
      by_cases hl : a (label t l)
      · obtain ⟨x, y, hT, ha⟩ := hs.label_trans l hl
        exact ⟨(x, y), fun _ => ⟨hT, ha⟩⟩
      · exact ⟨(s0, s0), fun h => absurd h hl⟩
  choose p hp using hex
  have hmem : ∀ {l}, l ∈ w ↔ a (label t l) := mem_selected
  have huniq : ∀ {x l y}, F.T i x l y → a (trans t i x l y) → x = (p l).1 ∧ y = (p l).2 :=
    fun {x l y} hT ha => by
      have hl := hs.trans_label x l y hT ha
      exact hs.amo l x y _ _ hT (hp l hl).1 ha (hp l hl).2
  apply chain_sound selected_pairwise (fun l => (p l).1) (fun l => (p l).2)
  · intro l hl; exact (hp l (hmem.1 hl)).1
  · intro l hl
    have ⟨hT, ha⟩ := hp l (hmem.1 hl)
    rcases hs.prec _ _ _ hT ha with h' | ⟨l', z, hl', hT', -, ha'⟩
    · exact Or.inl (h.base.eq_state ht.le h')
    · exact Or.inr ⟨l', hmem.2 (hs.trans_label _ _ _ hT' ha'), hl', (huniq hT' ha').2.symm⟩
  · intro l hl
    have ⟨hT, ha⟩ := hp l (hmem.1 hl)
    rcases hs.eff _ _ _ hT ha with h' | ⟨l', z, hl', hT', -, ha'⟩
    · exact Or.inl (h.base.eq_state ht h')
    · exact Or.inr ⟨l', hmem.2 (hs.trans_label _ _ _ hT' ha'), hl', (huniq hT' ha').1.symm⟩
  · intro j hj l hl hjl hne hsrc
    set x := (p j).1
    obtain ⟨k, hjk, hkl, z, hT, -, ha⟩ := chain_blocks (α := α)
      (Fv := fun k => a (aux t i k x))
      (opp := fun k => ∃ y, F.T i x k y ∧ y ≠ x ∧ a (trans t i x k y))
      (req := fun k => ∃ y, F.T i x k y ∧ a (trans t i x k y))
      (ach := fun k => ∃ z, F.T i z k x ∧ z ≠ x ∧ a (trans t i z k x))
      (fun k hk ⟨y, hT, hne, ha⟩ => hs.opp k hk x y hT hne ha)
      (fun k k' hkk' hF ⟨y, hT, ha⟩ => hs.req k k' hkk' x y hT hF ha)
      (fun k k' hkk' hk' hF => hs.ach k k' hkk' hk' x hF)
      hjl ⟨(p j).2, (hp j (hmem.1 hj)).1, hne, (hp j (hmem.1 hj)).2⟩
      ⟨(p l).2, hsrc ▸ (hp l (hmem.1 hl)).1, hsrc ▸ (hp l (hmem.1 hl)).2⟩
    exact ⟨k, hmem.2 (hs.trans_label _ _ _ hT ha), hjk, hkl, (huniq hT ha).2.symm⟩
  · intro hw
    have hnone : ∀ l, ¬ a (label t l) := fun l hl => by
      have := hmem.2 hl; rw [show w = [] from hw] at this; simp at this
    exact h.base.eq_state ht (hs.frame s0 (h.base.state_spec ht.le i) hnone)

theorem Model.hasExStepPlan {N : ℕ} {a : Assignment (Var ι α σ)} (h : Model F N a) :
    F.HasExStepPlan N := by
  refine hasExStepPlan_of_runs (h.base.state F N) (selected label a) ?_ ?_
    (fun _ _ => selected_pairwise) (fun t ht i => h.step_run ht i)
  · intro i
    obtain ⟨s, hs, ha⟩ := h.base.init i
    exact h.base.eq_state (Nat.zero_le _) ha ▸ hs
  · intro i
    obtain ⟨s, hs, ha⟩ := h.base.goal i
    exact h.base.eq_state le_rfl ha ▸ hs

/-- **Soundness of TAV**: every model of the encoding yields an `∃`-step plan of makespan
`N`. -/
theorem sound {N : ℕ} (h : (cnf F N).Satisfiable) : F.HasExStepPlan N := by
  obtain ⟨a, ha⟩ := h
  exact (sat_cnf_iff.1 ha).hasExStepPlan

/-! ## Completeness -/

/-- The assignment induced by an `∃`-step plan. -/
def assignmentOf {N : ℕ} (P : PlanData F N) : Assignment (Var ι α σ)
  | .state t i s => P.stateVal t i s
  | .label t l => P.labelVal t l
  | .trans t i x l y => l ∈ P.ws t ∧ x = (P.run t i).before l ∧ y = (P.run t i).after l
  | .aux t i k x => (P.run t i).after k ≠ x

omit [Fintype α] in
theorem model_assignmentOf {N : ℕ} (P : PlanData F N) : Model F N (assignmentOf P) := by
  refine ⟨P.baseModel (fun _ _ _ => Iff.rfl), fun t ht i => ?_⟩
  have hw := P.sorted t
  set R := P.run t i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro l x y x' y' - - ⟨-, rfl, rfl⟩ ⟨-, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · intro l hl; exact ⟨_, _, R.trans_mem hw hl, hl, rfl, rfl⟩
  · rintro x l y - ⟨hl, -⟩; exact hl
  · rintro x l y - ⟨hl, rfl, rfl⟩
    rcases R.pre hw hl with h | ⟨l', hl', hlt, h1, h2⟩
    · exact Or.inl (h.trans (P.run_start t ht i))
    · exact Or.inr ⟨l', _, hlt, h1 ▸ R.trans_mem hw hl', h2, hl', rfl, h1.symm⟩
  · rintro x l y - ⟨hl, rfl, rfl⟩
    rcases R.eff hw hl with h | ⟨l', hl', hlt, h1, h2⟩
    · exact Or.inl (h.trans (P.run_end t ht i))
    · exact Or.inr ⟨l', _, hlt, h1 ▸ R.trans_mem hw hl', h2, hl', h1.symm, rfl⟩
  · rintro x hx hl
    have hnil : P.ws t = [] := List.eq_nil_iff_forall_not_mem.2 hl
    have h1 := P.run_end t ht i
    rw [show (P.ws t).length = 0 by simp [hnil], P.run_start t ht i] at h1
    exact (show x = P.q t i from hx).trans h1
  · rintro k - x y - hne ⟨-, rfl, rfl⟩; exact hne
  · rintro k k' hkk' x y - hF ⟨-, rfl, -⟩; exact hF (R.before_of_covBy hkk').symm
  · rintro k k' hkk' - x hF
    by_cases h : R.after k' = x
    · right
      have hk' : k' ∈ P.ws t := by
        by_contra hk'
        exact hF (by rw [← R.before_of_covBy hkk', ← R.after_of_not_mem hk', h])
      refine ⟨R.before k', h ▸ R.trans_mem hw hk', ?_, hk', rfl, h.symm⟩
      rw [R.before_of_covBy hkk']; exact hF
    · exact Or.inl h

omit [Fintype α] in
/-- **Completeness of TAV**: every `∃`-step plan of makespan `N` yields a model. -/
theorem complete {N : ℕ} (h : F.HasExStepPlan N) : (cnf F N).Satisfiable := by
  obtain ⟨P⟩ := h.planData
  exact ⟨assignmentOf P, sat_cnf_iff.2 (model_assignmentOf P)⟩

/-- **Correctness of TAV.** The encoding with horizon `N` is satisfiable iff the FTS has an
`∃`-step plan of makespan `N`. -/
theorem correct {N : ℕ} : (cnf F N).Satisfiable ↔ F.HasExStepPlan N :=
  ⟨sound, complete⟩

/-- Plans can be read off models. -/
theorem exists_plan_of_satisfiable {N : ℕ} (h : (cnf F N).Satisfiable) : ∃ π, F.IsPlan π :=
  (sound h).exists_plan

omit [Fintype α] in
/-- If there is a plan of length at most `N`, the encoding with horizon `N` is satisfiable. -/
theorem satisfiable_of_plan {N : ℕ} {π : List α} (h : F.IsPlan π) (hN : π.length ≤ N) :
    (cnf F N).Satisfiable :=
  complete (h.hasExStepPlan hN)

end FtsSat.TAV
