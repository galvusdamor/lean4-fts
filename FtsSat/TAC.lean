/-
# Encoding 2: Transitions as Constraints (TAC)

Section "Encodings / Transitions as Constraints" of the paper.  Instead of one variable per
transition, there is a *source* variable `s^t_{x,l}` for every state `x` with an outgoing
`l`-transition and a *target* variable `s^t_{l,y}` for every state `y` with an incoming
`l`-transition, plus the auxiliary variables `F^t_{l,s}`.

The opposer / requirer / achiever sets are redefined in terms of these variables.  **Note:** the
paper defines the achievers as `A_{l,s_i} = {s_{l,j} | (s_i,l,s_j) ∈ T, i ≠ j}`, which is
literally the same set as the opposers `O_{l,s_i}` (and with that definition the encoding is
*not* complete).  We use the evidently intended definition
`A_{l,s_i} = {s_{l,i} | (s_j,l,s_i) ∈ T, j ≠ i}` (target variables of transitions *into*
`s_i`), mirroring the TAV encoding.

As for TAV we formalise the encoding without the self-loop optimisation.
-/
import FtsSat.Base

namespace FtsSat.TAC

open SAT

universe u v w

/-- The variables of the TAC encoding. -/
inductive Var (ι : Type u) (α : Type v) (σ : ι → Type w) : Type (max u v w)
  /-- `s^t`: factor `i` is in state `s` at time `t`. -/
  | state (t : ℕ) (i : ι) (s : σ i)
  /-- `l^t`: label `l` is selected at time step `t`. -/
  | label (t : ℕ) (l : α)
  /-- `s^t_{x,l}`: a transition of `l` leaving `x` is used (in factor `i`). -/
  | src (t : ℕ) (i : ι) (x : σ i) (l : α)
  /-- `s^t_{l,y}`: a transition of `l` entering `y` is used (in factor `i`). -/
  | tgt (t : ℕ) (i : ι) (l : α) (y : σ i)
  /-- `F^t_{l,s}` (for factor `i`). -/
  | aux (t : ℕ) (i : ι) (l : α) (s : σ i)

variable {ι : Type u} {α : Type v} {σ : ι → Type w} [LinearOrder α] (F : FTS ι α σ)

open Var

/-- `x` has an outgoing `l`-transition in factor `i`. -/
def HasOut (i : ι) (x : σ i) (l : α) : Prop := ∃ y, F.T i x l y

/-- `y` has an incoming `l`-transition in factor `i`. -/
def HasIn (i : ι) (y : σ i) (l : α) : Prop := ∃ x, F.T i x l y

/-- The clauses of the TAC encoding for factor `i` and time step `t`. -/
def stepCNF (t : ℕ) (i : ι) : CNF (Var ι α σ) :=
  -- (atMostOneSourceVar)
  (⋃ l, atMostOne {x | HasOut F i x l} (fun x => src t i x l)) ∪
  -- (atMostOneTargetVar)
  (⋃ l, atMostOne {y | HasIn F i y l} (fun y => tgt t i l y)) ∪
  -- (transitions): `s_{x,l} → ⋁_{(x,l,y) ∈ T} s_{l,y}`
  (⋃ (x) (l) (_ : HasOut F i x l), CNF.imp {src t i x l} ((tgt t i l ·) '' {y | F.T i x l y})) ∪
  -- (split_labelConsistency): `⋁ s_{x,l} ↔ l ↔ ⋁ s_{l,y}`
  (⋃ (x) (l) (_ : HasOut F i x l), CNF.imp {src t i x l} {label t l}) ∪
  (⋃ l, CNF.imp {label t l} ((src t i · l) '' {x | HasOut F i x l})) ∪
  (⋃ (y) (l) (_ : HasIn F i y l), CNF.imp {tgt t i l y} {label t l}) ∪
  (⋃ l, CNF.imp {label t l} ((tgt t i l ·) '' {y | HasIn F i y l})) ∪
  -- (split_prec)
  (⋃ (x) (l) (_ : HasOut F i x l), CNF.imp {src t i x l}
    (insert (state t i x) ((tgt t i · x) '' {l' | l' < l ∧ ∃ z, F.T i z l' x ∧ z ≠ x}))) ∪
  -- (split_eff)
  (⋃ (y) (l) (_ : HasIn F i y l), CNF.imp {tgt t i l y}
    (insert (state (t + 1) i y)
      ((src t i y ·) '' {l' | l < l' ∧ ∃ z, F.T i y l' z ∧ z ≠ y}))) ∪
  -- frame axiom
  (⋃ x, CNF.imp {state t i x} (insert (state (t + 1) i x) (Set.range (label t)))) ∪
  -- (opposers), `O_{k,x} = {s_{k,y} | (x,k,y) ∈ T, y ≠ x}`
  (⋃ (k) (_ : ¬ IsMax k) (x) (y) (_ : F.T i x k y) (_ : y ≠ x),
    CNF.imp {tgt t i k y} {aux t i k x}) ∪
  -- (requirers), `R_{k',x} = {s_{x,k'} | (x,k',y) ∈ T}`
  (⋃ (k) (k') (_ : k ⋖ k') (x) (_ : HasOut F i x k'), CNF.imp {aux t i k x, src t i x k'} ∅) ∪
  -- (achievers), `A_{k',x} = {s_{k',x} | (z,k',x) ∈ T, z ≠ x}`
  (⋃ (k) (k') (_ : k ⋖ k') (_ : ¬ IsMax k') (x),
    CNF.imp {aux t i k x}
      (insert (aux t i k' x) ((tgt t i k' ·) '' {y | y = x ∧ ∃ z, F.T i z k' x ∧ z ≠ x})))

/-- The TAC encoding for horizon `N`. -/
def cnf (N : ℕ) : CNF (Var ι α σ) :=
  baseCNF F N state ∪ ⋃ (t) (_ : t < N) (i), stepCNF F t i

/-- The meaning of `stepCNF F t i`, constraint by constraint. -/
structure StepModel (t : ℕ) (i : ι) (a : Assignment (Var ι α σ)) : Prop where
  amo_src : ∀ l x x', HasOut F i x l → HasOut F i x' l → a (src t i x l) → a (src t i x' l) →
    x = x'
  amo_tgt : ∀ l y y', HasIn F i y l → HasIn F i y' l → a (tgt t i l y) → a (tgt t i l y') →
    y = y'
  trans : ∀ x l, HasOut F i x l → a (src t i x l) → ∃ y, F.T i x l y ∧ a (tgt t i l y)
  src_label : ∀ x l, HasOut F i x l → a (src t i x l) → a (label t l)
  label_src : ∀ l, a (label t l) → ∃ x, HasOut F i x l ∧ a (src t i x l)
  tgt_label : ∀ y l, HasIn F i y l → a (tgt t i l y) → a (label t l)
  label_tgt : ∀ l, a (label t l) → ∃ y, HasIn F i y l ∧ a (tgt t i l y)
  prec : ∀ x l, HasOut F i x l → a (src t i x l) →
    a (state t i x) ∨ ∃ l', l' < l ∧ (∃ z, F.T i z l' x ∧ z ≠ x) ∧ a (tgt t i l' x)
  eff : ∀ y l, HasIn F i y l → a (tgt t i l y) →
    a (state (t + 1) i y) ∨ ∃ l', l < l' ∧ (∃ z, F.T i y l' z ∧ z ≠ y) ∧ a (src t i y l')
  frame : ∀ x, a (state t i x) → (∀ l, ¬ a (label t l)) → a (state (t + 1) i x)
  opp : ∀ k, ¬ IsMax k → ∀ x y, F.T i x k y → y ≠ x → a (tgt t i k y) → a (aux t i k x)
  req : ∀ k k', k ⋖ k' → ∀ x, HasOut F i x k' → a (aux t i k x) → ¬ a (src t i x k')
  ach : ∀ k k', k ⋖ k' → ¬ IsMax k' → ∀ x, a (aux t i k x) →
    a (aux t i k' x) ∨ (∃ z, F.T i z k' x ∧ z ≠ x) ∧ a (tgt t i k' x)

/-- The meaning of the whole encoding. -/
structure Model (N : ℕ) (a : Assignment (Var ι α σ)) : Prop where
  base : BaseModel F N state a
  step : ∀ t < N, ∀ i, StepModel F t i a

variable {F}

theorem sat_stepCNF_iff {t : ℕ} {i : ι} {a : Assignment (Var ι α σ)} :
    CNF.Sat a (stepCNF F t i) ↔ StepModel F t i a := by
  simp only [stepCNF, CNF.sat_union, CNF.sat_iUnion, CNF.sat_imp, sat_atMostOne,
    Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, Set.mem_insert_iff, exists_eq_or_imp,
    Set.mem_range, exists_exists_eq_and, Set.mem_empty_iff_false, false_and, exists_false,
    imp_false, forall_eq_or_imp, exists_eq_left, Set.exists_mem_image, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨fun l x x' hx hx' => h1 l x hx x' hx', fun l y y' hy hy' => h2 l y hy y' hy',
      fun x l hx => h3 x l hx, fun x l hx => h4 x l hx, h5, fun y l hy => h6 y l hy, h7,
      fun x l hx => h8 x l hx, fun y l hy => h9 y l hy, ?_, h11, ?_, h13⟩
    · intro x hx hl
      rcases h10 x hx with h | ⟨l, hl'⟩
      · exact h
      · exact absurd hl' (hl l)
    · intro k k' hkk' x hx hF ha; exact h12 k k' hkk' x hx ⟨hF, ha⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨fun l x hx x' hx' => h1 l x x' hx hx', fun l y hy y' hy' => h2 l y y' hy hy',
      fun x l hx => h3 x l hx, fun x l hx => h4 x l hx, h5, fun y l hy => h6 y l hy, h7,
      fun x l hx => h8 x l hx, fun y l hy => h9 y l hy, ?_, h11, ?_, h13⟩
    · intro x hx
      by_cases hl : ∃ l, a (label t l)
      · exact Or.inr hl
      · push Not at hl; exact Or.inl (h10 x hx hl)
    · intro k k' hkk' x hx hF; exact h12 k k' hkk' x hx hF.1 hF.2

/-- The clauses of the encoding mean exactly the constraints listed in `Model`. -/
theorem sat_cnf_iff {N : ℕ} {a : Assignment (Var ι α σ)} :
    CNF.Sat a (cnf F N) ↔ Model F N a := by
  simp only [cnf, CNF.sat_union, sat_baseCNF_iff, CNF.sat_iUnion, sat_stepCNF_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-! ## Soundness -/

variable [Fintype α]

theorem Model.step_run {N : ℕ} {a : Assignment (Var ι α σ)} (h : Model F N a) {t : ℕ}
    (ht : t < N) (i : ι) :
    h.base.state F N (t + 1) i ∈ (F.factor i).evalFrom {h.base.state F N t i}
      (selected label a t) := by
  classical
  have hs := h.step t ht i
  set s0 := h.base.state F N t i
  set w := selected label a t
  -- the transition chosen for every selected label
  have hex : ∀ l, ∃ p : σ i × σ i, a (label t l) →
      F.T i p.1 l p.2 ∧ a (src t i p.1 l) ∧ a (tgt t i l p.2) := fun l => by
    by_cases hl : a (label t l)
    · obtain ⟨x, hx, hax⟩ := hs.label_src l hl
      obtain ⟨y, hT, hay⟩ := hs.trans x l hx hax
      exact ⟨(x, y), fun _ => ⟨hT, hax, hay⟩⟩
    · exact ⟨(s0, s0), fun h => absurd h hl⟩
  choose p hp using hex
  have hmem : ∀ {l}, l ∈ w ↔ a (label t l) := mem_selected
  have huS : ∀ {x l}, HasOut F i x l → a (src t i x l) → x = (p l).1 := fun {x l} hx ha => by
    have hl := hs.src_label x l hx ha
    exact hs.amo_src l x _ hx ⟨_, (hp l hl).1⟩ ha (hp l hl).2.1
  have huT : ∀ {y l}, HasIn F i y l → a (tgt t i l y) → y = (p l).2 := fun {y l} hy ha => by
    have hl := hs.tgt_label y l hy ha
    exact hs.amo_tgt l y _ hy ⟨_, (hp l hl).1⟩ ha (hp l hl).2.2
  apply chain_sound selected_pairwise (fun l => (p l).1) (fun l => (p l).2)
  · intro l hl; exact (hp l (hmem.1 hl)).1
  · intro l hl
    obtain ⟨hT, ha, -⟩ := hp l (hmem.1 hl)
    rcases hs.prec _ _ ⟨_, hT⟩ ha with h' | ⟨l', hl', ⟨z, hT', -⟩, ha'⟩
    · exact Or.inl (h.base.eq_state ht.le h')
    · exact Or.inr ⟨l', hmem.2 (hs.tgt_label _ _ ⟨z, hT'⟩ ha'), hl', (huT ⟨z, hT'⟩ ha').symm⟩
  · intro l hl
    obtain ⟨hT, -, ha⟩ := hp l (hmem.1 hl)
    rcases hs.eff _ _ ⟨_, hT⟩ ha with h' | ⟨l', hl', ⟨z, hT', -⟩, ha'⟩
    · exact Or.inl (h.base.eq_state ht h')
    · exact Or.inr ⟨l', hmem.2 (hs.src_label _ _ ⟨z, hT'⟩ ha'), hl', (huS ⟨z, hT'⟩ ha').symm⟩
  · intro j hj l hl hjl hne hsrc
    set x := (p j).1
    obtain ⟨k, hjk, hkl, ⟨z, hT, -⟩, ha⟩ := chain_blocks (α := α)
      (Fv := fun k => a (aux t i k x))
      (opp := fun k => ∃ y, F.T i x k y ∧ y ≠ x ∧ a (tgt t i k y))
      (req := fun k => HasOut F i x k ∧ a (src t i x k))
      (ach := fun k => (∃ z, F.T i z k x ∧ z ≠ x) ∧ a (tgt t i k x))
      (fun k hk ⟨y, hT, hne, ha⟩ => hs.opp k hk x y hT hne ha)
      (fun k k' hkk' hF ⟨hx, ha⟩ => hs.req k k' hkk' x hx hF ha)
      (fun k k' hkk' hk' hF => hs.ach k k' hkk' hk' x hF)
      hjl ⟨(p j).2, (hp j (hmem.1 hj)).1, hne, (hp j (hmem.1 hj)).2.2⟩
      ⟨⟨_, hsrc ▸ (hp l (hmem.1 hl)).1⟩, hsrc ▸ (hp l (hmem.1 hl)).2.1⟩
    exact ⟨k, hmem.2 (hs.tgt_label _ _ ⟨z, hT⟩ ha), hjk, hkl, (huT ⟨z, hT⟩ ha).symm⟩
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

/-- **Soundness of TAC**: every model of the encoding yields an `∃`-step plan of makespan
`N`. -/
theorem sound {N : ℕ} (h : (cnf F N).Satisfiable) : F.HasExStepPlan N := by
  obtain ⟨a, ha⟩ := h
  exact (sat_cnf_iff.1 ha).hasExStepPlan

/-! ## Completeness -/

/-- The assignment induced by an `∃`-step plan. -/
def assignmentOf {N : ℕ} (P : PlanData F N) : Assignment (Var ι α σ)
  | .state t i s => P.stateVal t i s
  | .label t l => P.labelVal t l
  | .src t i x l => l ∈ P.ws t ∧ x = (P.run t i).before l
  | .tgt t i l y => l ∈ P.ws t ∧ y = (P.run t i).after l
  | .aux t i k x => (P.run t i).after k ≠ x

omit [Fintype α] in
theorem model_assignmentOf {N : ℕ} (P : PlanData F N) : Model F N (assignmentOf P) := by
  refine ⟨P.baseModel (fun _ _ _ => Iff.rfl), fun t ht i => ?_⟩
  have hw := P.sorted t
  set R := P.run t i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro l x x' - - ⟨-, rfl⟩ ⟨-, rfl⟩; rfl
  · rintro l y y' - - ⟨-, rfl⟩ ⟨-, rfl⟩; rfl
  · rintro x l - ⟨hl, rfl⟩; exact ⟨_, R.trans_mem hw hl, hl, rfl⟩
  · rintro x l - ⟨hl, -⟩; exact hl
  · intro l hl; exact ⟨_, ⟨_, R.trans_mem hw hl⟩, hl, rfl⟩
  · rintro y l - ⟨hl, -⟩; exact hl
  · intro l hl; exact ⟨_, ⟨_, R.trans_mem hw hl⟩, hl, rfl⟩
  · rintro x l - ⟨hl, rfl⟩
    rcases R.pre hw hl with h | ⟨l', hl', hlt, h1, h2⟩
    · exact Or.inl (h.trans (P.run_start t ht i))
    · exact Or.inr ⟨l', hlt, ⟨_, h1 ▸ R.trans_mem hw hl', h2⟩, hl', h1.symm⟩
  · rintro y l - ⟨hl, rfl⟩
    rcases R.eff hw hl with h | ⟨l', hl', hlt, h1, h2⟩
    · exact Or.inl (h.trans (P.run_end t ht i))
    · exact Or.inr ⟨l', hlt, ⟨_, h1 ▸ R.trans_mem hw hl', h2⟩, hl', h1.symm⟩
  · rintro x hx hl
    have hnil : P.ws t = [] := List.eq_nil_iff_forall_not_mem.2 hl
    have h1 := P.run_end t ht i
    rw [show (P.ws t).length = 0 by simp [hnil], P.run_start t ht i] at h1
    exact (show x = P.q t i from hx).trans h1
  · rintro k - x y - hne ⟨-, rfl⟩; exact hne
  · rintro k k' hkk' x - hF ⟨-, rfl⟩; exact hF (R.before_of_covBy hkk').symm
  · rintro k k' hkk' - x hF
    by_cases h : R.after k' = x
    · right
      have hk' : k' ∈ P.ws t := by
        by_contra hk'
        exact hF (by rw [← R.before_of_covBy hkk', ← R.after_of_not_mem hk', h])
      refine ⟨⟨R.before k', h ▸ R.trans_mem hw hk', ?_⟩, hk', h.symm⟩
      rw [R.before_of_covBy hkk']; exact hF
    · exact Or.inl h

omit [Fintype α] in
/-- **Completeness of TAC**: every `∃`-step plan of makespan `N` yields a model. -/
theorem complete {N : ℕ} (h : F.HasExStepPlan N) : (cnf F N).Satisfiable := by
  obtain ⟨P⟩ := h.planData
  exact ⟨assignmentOf P, sat_cnf_iff.2 (model_assignmentOf P)⟩

/-- **Correctness of TAC.** The encoding with horizon `N` is satisfiable iff the FTS has an
`∃`-step plan of makespan `N`. -/
theorem correct {N : ℕ} : (cnf F N).Satisfiable ↔ F.HasExStepPlan N :=
  ⟨sound, complete⟩

theorem exists_plan_of_satisfiable {N : ℕ} (h : (cnf F N).Satisfiable) : ∃ π, F.IsPlan π :=
  (sound h).exists_plan

omit [Fintype α] in
theorem satisfiable_of_plan {N : ℕ} {π : List α} (h : F.IsPlan π) (hN : π.length ≤ N) :
    (cnf F N).Satisfiable :=
  complete (h.hasExStepPlan hN)

end FtsSat.TAC
