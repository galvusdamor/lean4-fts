/-
# IJCAI 2026 encodings with the self-loop optimisation (Sections 4.3 and 5)

With the self-loop optimisation, constraint (5) is dropped and every factor `k` gets two
auxiliary variables `SL^t_k`, `NS^t_k` with constraints

* (14) `s^t → (SL^t_k ↔ s^{t+1})`,
* (15) `¬SL^t_k → ⋁_{l ∈ L→_k} l^t`,
* (16) `l^t → ⋁_{(s,l,s) ∈ T_k} s^t` and the same for `t+1`, for relevant `l ∈ L◦_k`,
* (17) `NS^t_k → ⋁_{l ∈ L→_k} l^t` and `¬NS^t_k → ¬l^t` for `l ∈ L→_k`.

The transition relation of the moving labels `L→_k` is encoded by a local clause family over
`s^t`, `l^t`, `s^{t+1}`, `NS^t_k` (Section 4.3: occurrences of labels of `L◦_k` are replaced by
`¬NS^t_k`).  Labels are selected according to one of three modes:

* `seq`:    (6), at most one label per step (sequential plans, Sec. 4.3),
* `slpar`:  (18), per factor at most one label of `L→_k` (self-loop parallelism, Sec. 5.1),
* `chains`: (19)–(22) (chains parallelism, Sec. 5.2).

We prove, for every local family satisfying a validity and an exclusion condition, that the
encoding is satisfiable iff there is a `ParPlan`: a sequence of `N` label sets whose steps are
legal in every factor (`LegalStep`) and satisfy the mode's condition.  `ParPlan`s are
`∀`-step plans: every ordering of every step is a plan (`ParPlan.isPlan`, Theorem 1 of the
paper).  For `seq`, `ParPlan`s are exactly the plans of length `≤ N` (`seq_iff`).
-/
import FtsSat.IJCAI.Common

namespace FtsSat.IJCAI.SelfLoop

open SAT

universe u v w

variable {ι : Type u} {α : Type v} {σ : ι → Type w} (F : FTS ι α σ)

/-- How labels may be combined in one time step. -/
inductive Mode
  | seq
  | slpar
  | chains
  deriving DecidableEq

/-- At most one selected moving label in factor `i`. -/
def AtMostOneMoving (i : ι) (A : α → Prop) : Prop :=
  ∀ l l', A l → A l' → Moving F i l → Moving F i l' → l = l'

/-- The per-factor condition of each mode. -/
def StepCond : Mode → (i : ι) → (α → Prop) → σ i → Prop
  | .seq, i, A, _ => AtMostOneMoving F i A
  | .slpar, i, A, _ => AtMostOneMoving F i A
  | .chains, i, A, y => ChainsCond F i A y

theorem StepCond.chainsCond {m : Mode} {i : ι} {A : α → Prop} {y : σ i}
    (h : StepCond F m i A y) : ChainsCond F i A y := by
  cases m
  · exact Or.inl h
  · exact Or.inl h
  · exact h

/-- A local family of clauses encoding the transitions of the moving labels. -/
structure LocalFamily (m : Mode) where
  fam : (i : ι) → CNF (LVar (σ i) α)
  /-- every legal step satisfies the clauses -/
  valid : ∀ i x A y, LegalStep F i x A y → StepCond F m i A y →
    CNF.Sat (pt x A y (∃ l, A l ∧ Moving F i l)) (fam i)
  /-- a selected moving label without a transition from `x` to `y` violates some clause -/
  excl : ∀ i x A y l, (m ≠ .chains → AtMostOneMoving F i A) → A l → Moving F i l →
    ¬ F.T i x l y → ¬ CNF.Sat (pt x A y (∃ l, A l ∧ Moving F i l)) (fam i)

open Var

/-- Constraints (14)–(17) for factor `i` and time step `t`. -/
def coreCNF (t : ℕ) (i : ι) : CNF (Var ι α σ) :=
  -- (14)
  (⋃ s, CNF.imp {state t i s, sl t i} {state (t + 1) i s}) ∪
  (⋃ s, CNF.imp {state t i s, state (t + 1) i s} {sl t i}) ∪
  -- (15)
  CNF.imp ∅ (insert (sl t i) ((label t ·) '' {l | Moving F i l})) ∪
  -- (16), at `t` and at `t + 1`
  (⋃ (l) (_ : ¬ Moving F i l) (_ : ¬ Irrelevant F i l),
    CNF.imp {label t l} ((state t i ·) '' {s | F.T i s l s})) ∪
  (⋃ (l) (_ : ¬ Moving F i l) (_ : ¬ Irrelevant F i l),
    CNF.imp {label t l} ((state (t + 1) i ·) '' {s | F.T i s l s})) ∪
  -- (17)
  CNF.imp {ns t i} ((label t ·) '' {l | Moving F i l}) ∪
  (⋃ (l) (_ : Moving F i l), CNF.imp {label t l} {ns t i})

/-- The labels with a transition into `y` from another state (`L_j` in Sec. 5.2). -/
def Into (i : ι) (y : σ i) : Set α := {l | ∃ x, x ≠ y ∧ F.T i x l y}

variable [LinearOrder α]

/-- `l` is the last element of `S`. -/
def IsMaxIn (S : Set α) (l : α) : Prop := ∀ m ∈ S, m ≤ l

/-- `l` is the successor of `k` in `S`. -/
def NextIn (S : Set α) (k l : α) : Prop := k ∈ S ∧ l ∈ S ∧ k < l ∧ ∀ m ∈ S, k < m → l ≤ m

/-- Constraints (19)–(22) for factor `i`, target state `y` and time step `t`, with
`L_j = Into F i y` ordered by the label order.  `hf t i y l` is `h^i` and `hb t i y l` is
`h'^i` for `l = l_i`. -/
def chainCNF (t : ℕ) (i : ι) (y : σ i) : CNF (Var ι α σ) :=
  -- (19)
  (⋃ (l) (_ : l ∈ Into F i y) (_ : ¬ IsMaxIn (Into F i y) l),
    CNF.imp {label t l, state (t + 1) i y} {hf t i y l}) ∪
  (⋃ (k) (l) (_ : NextIn (Into F i y) k l),
    CNF.imp {label t l, state (t + 1) i y} {hb t i y k}) ∪
  -- (20)
  (⋃ (k) (l) (_ : NextIn (Into F i y) k l) (_ : ¬ IsMaxIn (Into F i y) l),
    CNF.imp {hf t i y k} {hf t i y l}) ∪
  -- (21)
  (⋃ (k) (l) (_ : NextIn (Into F i y) k l) (_ : ¬ IsMaxIn (Into F i y) l),
    CNF.imp {hb t i y l} {hb t i y k}) ∪
  -- (22)
  (⋃ (k) (l) (_ : NextIn (Into F i y) k l) (_ : ¬ F.T i y l y),
    CNF.imp {hf t i y k, label t l} ∅) ∪
  (⋃ (l) (_ : l ∈ Into F i y) (_ : ¬ IsMaxIn (Into F i y) l) (_ : ¬ F.T i y l y),
    CNF.imp {hb t i y l, label t l} ∅)

/-- The label-selection constraints of each mode at time step `t`. -/
def modeCNF : Mode → ℕ → CNF (Var ι α σ)
  | .seq, t => atMostOne Set.univ (label t)
  | .slpar, t => ⋃ i, atMostOne {l | Moving F i l} (label t)
  | .chains, t => ⋃ (i) (y), chainCNF F t i y

variable {F}

/-- The encoding with the self-loop optimisation, mode `m`, local family `Φ`, horizon `N`. -/
def cnf {m : Mode} (Φ : LocalFamily F m) (N : ℕ) : CNF (Var ι α σ) :=
  baseCNF F N state ∪
    ⋃ (t) (_ : t < N), (modeCNF F m t ∪ ⋃ i, (coreCNF F t i ∪ (Φ.fam i).map (embed t i)))

variable (F) in
/-- A plan with parallel steps: `N` label sets, each legal in every factor and satisfying the
mode's condition (and, for `seq`, containing at most one label). -/
structure ParPlan (m : Mode) (N : ℕ) where
  q : ℕ → ∀ i, σ i
  A : ℕ → α → Prop
  start : ∀ i, q 0 i ∈ (F.factor i).start
  goal : ∀ i, q N i ∈ (F.factor i).accept
  legal : ∀ t < N, ∀ i, LegalStep F i (q t i) (A t) (q (t + 1) i)
  cond : ∀ t < N, ∀ i, StepCond F m i (A t) (q (t + 1) i)
  glob : m = .seq → ∀ t < N, ∀ l l', A t l → A t l' → l = l'

/-! ## Meaning of the clauses -/

omit [LinearOrder α] in
theorem sat_coreCNF_iff {t : ℕ} {i : ι} {a : Assignment (Var ι α σ)} :
    CNF.Sat a (coreCNF F t i) ↔
      (∀ s, a (state t i s) → a (sl t i) → a (state (t + 1) i s)) ∧
      (∀ s, a (state t i s) → a (state (t + 1) i s) → a (sl t i)) ∧
      (a (sl t i) ∨ ∃ l, Moving F i l ∧ a (label t l)) ∧
      (∀ l, ¬ Moving F i l → ¬ Irrelevant F i l → a (label t l) →
        ∃ s, F.T i s l s ∧ a (state t i s)) ∧
      (∀ l, ¬ Moving F i l → ¬ Irrelevant F i l → a (label t l) →
        ∃ s, F.T i s l s ∧ a (state (t + 1) i s)) ∧
      (a (ns t i) → ∃ l, Moving F i l ∧ a (label t l)) ∧
      (∀ l, Moving F i l → a (label t l) → a (ns t i)) := by
  simp only [coreCNF, CNF.sat_union, CNF.sat_iUnion, CNF.sat_imp, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, true_implies, exists_eq_or_imp, Set.exists_mem_image,
    Set.mem_ofPred_eq, and_imp, and_assoc, exists_eq_left]

theorem sat_chainCNF_iff {t : ℕ} {i : ι} {y : σ i} {a : Assignment (Var ι α σ)} :
    CNF.Sat a (chainCNF F t i y) ↔
      (∀ l ∈ Into F i y, ¬ IsMaxIn (Into F i y) l → a (label t l) → a (state (t + 1) i y) →
        a (hf t i y l)) ∧
      (∀ k l, NextIn (Into F i y) k l → a (label t l) → a (state (t + 1) i y) →
        a (hb t i y k)) ∧
      (∀ k l, NextIn (Into F i y) k l → ¬ IsMaxIn (Into F i y) l → a (hf t i y k) →
        a (hf t i y l)) ∧
      (∀ k l, NextIn (Into F i y) k l → ¬ IsMaxIn (Into F i y) l → a (hb t i y l) →
        a (hb t i y k)) ∧
      (∀ k l, NextIn (Into F i y) k l → ¬ F.T i y l y → a (hf t i y k) → ¬ a (label t l)) ∧
      (∀ l ∈ Into F i y, ¬ IsMaxIn (Into F i y) l → ¬ F.T i y l y → a (hb t i y l) →
        ¬ a (label t l)) := by
  simp only [chainCNF, CNF.sat_union, CNF.sat_iUnion, CNF.sat_imp, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.mem_empty_iff_false, false_and,
    exists_false, imp_false, exists_eq_left, and_imp, and_assoc, not_and]

/-! ## Order lemmas for chains -/

section ChainOrder

variable [Fintype α]

theorem up_induction {S : Set α} {P : α → Prop} {l1 l2 : α} (hP : P l1)
    (hstep : ∀ k l, NextIn S k l → l < l2 → P k → P l) :
    ∀ k ∈ S, l1 ∈ S → l1 ≤ k → k < l2 → P k := by
  classical
  intro k
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    intro hk h1 h1k hk2
    rcases h1k.lt_or_eq with hlt | rfl
    · let T := Finset.univ.filter (fun m => m ∈ S ∧ m < k)
      have hne : T.Nonempty := ⟨l1, by simp [T, h1, hlt]⟩
      have hp : T.max' hne ∈ T := Finset.max'_mem _ _
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hnext : NextIn S (T.max' hne) k := by
        refine ⟨hp.1, hk, hp.2, fun m hm hpm => ?_⟩
        by_contra hmk
        push Not at hmk
        exact absurd (T.le_max' m (by simp [T, hm, hmk])) (not_le.2 hpm)
      have h1p : l1 ≤ T.max' hne := T.le_max' l1 (by simp [T, h1, hlt])
      exact hstep _ _ hnext hk2 (ih _ hp.2 hp.1 h1 h1p (hp.2.trans hk2))
    · exact hP

theorem down_induction {S : Set α} {Q : α → Prop} {u : α} (hQ : Q u)
    (hstep : ∀ k l, NextIn S k l → l ≤ u → Q l → Q k) :
    ∀ k ∈ S, u ∈ S → k ≤ u → Q k := by
  classical
  intro k
  induction k using WellFoundedGT.induction with
  | _ k ih =>
    intro hk hu hku
    rcases hku.lt_or_eq with hlt | rfl
    · let T := Finset.univ.filter (fun m => m ∈ S ∧ k < m)
      have hne : T.Nonempty := ⟨u, by simp [T, hu, hlt]⟩
      have hn : T.min' hne ∈ T := Finset.min'_mem _ _
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      have hnext : NextIn S k (T.min' hne) :=
        ⟨hk, hn.1, hn.2, fun m hm hkm => T.min'_le m (by simp [T, hm, hkm])⟩
      have hnu : T.min' hne ≤ u := T.min'_le u (by simp [T, hu, hlt])
      exact hstep _ _ hnext hnu (ih _ hn.2 hn.1 hu hnu)
    · exact hQ

/-- The previous element of `S` before `l` (for `l ∈ S` that is not minimal in `S`). -/
theorem exists_nextIn_of_lt {S : Set α} {k l : α} (hk : k ∈ S) (hl : l ∈ S) (hkl : k < l) :
    ∃ p, NextIn S p l ∧ k ≤ p := by
  classical
  let T := Finset.univ.filter (fun m => m ∈ S ∧ m < l)
  have hne : T.Nonempty := ⟨k, by simp [T, hk, hkl]⟩
  have hp : T.max' hne ∈ T := Finset.max'_mem _ _
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  refine ⟨T.max' hne, ⟨hp.1, hl, hp.2, fun m hm hpm => ?_⟩, T.le_max' k (by simp [T, hk, hkl])⟩
  by_contra hml
  push Not at hml
  exact absurd (T.le_max' m (by simp [T, hm, hml])) (not_le.2 hpm)

/-- **Soundness of the chain constraints (19)–(22)**: two different selected labels with a
transition into the target state `y` both have a self-loop in `y`. -/
theorem chain_loops {t : ℕ} {i : ι} {y : σ i} {a : Assignment (Var ι α σ)}
    (h : CNF.Sat a (chainCNF F t i y)) (hy : a (state (t + 1) i y)) {l1 l2 : α}
    (h1 : l1 ∈ Into F i y) (h2 : l2 ∈ Into F i y) (hlt : l1 < l2)
    (a1 : a (label t l1)) (a2 : a (label t l2)) : F.T i y l1 y ∧ F.T i y l2 y := by
  rw [sat_chainCNF_iff] at h
  obtain ⟨h19a, h19b, h20, h21, h22a, h22b⟩ := h
  have hnm : ∀ k, k < l2 → ¬ IsMaxIn (Into F i y) k := fun k hk hmax => absurd (hmax l2 h2)
    (not_le.2 hk)
  obtain ⟨p, hp, h1p⟩ := exists_nextIn_of_lt h1 h2 hlt
  constructor
  · -- `h'` propagates from `l2` down to `l1`
    by_contra hT
    have hbp : a (hb t i y p) := h19b p l2 hp a2 hy
    have hb1 := down_induction (S := Into F i y) (Q := fun k => a (hb t i y k)) hbp
      (fun k l hkl hlp hl => h21 k l hkl (hnm l (lt_of_le_of_lt hlp hp.2.2.1)) hl)
      l1 h1 hp.1 h1p
    exact h22b l1 h1 (hnm l1 hlt) hT hb1 a1
  · -- `h` propagates from `l1` up to `p`
    by_contra hT
    have hf1 : a (hf t i y l1) := h19a l1 h1 (hnm l1 hlt) a1 hy
    have hfp := up_induction (S := Into F i y) (P := fun k => a (hf t i y k)) hf1
      (fun k l hkl hl2 hk => h20 k l hkl (hnm l hl2) hk) p hp.1 h1 h1p hp.2.2.1
    exact h22a p l2 hp hT hfp a2

end ChainOrder

/-! ## Soundness -/

variable [Fintype α]

theorem sound {m : Mode} {Φ : LocalFamily F m} {N : ℕ} (h : (cnf Φ N).Satisfiable) :
    Nonempty (ParPlan F m N) := by
  classical
  obtain ⟨a, ha⟩ := h
  simp only [cnf, CNF.sat_union, sat_baseCNF_iff, CNF.sat_iUnion, CNF.sat_map] at ha
  obtain ⟨hb, hstep⟩ := ha
  set q := hb.state F N
  let A : ℕ → α → Prop := fun t l => a (label t l)
  -- the mode condition for `seq` and `slpar`
  have hamo : ∀ t < N, ∀ i, m ≠ .chains → AtMostOneMoving F i (A t) := by
    intro t ht i hm l l' hl hl' hlM hl'M
    have hmode := (hstep t ht).1
    cases m with
    | seq => exact (sat_atMostOne.1 hmode) l trivial l' trivial hl hl'
    | slpar =>
      exact (sat_atMostOne.1 ((CNF.sat_iUnion.1 hmode) i)) l hlM l' hl'M hl hl'
    | chains => exact absurd rfl hm
  -- legality of every step
  have hlegal : ∀ t < N, ∀ i, LegalStep F i (q t i) (A t) (q (t + 1) i) := by
    intro t ht i
    obtain ⟨h14a, h14b, h15, h16a, h16b, h17a, h17b⟩ := sat_coreCNF_iff.1 ((hstep t ht).2 i).1
    have hfam := ((hstep t ht).2 i).2
    rw [comp_embed_eq hb ht i] at hfam
    have hns : a (ns t i) = ∃ l, A t l ∧ Moving F i l :=
      propext ⟨fun h => let ⟨l, hM, hl⟩ := h17a h; ⟨l, hl, hM⟩,
        fun ⟨l, hl, hM⟩ => h17b l hM hl⟩
    rw [hns] at hfam
    refine ⟨fun l hl hM => ?_, fun l hl hM => ?_, fun hno => ?_⟩
    · by_contra hT
      exact Φ.excl i _ _ _ l (hamo t ht i) hl hM hT hfam
    · by_cases hirr : Irrelevant F i l
      · exact ⟨hirr _, hirr _⟩
      · obtain ⟨s, hs, has⟩ := h16a l hM hirr hl
        obtain ⟨s', hs', has'⟩ := h16b l hM hirr hl
        rw [hb.eq_state ht.le has] at hs
        rw [hb.eq_state ht has'] at hs'
        exact ⟨hs, hs'⟩
    · have hsl : a (sl t i) := by
        rcases h15 with h | ⟨l, hM, hl⟩
        · exact h
        · exact absurd hM (hno l hl)
      exact hb.eq_state ht (h14a _ (hb.state_spec ht.le i) hsl)
  refine ⟨⟨q, A, ?_, ?_, hlegal, ?_, ?_⟩⟩
  · intro i
    obtain ⟨s, hs, has⟩ := hb.init i
    rw [hb.eq_state (Nat.zero_le _) has] at hs; exact hs
  · intro i
    obtain ⟨s, hs, has⟩ := hb.goal i
    rw [hb.eq_state le_rfl has] at hs; exact hs
  · intro t ht i
    cases m with
    | seq => exact hamo t ht i (by decide)
    | slpar => exact hamo t ht i (by decide)
    | chains =>
      -- derive the chains condition
      have hch : CNF.Sat a (chainCNF F t i (q (t + 1) i)) := by
        have := (hstep t ht).1
        simp only [modeCNF, CNF.sat_iUnion] at this
        exact this i _
      have hy := hb.state_spec ht i
      have hL := hlegal t ht i
      by_cases hone : AtMostOneMoving F i (A t)
      · exact Or.inl hone
      · right
        intro l hl hM
        unfold AtMostOneMoving at hone
        push Not at hone
        obtain ⟨l1, l2, hl1, hl2, hM1, hM2, hne⟩ := hone
        -- some selected moving label different from `l`
        obtain ⟨l', hl', hM', hne'⟩ : ∃ l', A t l' ∧ Moving F i l' ∧ l' ≠ l := by
          by_cases h1 : l1 = l
          · exact ⟨l2, hl2, hM2, fun e => hne (h1.trans e.symm)⟩
          · exact ⟨l1, hl1, hM1, h1⟩
        by_cases hxy : q t i = q (t + 1) i
        · have := hL.moving l hl hM; rw [hxy] at this; exact this
        · have hin : ∀ k, A t k → Moving F i k → k ∈ Into F i (q (t + 1) i) :=
            fun k hk hkM => ⟨q t i, hxy, hL.moving k hk hkM⟩
          rcases lt_or_gt_of_ne hne' with hlt | hlt
          · exact (chain_loops hch hy (hin l' hl' hM') (hin l hl hM) hlt hl' hl).2
          · exact (chain_loops hch hy (hin l hl hM) (hin l' hl' hM') hlt hl hl').1
  · rintro rfl t ht l l' hl hl'
    exact (sat_atMostOne.1 (hstep t ht).1) l trivial l' trivial hl hl'

/-! ## Completeness -/

omit [Fintype α] in
theorem complete {m : Mode} {Φ : LocalFamily F m} {N : ℕ} (P : ParPlan F m N) :
    (cnf Φ N).Satisfiable := by
  let a : Assignment (Var ι α σ)
    | .state t i s => s = P.q t i
    | .label t l => P.A t l
    | .sl t i => P.q t i = P.q (t + 1) i
    | .ns t i => ∃ l, P.A t l ∧ Moving F i l
    | .hf t i y k => ∃ l, l ∈ Into F i y ∧ l ≤ k ∧ P.A t l ∧ y = P.q (t + 1) i
    | .hb t i y k => ∃ l, l ∈ Into F i y ∧ k < l ∧ P.A t l ∧ y = P.q (t + 1) i
  refine ⟨a, ?_⟩
  simp only [cnf, CNF.sat_union, sat_baseCNF_iff, CNF.sat_iUnion, CNF.sat_map]
  refine ⟨⟨fun t _ i => ⟨P.q t i, rfl, fun _ h => h⟩, fun i => ⟨P.q 0 i, P.start i, rfl⟩,
    fun i => ⟨P.q N i, P.goal i, rfl⟩⟩, fun t ht => ⟨?_, fun i => ⟨?_, ?_⟩⟩⟩
  · -- mode constraints
    cases m with
    | seq => exact sat_atMostOne.2 fun l _ l' _ hl hl' => P.glob rfl t ht l l' hl hl'
    | slpar =>
      exact CNF.sat_iUnion.2 fun i => sat_atMostOne.2 fun l hl l' hl' ha ha' =>
        P.cond t ht i l l' ha ha' hl hl'
    | chains =>
      refine CNF.sat_iUnion.2 fun i => CNF.sat_iUnion.2 fun y => sat_chainCNF_iff.2 ?_
      have hc : ChainsCond F i (P.A t) (P.q (t + 1) i) := P.cond t ht i
      -- two different selected labels of `Into` force self-loops at the target
      have hloop : ∀ k l, k ∈ Into F i (P.q (t + 1) i) → l ∈ Into F i (P.q (t + 1) i) →
          k ≠ l → P.A t k → P.A t l → F.T i (P.q (t + 1) i) l (P.q (t + 1) i) := by
        intro k l hk hl hkl hak hal
        have hMk : Moving F i k := let ⟨x, hx, hT⟩ := hk; ⟨x, _, hx, hT⟩
        have hMl : Moving F i l := let ⟨x, hx, hT⟩ := hl; ⟨x, _, hx, hT⟩
        rcases hc with hc | hc
        · exact absurd (hc k l hak hal hMk hMl) hkl
        · exact hc l hal hMl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro l hl _ hal hy; exact ⟨l, hl, le_rfl, hal, hy⟩
      · intro k l hkl hal hy; exact ⟨l, hkl.2.1, hkl.2.2.1, hal, hy⟩
      · rintro k l hkl - ⟨l', hl', hle, hal', hy⟩
        exact ⟨l', hl', hle.trans hkl.2.2.1.le, hal', hy⟩
      · rintro k l hkl - ⟨l', hl', hle, hal', hy⟩
        exact ⟨l', hl', hkl.2.2.1.trans hle, hal', hy⟩
      · rintro k l hkl hT ⟨l', hl', hle, hal', rfl⟩ hal
        exact hT (hloop l' l hl' hkl.2.1 (ne_of_lt (lt_of_le_of_lt hle hkl.2.2.1)) hal' hal)
      · rintro l hl - hT ⟨l', hl', hlt, hal', rfl⟩ hal
        exact hT (hloop l' l hl' hl (ne_of_gt hlt) hal' hal)
  · -- (14)–(17)
    have hL := P.legal t ht i
    refine sat_coreCNF_iff.2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs hsl; exact hs.trans hsl
    · intro s hs hs'; exact hs.symm.trans hs'
    · by_cases h : ∃ l, Moving F i l ∧ P.A t l
      · exact Or.inr h
      · push Not at h
        exact Or.inl (hL.stay fun l hl hM => h l hM hl)
    · intro l hM _ hl; exact ⟨P.q t i, (hL.loop l hl hM).1, rfl⟩
    · intro l hM _ hl; exact ⟨P.q (t + 1) i, (hL.loop l hl hM).2, rfl⟩
    · rintro ⟨l, hl, hM⟩; exact ⟨l, hM, hl⟩
    · intro l hM hl; exact ⟨l, hl, hM⟩
  · -- the local family
    have : a ∘ embed t i = pt (P.q t i) (P.A t) (P.q (t + 1) i)
        (∃ l, P.A t l ∧ Moving F i l) := by
      funext v; cases v <;> rfl
    rw [this]
    exact Φ.valid i _ _ _ (P.legal t ht i) (P.cond t ht i)

/-- **Correctness of the encodings with the self-loop optimisation**, for every mode and every
valid local family. -/
theorem correct {m : Mode} {Φ : LocalFamily F m} {N : ℕ} :
    (cnf Φ N).Satisfiable ↔ Nonempty (ParPlan F m N) :=
  ⟨sound, fun ⟨P⟩ => complete P⟩

/-! ## `ParPlan`s are `∀`-step plans -/

omit [Fintype α] [LinearOrder α] in
/-- **Theorem 1 of the paper**: every ordering of every step of a `ParPlan` gives a plan. -/
theorem ParPlan.isPlan {m : Mode} {N : ℕ} (P : ParPlan F m N) (ws : ℕ → List α)
    (hws : ∀ t < N, (ws t).Nodup ∧ ∀ l, l ∈ ws t ↔ P.A t l) :
    F.IsPlan ((List.range N).map ws).flatten :=
  isPlan_of_runs F P.q ws P.start P.goal fun t ht i =>
    (P.legal t ht i).forall_order F ((P.cond t ht i).chainsCond F) (hws t ht).1 (hws t ht).2

omit [LinearOrder α] in
theorem ParPlan.exists_plan {m : Mode} {N : ℕ} (P : ParPlan F m N) : ∃ π, F.IsPlan π := by
  classical
  exact ⟨_, P.isPlan (fun t => (Finset.univ.filter (P.A t)).toList)
    fun t _ => ⟨Finset.nodup_toList _, fun l => by simp⟩⟩

omit [Fintype α] in
/-- Plans for the sequential mode are also plans for self-loop parallelism. -/
def ParPlan.toSlpar {N : ℕ} (P : ParPlan F .seq N) : ParPlan F .slpar N :=
  { P with cond := P.cond, glob := fun h => by cases h }

omit [Fintype α] in
/-- Plans for self-loop parallelism are also plans for chains parallelism. -/
def ParPlan.toChains {N : ℕ} (P : ParPlan F .slpar N) : ParPlan F .chains N :=
  { P with cond := fun t ht i => Or.inl (P.cond t ht i), glob := fun h => by cases h }

omit [LinearOrder α] in
/-- In the sequential mode, `ParPlan`s of makespan `N` are exactly the plans of length at most
`N`. -/
theorem seq_iff {N : ℕ} : Nonempty (ParPlan F .seq N) ↔ ∃ π, F.IsPlan π ∧ π.length ≤ N := by
  classical
  constructor
  · rintro ⟨P⟩
    let ws : ℕ → List α := fun t => if h : ∃ l, P.A t l then [h.choose] else []
    have hws : ∀ t < N, (ws t).Nodup ∧ ∀ l, l ∈ ws t ↔ P.A t l := by
      intro t ht
      by_cases h : ∃ l, P.A t l
      · simp only [ws, h, ↓reduceDIte, List.nodup_singleton, List.mem_singleton, true_and]
        exact fun l => ⟨fun e => e ▸ h.choose_spec,
          fun hl => P.glob rfl t ht l _ hl h.choose_spec⟩
      · simp only [ws, h, ↓reduceDIte, List.nodup_nil, List.not_mem_nil, false_iff, true_and]
        exact fun l hl => h ⟨l, hl⟩
    refine ⟨_, P.isPlan ws hws, ?_⟩
    rw [List.length_flatten, List.map_map]
    have : ∀ x ∈ (List.map (List.length ∘ ws) (List.range N)), x ≤ 1 := by
      simp only [List.mem_map, List.mem_range, Function.comp_apply]
      rintro _ ⟨t, -, rfl⟩
      by_cases h : ∃ l, P.A t l <;> simp [ws, h]
    have hsum : ∀ L : List ℕ, (∀ x ∈ L, x ≤ 1) → L.sum ≤ L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons x L ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hL x (by simp)
        have := ih fun y hy => hL y (by simp [hy])
        omega
    simpa using hsum _ this
  · rintro ⟨π, hπ, hN⟩
    obtain ⟨r, h0, hg, hT⟩ := IsPlan.exists_run F hπ
    let q : ℕ → ∀ i, σ i := fun t => r (min t π.length)
    let A : ℕ → α → Prop := fun t l => ∃ h : t < π.length, π[t] = l
    have hA : ∀ t, ∀ l l', A t l → A t l' → l = l' := by
      rintro t l l' ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
    refine ⟨⟨q, A, fun i => by simpa [q] using h0 i, fun i => by simpa [q, hN] using hg i,
      fun t ht i => ?_, fun t _ i l l' hl hl' _ _ => hA t l l' hl hl',
      fun _ t _ => hA t⟩⟩
    by_cases htl : t < π.length
    · have hqt : q t = r t := by simp [q, htl.le]
      have hqt' : q (t + 1) = r (t + 1) := by simp [q, Nat.succ_le_of_lt htl]
      rw [hqt, hqt']
      have hTt := hT t htl i
      refine ⟨?_, ?_, ?_⟩
      · rintro l ⟨_, rfl⟩ -; exact hTt
      · rintro l ⟨_, rfl⟩ hM
        have e := eq_of_not_moving F hM hTt
        exact ⟨e.symm ▸ hTt, e ▸ hTt⟩
      · intro hno
        exact eq_of_not_moving F (hno _ ⟨htl, rfl⟩) hTt
    · have hqt : q t = r π.length := by simp [q, show π.length ≤ t by omega]
      have hqt' : q (t + 1) = r π.length := by simp [q, show π.length ≤ t + 1 by omega]
      rw [hqt, hqt']
      refine ⟨?_, ?_, fun _ => rfl⟩
      · rintro l ⟨h, -⟩; exact absurd h htl
      · rintro l ⟨h, -⟩; exact absurd h htl

end FtsSat.IJCAI.SelfLoop
