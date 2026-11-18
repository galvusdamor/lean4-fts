/-
# Generic lemmas used by all encodings

* Finite linear orders (the label order): predecessor, induction along covering pairs.
* The "chain" lemma: the abstract content of the opposer / requirer / achiever constraints.
* Runs: a functional view of `NFA.Path`s, and positions in strictly sorted label lists.
* `chain_sound`: the abstract soundness argument for the TAV and TAC encodings.
* `micro_sound`: the abstract soundness argument for the micro-step encoding.
* `RunData`: the facts needed for completeness, extracted from a run along a step.
-/
import FtsSat.FTS
import Mathlib.Order.Cover
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFoundedSet

namespace FtsSat

/-! ## Finite linear orders -/

section Order

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- The predecessor of `l` in the (finite) label order, or `l` itself if `l` is minimal. -/
noncomputable def lpred (l : α) : α := by
  classical
  exact if h : (Finset.univ.filter (· < l)).Nonempty then (Finset.univ.filter (· < l)).max' h
    else l

theorem lpred_covBy {l : α} (h : ¬ IsMin l) : lpred l ⋖ l := by
  classical
  rw [not_isMin_iff] at h
  obtain ⟨b, hb⟩ := h
  have hne : (Finset.univ.filter (· < l)).Nonempty := ⟨b, by simpa using hb⟩
  have hl : lpred l = (Finset.univ.filter (· < l)).max' hne := by
    unfold lpred; convert dite_eq_left hne
  rw [hl]
  refine ⟨by simp, fun c hc hcl => ?_⟩
  have := Finset.le_max' (Finset.univ.filter (· < l)) c (by simpa using hcl)
  exact absurd hc (not_lt.2 this)

theorem lpred_eq_of_covBy {k l : α} (h : k ⋖ l) : lpred l = k :=
  (lpred_covBy (not_isMin_of_lt h.lt)).unique_left h

/-- Induction along the finite label order. -/
theorem covBy_induction {P : α → Prop} (hmin : ∀ l, IsMin l → P l)
    (hstep : ∀ k l, k ⋖ l → P k → P l) : ∀ l, P l := by
  intro l
  induction l using WellFoundedLT.induction with
  | _ l ih =>
    by_cases h : IsMin l
    · exact hmin l h
    · exact hstep _ _ (lpred_covBy h) (ih _ (lpred_covBy h).lt)

/-- Induction along the interval `[j, l)` of the label order. -/
theorem covBy_induction_Ico {j l : α} {P : α → Prop} (hj : P j)
    (hstep : ∀ k k', k ⋖ k' → j ≤ k → k' < l → P k → P k') : ∀ k, j ≤ k → k < l → P k := by
  refine covBy_induction (P := fun k => j ≤ k → k < l → P k) ?_ ?_
  · intro k hk hjk _
    rw [hk.eq_of_le hjk] at hj
    exact hj
  · intro k k' hkk' ih hjk' hk'l
    by_cases hjk : j ≤ k
    · exact hstep k k' hkk' hjk hk'l (ih hjk (hkk'.lt.trans hk'l))
    · push Not at hjk
      have : j = k' := by
        rcases hjk'.lt_or_eq with h | h
        · exact absurd h (hkk'.2 hjk)
        · exact h
      subst this; exact hj

/-- **Chain lemma.**  Abstract version of the opposer / requirer / achiever constraints (for a
fixed state `x`): `Fv k` is the auxiliary variable `F_{k,x}`, `opp k` says that an opposer of
label `k` is selected, `req k` that a requirer of `k` is selected, and `ach k` that an achiever
of `k` is selected.  If an opposer is selected at `j` and a requirer at a later `l`, then an
achiever must be selected strictly in between. -/
theorem chain_blocks {Fv opp req ach : α → Prop}
    (hopp : ∀ k, ¬ IsMax k → opp k → Fv k)
    (hreq : ∀ k k', k ⋖ k' → Fv k → ¬ req k')
    (hach : ∀ k k', k ⋖ k' → ¬ IsMax k' → Fv k → Fv k' ∨ ach k')
    {j l : α} (hjl : j < l) (hj : opp j) (hl : req l) : ∃ k, j < k ∧ k < l ∧ ach k := by
  by_contra hne
  push Not at hne
  have hF : ∀ k, j ≤ k → k < l → Fv k := by
    refine covBy_induction_Ico (hopp j (not_isMax_of_lt hjl) hj) ?_
    intro k k' hkk' hjk hk'l hk
    rcases hach k k' hkk' (not_isMax_of_lt hk'l) hk with h | h
    · exact h
    · exact absurd h (hne k' (lt_of_le_of_lt hjk hkk'.lt) hk'l)
  have hp := lpred_covBy (not_isMin_of_lt hjl)
  exact hreq _ _ hp (hF _ (hp.le_of_lt hjl) hp.lt) hl

end Order

/-! ## Strictly sorted lists -/

section Sorted

variable {α : Type*} [LinearOrder α] {w : List α}

theorem getElem_lt_getElem_iff (hw : w.Pairwise (· < ·)) {i j : ℕ} (hi : i < w.length)
    (hj : j < w.length) : w[i] < w[j] ↔ i < j := by
  constructor
  · intro h
    by_contra hij
    push Not at hij
    rcases hij.lt_or_eq with hij | rfl
    · exact absurd h (not_lt.2 (List.pairwise_iff_getElem.1 hw j i hj hi hij).le)
    · exact lt_irrefl _ h
  · exact List.pairwise_iff_getElem.1 hw i j hi hj

theorem countP_lt_getElem (hw : w.Pairwise (· < ·)) {i : ℕ} (hi : i < w.length) :
    w.countP (· < w[i]) = i := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    rw [List.pairwise_cons] at hw
    cases i with
    | zero =>
      show (a :: w).countP (· < a) = 0
      rw [List.countP_eq_zero]
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · simp
      · simpa using (hw.1 b hb).le
    | succ i =>
      have hi' : i < w.length := by simpa using hi
      have hlt : a < w[i] := hw.1 _ (List.getElem_mem hi')
      simp [ih hw.2 hi', hlt]

theorem countP_le_getElem (hw : w.Pairwise (· < ·)) {i : ℕ} (hi : i < w.length) :
    w.countP (· ≤ w[i]) = i + 1 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    rw [List.pairwise_cons] at hw
    cases i with
    | zero =>
      show (a :: w).countP (· ≤ a) = 0 + 1
      rw [List.countP_cons, List.countP_eq_zero.2]
      · simp
      intro b hb; simpa using hw.1 b hb
    | succ i =>
      have hi' : i < w.length := by simpa using hi
      have hlt : a ≤ w[i] := (hw.1 _ (List.getElem_mem hi')).le
      simp [ih hw.2 hi', hlt]

theorem countP_le_of_not_mem {k : α} (hk : k ∉ w) : w.countP (· ≤ k) = w.countP (· < k) := by
  apply List.countP_congr
  intro x hx
  have : x ≠ k := fun h => hk (h ▸ hx)
  simp [le_iff_lt_or_eq, this]

theorem countP_lt_of_covBy {k l : α} (h : k ⋖ l) : w.countP (· < l) = w.countP (· ≤ k) := by
  apply List.countP_congr
  intro x _
  simp only [decide_eq_true_eq]
  exact ⟨h.le_of_lt, fun hx => lt_of_le_of_lt hx h.lt⟩

theorem countP_lt_of_isMin {k : α} (h : IsMin k) : w.countP (· < k) = 0 := by
  rw [List.countP_eq_zero]
  intro x _
  simpa using h.not_lt

theorem countP_le_of_isMax {k : α} (h : IsMax k) : w.countP (· ≤ k) = w.length := by
  rw [List.countP_eq_length]
  intro x _
  simpa using (le_total x k).elim id (h ·)

theorem filter_lt_of_covBy {k l : α} (h : k ⋖ l) : w.filter (· < l) = w.filter (· ≤ k) := by
  apply List.filter_congr
  intro x _
  simp only [decide_eq_decide]
  exact ⟨h.le_of_lt, fun hx => lt_of_le_of_lt hx h.lt⟩

theorem filter_lt_of_isMin {k : α} (h : IsMin k) : w.filter (· < k) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x _
  simpa using h.not_lt

theorem filter_le_of_isMax {k : α} (h : IsMax k) : w.filter (· ≤ k) = w := by
  rw [List.filter_eq_self]
  intro x _
  simpa using (le_total x k).elim id (h ·)

theorem filter_le_eq (hw : w.Pairwise (· < ·)) (k : α) :
    w.filter (· ≤ k) = w.filter (· < k) ++ (if k ∈ w then [k] else []) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.pairwise_cons] at hw
    rcases lt_trichotomy a k with h | rfl | h
    · have hne : k ≠ a := h.ne'
      simp [h, h.le, ih hw.2, hne]
    · have h1 : w.filter (· ≤ a) = [] := by
        rw [List.filter_eq_nil_iff]; intro b hb; simpa using hw.1 b hb
      have h2 : w.filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]; intro b hb; simpa using (hw.1 b hb).le
      simp [h1, h2]
    · have h1 : w.filter (· ≤ k) = [] := by
        rw [List.filter_eq_nil_iff]; intro b hb; simpa using h.trans (hw.1 b hb)
      have h2 : w.filter (· < k) = [] := by
        rw [List.filter_eq_nil_iff]; intro b hb; simpa using (h.trans (hw.1 b hb)).le
      have h3 : k ∉ w := fun hk => lt_asymm h (hw.1 k hk)
      simp [h.not_ge, h.not_gt, h1, h2, h3, h.ne]

end Sorted

/-! ## Runs -/

section Run

variable {α σ : Type*} (M : NFA α σ)

/-- A functional description of the runs of an NFA on a word: a sequence of states `r` with
`r 0 = s`, `r |w| = t` and `r (i+1) ∈ step (r i) w[i]`. -/
theorem mem_evalFrom_iff_run {s t : σ} {w : List α} :
    t ∈ M.evalFrom {s} w ↔ ∃ r : ℕ → σ, r 0 = s ∧ r w.length = t ∧
      ∀ i (h : i < w.length), r (i + 1) ∈ M.step (r i) w[i] := by
  induction w generalizing s with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, List.length_nil, not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun h => ⟨fun _ => s, rfl, h.symm⟩, fun ⟨r, h0, h1⟩ => h1 ▸ h0 ▸ rfl⟩
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    simp_rw [ih]
    constructor
    · rintro ⟨u, hu, r, rfl, hr, hstep⟩
      refine ⟨fun i => Nat.casesOn i s r, rfl, hr, ?_⟩
      intro i hi
      cases i with
      | zero => exact hu
      | succ i => exact hstep i (by simpa using hi)
    · rintro ⟨r, rfl, hr, hstep⟩
      refine ⟨r 1, hstep 0 (by simp), fun i => r (i + 1), rfl, hr, ?_⟩
      intro i hi
      exact hstep (i + 1) (by simpa using hi)

variable {M}

/-- In any sequence of states, either we are still in the first state or we arrived at the
current state by a state-changing step. -/
theorem run_pre (r : ℕ → σ) : ∀ i, r i = r 0 ∨ ∃ j < i, r (j + 1) = r i ∧ r j ≠ r i := by
  intro i
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    by_cases h : r i = r (i + 1)
    · rcases ih with h0 | ⟨j, hj, h1, h2⟩
      · exact Or.inl (h ▸ h0)
      · exact Or.inr ⟨j, by omega, h1.trans h, h ▸ h2⟩
    · exact Or.inr ⟨i, by omega, rfl, h⟩

/-- Dually: either the current state is the last state, or it is left by a later
state-changing step. -/
theorem run_eff (r : ℕ → σ) (n : ℕ) :
    ∀ i ≤ n, r i = r n ∨ ∃ j, i ≤ j ∧ j < n ∧ r j = r i ∧ r (j + 1) ≠ r i := by
  suffices ∀ d i, i + d = n → r i = r n ∨ ∃ j, i ≤ j ∧ j < n ∧ r j = r i ∧ r (j + 1) ≠ r i by
    intro i hi; exact this (n - i) i (by omega)
  intro d
  induction d with
  | zero => intro i hi; exact Or.inl (by rw [← hi]; rfl)
  | succ d ih =>
    intro i hi
    by_cases h : r (i + 1) = r i
    · rcases ih (i + 1) (by omega) with h0 | ⟨j, hj, hjn, h1, h2⟩
      · exact Or.inl (h ▸ h0)
      · exact Or.inr ⟨j, by omega, hjn, h1.trans h, h ▸ h2⟩
    · exact Or.inr ⟨i, le_rfl, by omega, rfl, h⟩

end Run

/-! ## Abstract soundness of the TAV / TAC pattern -/

section ChainSound

variable {α σ : Type*} [LinearOrder α] {M : NFA α σ}

/-- **Abstract soundness of the TAV/TAC encodings (for one factor and one time step).**

Let `w` be the strictly increasing list of labels selected in this step, and assume every
selected label `l` comes with a transition `src l --l--> tgt l` of the factor.  Assume

* (`hP`, precondition) the source of `l` is the state at the beginning of the step, or is the
  target of an earlier selected label;
* (`hE`, effect) the target of `l` is the state at the end of the step, or is the source of a
  later selected label;
* (`hD`, the opposer/requirer/achiever chains, cf. `chain_blocks`) if a selected label `j`
  leaves state `x` and a later selected label `l` requires `x`, then a selected label in between
  enters `x`;
* (`hFr`, frame axiom) if nothing is selected, the state does not change.

Then the factor has a run from `s0` to `s1` labelled by `w`. -/
theorem chain_sound {w : List α} (hw : w.Pairwise (· < ·)) {s0 s1 : σ} (src tgt : α → σ)
    (hT : ∀ l ∈ w, tgt l ∈ M.step (src l) l)
    (hP : ∀ l ∈ w, src l = s0 ∨ ∃ l' ∈ w, l' < l ∧ tgt l' = src l)
    (hE : ∀ l ∈ w, tgt l = s1 ∨ ∃ l' ∈ w, l < l' ∧ src l' = tgt l)
    (hD : ∀ j ∈ w, ∀ l ∈ w, j < l → tgt j ≠ src j → src l = src j →
      ∃ k ∈ w, j < k ∧ k < l ∧ tgt k = src j)
    (hFr : w = [] → s0 = s1) :
    s1 ∈ M.evalFrom {s0} w := by
  classical
  rcases w.eq_nil_or_concat with rfl | ⟨_, a, hwa⟩
  · rw [hFr rfl]; simp
  have : Inhabited α := ⟨a⟩
  set n := w.length with hn
  let g : ℕ → α := fun q => w.getD q default
  have hg : ∀ q (hq : q < n), g q = w[q] := fun q hq => by
    simp only [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q < w.length from hq),
      Option.getD_some]
  have hgmem : ∀ q < n, g q ∈ w := fun q hq => by rw [hg q hq]; exact List.getElem_mem _
  have hglt : ∀ p q, p < n → q < n → (g p < g q ↔ p < q) := fun p q hp hq => by
    rw [hg p hp, hg q hq]; exact getElem_lt_getElem_iff hw hp hq
  have hmemg : ∀ l ∈ w, ∃ q < n, g q = l := fun l hl => by
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl
    exact ⟨q, hq, hg q hq⟩
  let r : ℕ → σ := fun i => Nat.casesOn i s0 (fun i => tgt (g i))
  have r0 : r 0 = s0 := rfl
  have rs : ∀ i, r (i + 1) = tgt (g i) := fun _ => rfl
  -- key claim: the source of the `i`-th selected label is the `i`-th state of the run
  have key : ∀ i, i < n → src (g i) = r i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i IH =>
      intro hi
      refine Classical.byContradiction fun hne => ?_
      set x := src (g i) with hx
      -- find the position `p < i` where `x` was left for the last time
      obtain ⟨p, hpi, hpx, hptgt, hpq⟩ : ∃ p < i, src (g p) = x ∧ tgt (g p) ≠ x ∧
          ∀ q, p < q → q < i → tgt (g q) ≠ x := by
        by_cases hC : ∃ q, q < i ∧ tgt (g q) = x
        · obtain ⟨q0, hq0⟩ := hC
          obtain ⟨m, hPm, hmax⟩ : ∃ m, (m < i ∧ tgt (g m) = x) ∧
              ∀ q, (q < i ∧ tgt (g q) = x) → q ≤ m :=
            ⟨Nat.findGreatest (fun q => q < i ∧ tgt (g q) = x) i,
              Nat.findGreatest_spec (P := fun q => q < i ∧ tgt (g q) = x) hq0.1.le hq0,
              fun q hq => Nat.le_findGreatest hq.1.le hq⟩
          have hmi : m + 1 ≠ i := by
            rintro rfl
            exact hne (by rw [rs, hPm.2])
          refine ⟨m + 1, by have := hPm.1; omega, ?_, ?_, ?_⟩
          · rw [IH (m + 1) (by have := hPm.1; omega) (by have := hPm.1; omega), rs, hPm.2]
          · intro h; have := hmax (m + 1) ⟨by have := hPm.1; omega, h⟩; omega
          · intro q hq hqi h; have := hmax q ⟨hqi, h⟩; omega
        · push Not at hC
          have hx0 : x = s0 := by
            rcases hP (g i) (hgmem i hi) with h | ⟨l', hl', hlt, htgt⟩
            · exact h
            · obtain ⟨q, hq, rfl⟩ := hmemg l' hl'
              exact absurd htgt (hC q ((hglt q i hq hi).1 hlt))
          have hi0 : i ≠ 0 := by rintro rfl; exact hne (by rw [r0]; exact hx0)
          refine ⟨0, Nat.pos_of_ne_zero hi0, ?_, hC 0 (Nat.pos_of_ne_zero hi0), ?_⟩
          · rw [IH 0 (Nat.pos_of_ne_zero hi0) (by omega), r0, hx0]
          · intro q _ hqi; exact hC q hqi
      obtain ⟨k, hk, hpk, hki, hkx⟩ := hD (g p) (hgmem p (by omega)) (g i) (hgmem i hi)
        ((hglt p i (by omega) hi).2 hpi) (hpx ▸ hptgt) (hpx.symm ▸ rfl)
      obtain ⟨q, hq, rfl⟩ := hmemg k hk
      exact hpq q ((hglt p q (by omega) hq).1 hpk) ((hglt q i hq hi).1 hki) (hpx ▸ hkx)
  rw [mem_evalFrom_iff_run]
  refine ⟨r, r0, ?_, ?_⟩
  · -- the last state is `s1`
    have hn0 : n ≠ 0 := by simp [hn, hwa]
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← hn, hm, rs]
    rcases hE (g m) (hgmem m (by omega)) with h | ⟨l', hl', hlt, -⟩
    · exact h
    · obtain ⟨q, hq, rfl⟩ := hmemg l' hl'
      have := (hglt m q (by omega) hq).1 hlt; omega
  · intro i hi
    rw [rs, ← key i hi, ← hg i hi]
    exact hT _ (hgmem i hi)

end ChainSound

/-! ## Abstract soundness of the micro-step pattern -/

section MicroSound

variable {α σ : Type*} [LinearOrder α] [Fintype α] {M : NFA α σ}

/-- **Abstract soundness of the micro-step encoding (for one factor and one time step).**
`c l` is the state after micro-step `l`.  Micro-step `l` executes `l` if `l` is selected and
otherwise leaves the state unchanged.  Then `c k` is reached from `s0` by the selected labels
up to `k`. -/
theorem micro_sound {w : List α} (hw : w.Pairwise (· < ·)) (s0 : σ) (c : α → σ)
    (hmin : ∀ l, IsMin l → (l ∈ w → c l ∈ M.step s0 l) ∧ (l ∉ w → c l = s0))
    (hstep : ∀ k l, k ⋖ l → (l ∈ w → c l ∈ M.step (c k) l) ∧ (l ∉ w → c l = c k)) :
    ∀ k, c k ∈ M.evalFrom {s0} (w.filter (· ≤ k)) := by
  refine covBy_induction ?_ ?_
  · intro l hl
    rw [filter_le_eq hw, filter_lt_of_isMin hl, List.nil_append]
    split_ifs with h
    · simpa using (hmin l hl).1 h
    · simp [(hmin l hl).2 h]
  · intro k l hkl ih
    rw [filter_le_eq hw, filter_lt_of_covBy hkl]
    split_ifs with h
    · rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
      exact ⟨c k, ih, (hstep k l hkl).1 h⟩
    · simpa [(hstep k l hkl).2 h] using ih

end MicroSound

/-! ## Facts about a run along one step, used for completeness -/

section RunData

variable {α σ : Type*} [LinearOrder α] {M : NFA α σ}

/-- A run `r` of a factor along the (strictly increasing) word `w` of one step. -/
structure StepRun (M : NFA α σ) (w : List α) where
  /-- The states of the run. -/
  r : ℕ → σ
  step : ∀ i (h : i < w.length), r (i + 1) ∈ M.step (r i) w[i]

namespace StepRun

variable {w : List α} (R : StepRun M w)

/-- The state *before* micro-step `l`, i.e. after executing all selected labels `< l`. -/
def before (l : α) : σ := R.r (w.countP (· < l))

/-- The state *after* micro-step `l`, i.e. after executing all selected labels `≤ l`. -/
def after (l : α) : σ := R.r (w.countP (· ≤ l))

variable (hw : w.Pairwise (· < ·))
include hw

theorem before_getElem {i : ℕ} (hi : i < w.length) : R.before w[i] = R.r i := by
  simp [before, countP_lt_getElem hw hi]

theorem after_getElem {i : ℕ} (hi : i < w.length) : R.after w[i] = R.r (i + 1) := by
  simp [after, countP_le_getElem hw hi]

/-- Selected labels are executed by a transition `before l --l--> after l`. -/
theorem trans_mem {l : α} (hl : l ∈ w) : R.after l ∈ M.step (R.before l) l := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [R.before_getElem hw hi, R.after_getElem hw hi]
  exact R.step i hi

/-- Precondition: the source of a selected label is the initial state of the step or was
reached by an earlier, state-changing selected label. -/
theorem pre {l : α} (hl : l ∈ w) : R.before l = R.r 0 ∨
    ∃ l' ∈ w, l' < l ∧ R.after l' = R.before l ∧ R.before l' ≠ R.before l := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [R.before_getElem hw hi]
  rcases run_pre R.r i with h | ⟨j, hj, h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨w[j], List.getElem_mem _, (getElem_lt_getElem_iff hw _ hi).2 hj, ?_, ?_⟩
    · rw [R.after_getElem hw]; exact h1
    · rw [R.before_getElem hw]; exact h2

/-- Effect: the target of a selected label is the final state of the step or is left by a
later, state-changing selected label. -/
theorem eff {l : α} (hl : l ∈ w) : R.after l = R.r w.length ∨
    ∃ l' ∈ w, l < l' ∧ R.before l' = R.after l ∧ R.after l' ≠ R.after l := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [R.after_getElem hw hi]
  rcases run_eff R.r w.length (i + 1) hi with h | ⟨j, hj, hjn, h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨w[j], List.getElem_mem _, (getElem_lt_getElem_iff hw hi hjn).2 (by omega),
      ?_, ?_⟩
    · rw [R.before_getElem hw]; exact h1
    · rw [R.after_getElem hw]; exact h2

omit hw in
theorem before_of_covBy {k l : α} (h : k ⋖ l) : R.before l = R.after k := by
  simp [before, after, countP_lt_of_covBy h]

omit hw in
theorem after_of_not_mem {l : α} (h : l ∉ w) : R.after l = R.before l := by
  simp [before, after, countP_le_of_not_mem h]

omit hw in
theorem before_of_isMin {l : α} (h : IsMin l) : R.before l = R.r 0 := by
  simp [before, countP_lt_of_isMin h]

omit hw in
theorem after_of_isMax {l : α} (h : IsMax l) : R.after l = R.r w.length := by
  simp [after, countP_le_of_isMax h]

end StepRun

end RunData

end FtsSat
