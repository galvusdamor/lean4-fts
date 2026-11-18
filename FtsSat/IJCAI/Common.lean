/-
# Encodings of Filipe, Torralba, Behnke (IJCAI 2026): common definitions

"Transforming and Encoding FTS for SAT Solving: What Helps, What Hurts".

All encodings of that paper share the state variables `s^t` and label variables `l^t`.  The
transition relation of factor `k` between time `t` and `t+1` is encoded by clauses over
`s^t`, `l^t`, `s^{t+1}` (and, with the self-loop optimisation, the auxiliary variable
`NS^t_k`).  We call such a set of clauses a *local family* and represent it as a CNF over the
local variable type `LVar`, which is then embedded for every time step.

This file contains
* the variable type `Var` used by all encodings of the paper,
* local variables, their embedding, and *point assignments* describing one step of one factor,
* the classification of labels into moving (`L→_k`) and self-loop-only (`L◦_k`) labels,
* the per-factor legality of a parallel step and the proof that legal steps satisfying the
  chains condition are `∀`-step executable (Theorem 1 of the paper),
* glue to assemble runs into plans.
-/
import FtsSat.Base

namespace FtsSat.IJCAI

open SAT

universe u v w

/-- The variables of the encodings of the IJCAI paper. -/
inductive Var (ι : Type u) (α : Type v) (σ : ι → Type w) : Type (max u v w)
  /-- `s^t`: factor `i` is in state `s` at time `t`. -/
  | state (t : ℕ) (i : ι) (s : σ i)
  /-- `l^t`: label `l` is selected at time step `t`. -/
  | label (t : ℕ) (l : α)
  /-- `SL^t_i`: factor `i` performs a self-loop at time step `t`. -/
  | sl (t : ℕ) (i : ι)
  /-- `NS^t_i`: some label of `L→_i` is executed at time step `t`. -/
  | ns (t : ℕ) (i : ι)
  /-- chain helper `h` for factor `i`, target state `y`, at label `l` (constraints 19–22). -/
  | hf (t : ℕ) (i : ι) (y : σ i) (l : α)
  /-- chain helper `h'` for factor `i`, target state `y`, at label `l`. -/
  | hb (t : ℕ) (i : ι) (y : σ i) (l : α)

/-- Local variables of one factor and one time step. -/
inductive LVar (S : Type w) (α : Type v) : Type (max v w)
  /-- the source state variable `s^t` -/
  | src (s : S)
  /-- the target state variable `s^{t+1}` -/
  | tgt (s : S)
  /-- the label variable `l^t` -/
  | lab (l : α)
  /-- the variable `NS^t_k` -/
  | ns

variable {ι : Type u} {α : Type v} {σ : ι → Type w}

/-- Embedding of the local variables of factor `i` at time step `t`. -/
def embed (t : ℕ) (i : ι) : LVar (σ i) α → Var ι α σ
  | .src s => .state t i s
  | .tgt s => .state (t + 1) i s
  | .lab l => .label t l
  | .ns => .ns t i

/-- The local assignment describing a step of a factor from `x` to `y` with selected labels
`A`, and value `b` of `NS`. -/
def pt {S : Type w} (x : S) (A : α → Prop) (y : S) (b : Prop) : Assignment (LVar S α)
  | .src s => s = x
  | .tgt s => s = y
  | .lab l => A l
  | .ns => b

@[simp] theorem pt_src {S : Type w} {x y s : S} {A : α → Prop} {b : Prop} :
    pt x A y b (.src s) ↔ s = x := Iff.rfl
@[simp] theorem pt_tgt {S : Type w} {x y s : S} {A : α → Prop} {b : Prop} :
    pt x A y b (.tgt s) ↔ s = y := Iff.rfl
@[simp] theorem pt_lab {S : Type w} {x y : S} {A : α → Prop} {b : Prop} {l : α} :
    pt x A y b (.lab l) ↔ A l := Iff.rfl
@[simp] theorem pt_ns {S : Type w} {x y : S} {A : α → Prop} {b : Prop} :
    pt x A y b .ns ↔ b := Iff.rfl

/-- In a model of the base clauses, the restriction of an assignment to the local variables of a
factor is a point assignment. -/
theorem comp_embed_eq {F : FTS ι α σ} {N : ℕ} {a : Assignment (Var ι α σ)}
    (h : BaseModel F N Var.state a) {t : ℕ} (ht : t < N) (i : ι) :
    a ∘ embed t i = pt (h.state F N t i) (fun l => a (.label t l)) (h.state F N (t + 1) i)
      (a (.ns t i)) := by
  funext v
  cases v with
  | src s => exact propext (h.state_iff ht.le)
  | tgt s => exact propext (h.state_iff ht)
  | lab l => rfl
  | ns => rfl

/-! ## Moving and self-loop-only labels -/

variable (F : FTS ι α σ)

/-- `l ∈ L→_i`: label `l` has a non-self-loop transition in factor `i`. -/
def Moving (i : ι) (l : α) : Prop := ∃ x y, x ≠ y ∧ F.T i x l y

/-- `l` is irrelevant for factor `i`: it has a self-loop in every state (and, being in `L◦_i`,
no other transitions). -/
def Irrelevant (i : ι) (l : α) : Prop := ∀ s, F.T i s l s

theorem eq_of_not_moving {i : ι} {l : α} (h : ¬ Moving F i l) {x y : σ i} (hT : F.T i x l y) :
    x = y := by
  by_contra hne; exact h ⟨x, y, hne, hT⟩

/-- **Legality of a (parallel) step in one factor**, as enforced by the self-loop optimisation:
every selected moving label has a transition from `x` to `y`; every selected self-loop-only
label has a self-loop in `x` and in `y` (constraint 16); if no moving label is selected, the
state does not change (constraints 14, 15). -/
structure LegalStep (i : ι) (x : σ i) (A : α → Prop) (y : σ i) : Prop where
  moving : ∀ l, A l → Moving F i l → F.T i x l y
  loop : ∀ l, A l → ¬ Moving F i l → F.T i x l x ∧ F.T i y l y
  stay : (∀ l, A l → ¬ Moving F i l) → x = y

/-- The chains-parallelism condition (Sec. 5.2): at most one selected moving label, or all
selected moving labels have a self-loop in the target state. -/
def ChainsCond (i : ι) (A : α → Prop) (y : σ i) : Prop :=
  (∀ l l', A l → A l' → Moving F i l → Moving F i l' → l = l') ∨
    (∀ l, A l → Moving F i l → F.T i y l y)

/-- A sequence of labels that all loop at `s` leads from `s` to `s`. -/
theorem mem_evalFrom_of_loops {i : ι} {s : σ i} {w : List α} (h : ∀ l ∈ w, F.T i s l s) :
    s ∈ (F.factor i).evalFrom {s} w := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    exact ⟨s, h l (by simp), ih fun l' hl' => h l' (by simp [hl'])⟩

/-- **Theorem 1 of the paper (per factor).**  A legal step satisfying the chains condition is
executable in *every* order: any duplicate-free enumeration of the selected labels leads from
`x` to `y`. -/
theorem LegalStep.forall_order {i : ι} {x y : σ i} {A : α → Prop} (h : LegalStep F i x A y)
    (hc : ChainsCond F i A y) {w : List α} (hw : w.Nodup) (hA : ∀ l, l ∈ w ↔ A l) :
    y ∈ (F.factor i).evalFrom {x} w := by
  classical
  -- after the first moving label every selected label loops at `y`
  have hloopY : ∀ m, A m → Moving F i m → ∀ l, A l → l ≠ m → F.T i y l y := by
    intro m hm hmM l hl hlm
    by_cases hlM : Moving F i l
    · rcases hc with hc | hc
      · exact absurd (hc l m hl hm hlM hmM) hlm
      · exact hc l hl hlM
    · exact (h.loop l hl hlM).2
  -- induction over the list
  suffices H : ∀ w : List α, w.Nodup → (∀ l ∈ w, A l) →
      ((∀ l ∈ w, ¬ Moving F i l) → x ∈ (F.factor i).evalFrom {x} w) ∧
      ((∃ l ∈ w, Moving F i l) → y ∈ (F.factor i).evalFrom {x} w) by
    by_cases hm : ∃ l ∈ w, Moving F i l
    · exact (H w hw (fun l hl => (hA l).1 hl)).2 hm
    · push Not at hm
      have hxy : x = y := h.stay fun l hl => hm l ((hA l).2 hl)
      exact hxy ▸ (H w hw (fun l hl => (hA l).1 hl)).1 hm
  intro w
  induction w with
  | nil => intro _ _; simp
  | cons l w ih =>
    intro hnd hwA
    rw [List.nodup_cons] at hnd
    have hl : A l := hwA l (by simp)
    have ih' := ih hnd.2 (fun l' hl' => hwA l' (by simp [hl']))
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton]
    by_cases hlM : Moving F i l
    · refine ⟨fun hno => absurd hlM (hno l (by simp)), fun _ => ?_⟩
      rw [NFA.mem_evalFrom_iff_exists]
      refine ⟨y, h.moving l hl hlM, mem_evalFrom_of_loops F fun l' hl' => ?_⟩
      exact hloopY l hl hlM l' (hwA l' (by simp [hl'])) (fun e => hnd.1 (e ▸ hl'))
    · have hx : x ∈ (F.factor i).step x l := (h.loop l hl hlM).1
      refine ⟨fun hno => ?_, fun ⟨m, hm, hmM⟩ => ?_⟩
      · rw [NFA.mem_evalFrom_iff_exists]
        exact ⟨x, hx, ih'.1 fun l' hl' => hno l' (by simp [hl'])⟩
      · rw [NFA.mem_evalFrom_iff_exists]
        rcases List.mem_cons.1 hm with rfl | hm
        · exact absurd hmM hlM
        · exact ⟨x, hx, ih'.2 ⟨m, hm, hmM⟩⟩

/-! ## Plans from runs -/

theorem isPlan_of_runs {N : ℕ} (q : ℕ → ∀ i, σ i) (ws : ℕ → List α)
    (h0 : ∀ i, q 0 i ∈ (F.factor i).start) (hN : ∀ i, q N i ∈ (F.factor i).accept)
    (hrun : ∀ t < N, ∀ i, q (t + 1) i ∈ (F.factor i).evalFrom {q t i} (ws t)) :
    F.IsPlan ((List.range N).map ws).flatten := by
  rw [FTS.IsPlan, NFA.mem_accepts]
  refine ⟨q N, NFA.mem_sync_accept.2 hN, NFA.mem_evalFrom_iff_exists.2
    ⟨q 0, NFA.mem_sync_start.2 h0, ?_⟩⟩
  rw [NFA.mem_evalFrom_flatten]
  refine ⟨q, rfl, by simp, ?_⟩
  intro t ht
  simp only [List.length_map, List.length_range] at ht
  simp only [List.getElem_map, List.getElem_range]
  exact NFA.mem_sync_evalFrom_singleton.2 (hrun t ht)

/-- A plan, decomposed along the product run. -/
theorem IsPlan.exists_run {π : List α} (h : F.IsPlan π) :
    ∃ q : ℕ → ∀ i, σ i, (∀ i, q 0 i ∈ (F.factor i).start) ∧
      (∀ i, q π.length i ∈ (F.factor i).accept) ∧
      ∀ t (ht : t < π.length), ∀ i, F.T i (q t i) π[t] (q (t + 1) i) := by
  rw [FTS.IsPlan, NFA.mem_accepts] at h
  obtain ⟨y, hy, hx⟩ := h
  obtain ⟨x, hx0, hxy⟩ := NFA.mem_evalFrom_iff_exists.1 hx
  obtain ⟨r, rfl, rfl, hr⟩ := (mem_evalFrom_iff_run _).1 hxy
  exact ⟨r, NFA.mem_sync_start.1 hx0, NFA.mem_sync_accept.1 hy, fun t ht i => hr t ht i⟩

/-- A sequential run of the product yields a plan. -/
theorem isPlan_of_run (q : ℕ → ∀ i, σ i) (π : List α)
    (h0 : ∀ i, q 0 i ∈ (F.factor i).start) (hN : ∀ i, q π.length i ∈ (F.factor i).accept)
    (hstep : ∀ t (ht : t < π.length), ∀ i, F.T i (q t i) π[t] (q (t + 1) i)) : F.IsPlan π := by
  rw [FTS.IsPlan, NFA.mem_accepts]
  refine ⟨q π.length, NFA.mem_sync_accept.2 hN, NFA.mem_evalFrom_iff_exists.2
    ⟨q 0, NFA.mem_sync_start.2 h0, (mem_evalFrom_iff_run _).2 ⟨q, rfl, rfl, ?_⟩⟩⟩
  intro t ht
  exact NFA.mem_sync_step.2 (hstep t ht)

end FtsSat.IJCAI
