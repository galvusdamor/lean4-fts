/-
# Label orderings as an explicit parameter

All encodings that need a label order (the `∃`-step encodings TAV, TAC and Micro-Steps, and the
chain constraints (19)–(22) of the IJCAI paper) are developed with an instance
`[LinearOrder α]`.  Here we make the order an explicit argument `ord : LabelOrder α` and state
the main results for **every** label ordering.

* For the `∃`-step encodings the semantics (`∃`-step plans) necessarily depends on the order:
  `X.correct_all : ∀ ord, (X.encoding F ord N).Satisfiable ↔ F.HasExStepPlanWrt ord N`.
  The order-independent consequences are
  - `X.exists_plan_of_satisfiable_any`: a model for *any* ordering yields a plan, and
  - `X.satisfiable_of_plan_all`: a plan of length `≤ N` makes the encoding satisfiable for
    *every* ordering.
* For the IJCAI encodings the semantics does not depend on the order at all:
  `IJCAI.SelfLoop.correct_all : ∀ ord, (encoding F ord C m hC N).Satisfiable ↔
  Nonempty (ParPlan F m N)`, hence satisfiability is the same for all orderings
  (`IJCAI.SelfLoop.satisfiable_indep`).  The sequential IJCAI encodings do not mention an order.
-/
import FtsSat.TAV
import FtsSat.TAC
import FtsSat.MicroStepDual
import FtsSat.IJCAI.SelfLoopFamily

namespace FtsSat

universe u v w

/-- A label ordering: an arbitrary linear order on the labels. -/
abbrev LabelOrder (α : Type v) := LinearOrder α

variable {ι : Type u} {α : Type v} {σ : ι → Type w} (F : FTS ι α σ)

/-! ## `∃`-step plans w.r.t. an explicit ordering -/

/-- `F` has an `∃`-step plan of makespan `N` w.r.t. the label ordering `ord`. -/
def _root_.FTS.HasExStepPlanWrt (ord : LabelOrder α) (N : ℕ) : Prop :=
  letI := ord; F.HasExStepPlan N

variable {F}

/-- For every ordering, an `∃`-step plan yields a plan. -/
theorem _root_.FTS.HasExStepPlanWrt.exists_plan {ord : LabelOrder α} {N : ℕ}
    (h : F.HasExStepPlanWrt ord N) : ∃ π, F.IsPlan π :=
  letI := ord; FTS.HasExStepPlan.exists_plan h

/-- A plan of length `≤ N` is an `∃`-step plan of makespan `N` for every ordering. -/
theorem _root_.FTS.IsPlan.hasExStepPlanWrt {π : List α} (h : F.IsPlan π) {N : ℕ}
    (hN : π.length ≤ N) (ord : LabelOrder α) : F.HasExStepPlanWrt ord N :=
  letI := ord; h.hasExStepPlan hN

variable (F) [Fintype α]

/-! ## TAV -/

/-- The TAV encoding for the label ordering `ord`. -/
def TAV.encoding (ord : LabelOrder α) (N : ℕ) : SAT.CNF (TAV.Var ι α σ) :=
  letI := ord; TAV.cnf F N

/-- **TAV is correct for every label ordering.** -/
theorem TAV.correct_all (N : ℕ) :
    ∀ ord : LabelOrder α, (TAV.encoding F ord N).Satisfiable ↔ F.HasExStepPlanWrt ord N :=
  fun ord => letI := ord; TAV.correct

theorem TAV.exists_plan_of_satisfiable_any {N : ℕ} {ord : LabelOrder α}
    (h : (TAV.encoding F ord N).Satisfiable) : ∃ π, F.IsPlan π :=
  ((TAV.correct_all F N ord).1 h).exists_plan

theorem TAV.satisfiable_of_plan_all {N : ℕ} {π : List α} (h : F.IsPlan π) (hN : π.length ≤ N) :
    ∀ ord : LabelOrder α, (TAV.encoding F ord N).Satisfiable :=
  fun ord => (TAV.correct_all F N ord).2 (h.hasExStepPlanWrt hN ord)

/-! ## TAC -/

/-- The TAC encoding for the label ordering `ord`. -/
def TAC.encoding (ord : LabelOrder α) (N : ℕ) : SAT.CNF (TAC.Var ι α σ) :=
  letI := ord; TAC.cnf F N

/-- **TAC is correct for every label ordering.** -/
theorem TAC.correct_all (N : ℕ) :
    ∀ ord : LabelOrder α, (TAC.encoding F ord N).Satisfiable ↔ F.HasExStepPlanWrt ord N :=
  fun ord => letI := ord; TAC.correct

theorem TAC.exists_plan_of_satisfiable_any {N : ℕ} {ord : LabelOrder α}
    (h : (TAC.encoding F ord N).Satisfiable) : ∃ π, F.IsPlan π :=
  ((TAC.correct_all F N ord).1 h).exists_plan

theorem TAC.satisfiable_of_plan_all {N : ℕ} {π : List α} (h : F.IsPlan π) (hN : π.length ≤ N) :
    ∀ ord : LabelOrder α, (TAC.encoding F ord N).Satisfiable :=
  fun ord => (TAC.correct_all F N ord).2 (h.hasExStepPlanWrt hN ord)

/-! ## Micro-steps (with any choice of dual rows) -/

/-- The micro-step encoding for the label ordering `ord`, with dual rows chosen by `D`
(`MicroStep.DualConfig.primal` gives the all-primal encoding). -/
noncomputable def MicroStep.encoding (ord : LabelOrder α) (D : MicroStep.DualConfig ι α σ)
    (N : ℕ) : SAT.CNF (MicroStep.Var ι α σ) :=
  letI := ord; MicroStep.cnfD F D N

/-- **The micro-step encoding is correct for every label ordering and every choice of dual
rows.** -/
theorem MicroStep.correct_all [Nonempty α] (D : MicroStep.DualConfig ι α σ) (N : ℕ) :
    ∀ ord : LabelOrder α,
      (MicroStep.encoding F ord D N).Satisfiable ↔ F.HasExStepPlanWrt ord N :=
  fun ord => letI := ord; MicroStep.correctD

theorem MicroStep.exists_plan_of_satisfiable_any [Nonempty α] {D : MicroStep.DualConfig ι α σ}
    {N : ℕ} {ord : LabelOrder α} (h : (MicroStep.encoding F ord D N).Satisfiable) :
    ∃ π, F.IsPlan π :=
  ((MicroStep.correct_all F D N ord).1 h).exists_plan

theorem MicroStep.satisfiable_of_plan_all [Nonempty α] (D : MicroStep.DualConfig ι α σ)
    {N : ℕ} {π : List α} (h : F.IsPlan π) (hN : π.length ≤ N) :
    ∀ ord : LabelOrder α, (MicroStep.encoding F ord D N).Satisfiable :=
  fun ord => (MicroStep.correct_all F D N ord).2 (h.hasExStepPlanWrt hN ord)

/-! ## IJCAI encodings with the self-loop optimisation -/

namespace IJCAI.SelfLoop

/-- The encoding with the self-loop optimisation for the label ordering `ord` (used to order
`L_j` in the chain constraints (19)–(22)). -/
def encoding (ord : LabelOrder α) (C : Seq.Config ι α σ) (m : Mode) (hC : WF F C m) (N : ℕ) :
    SAT.CNF (IJCAI.Var ι α σ) :=
  letI := ord; cnf (family F C m hC) N

/-- **Correct for every label ordering; the semantics does not depend on the ordering.** -/
theorem correct_all {C : Seq.Config ι α σ} {m : Mode} (hC : WF F C m) (N : ℕ) :
    ∀ ord : LabelOrder α, (encoding F ord C m hC N).Satisfiable ↔ Nonempty (ParPlan F m N) :=
  fun ord => letI := ord; correct_config hC

/-- Satisfiability does not depend on the label ordering. -/
theorem satisfiable_indep {C : Seq.Config ι α σ} {m : Mode} (hC : WF F C m) (N : ℕ)
    (ord₁ ord₂ : LabelOrder α) :
    (encoding F ord₁ C m hC N).Satisfiable ↔ (encoding F ord₂ C m hC N).Satisfiable :=
  (correct_all F hC N ord₁).trans (correct_all F hC N ord₂).symm

/-- The paper's configurations, for every label ordering. -/
theorem correct_paper_all (m : Mode) (proj : Prop) (N : ℕ) :
    ∀ ord : LabelOrder α, (encoding F ord (paperConfig F m proj) m (paperConfig_wf F m proj) N
      ).Satisfiable ↔ Nonempty (ParPlan F m N) :=
  correct_all F (paperConfig_wf F m proj) N

end IJCAI.SelfLoop

end FtsSat
