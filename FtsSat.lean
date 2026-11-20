/-
# Formalisation of SAT encodings for factored transition systems

* `FtsSat.FTS`       – FTS as synchronised products of mathlib `NFA`s, plans, `∃`-step plans
* `FtsSat.CNF`       – CNF formulas, assignments, satisfiability
* `FtsSat.Basic`     – order / run lemmas and the abstract soundness arguments
* `FtsSat.Base`      – clauses shared by all encodings (exactly-one, init, goal)
* `FtsSat.TAV`       – encoding "Transitions as SAT Variables"
* `FtsSat.TAC`       – encoding "Transitions as Constraints"
* `FtsSat.MicroStep` – encoding "Micro-Steps" (layers in layers)
* `FtsSat.MicroStepDual` – micro-steps with dual constraints (any choice of dualised rows)
* `FtsSat.IJCAI.*`   – the encodings of Filipe, Torralba, Behnke (IJCAI 2026):
  sequential (baseline, constraint-per-line, duals, projections, aggregated duals) and with
  the self-loop optimisation for sequential plans, self-loop and chains parallelism

* `FtsSat.Transform` – macro-label transformations (`FTS.extend`): soundness iff synchronisability,
  closure under concatenation, τ-closure and baking (see the module docstring)
* `FtsSat.Drop`      – dropping labels (`FTS.restrict`): exact characterisation, contextual and
  factored (synchronisable cover) conditions, transform-then-drop corollaries
* `FtsSat.TransformAt` – exact soundness condition for fixed initial/goal states
  (`sound_iff_synchronisableAt`), deterministic simplification, counterexample `halfFTS`
* `FtsSat.DropAt`    – exact condition for dropping labels at fixed initial/goal states
  (`dropSound_iff_droppableAt`)
* `FtsSat.Catalogue` – transform-then-drop plan correspondence; closure, baking (general,
  postfix, multi-factor), idempotent closures, commuting labels, goal-irrelevant factors,
  label reduction
* `FtsSat.Trace`     – single-factor ("home") labels: trace languages, union `{ε,l,l',ll',l'l}`,
  parallel steps, collapsing all local labels; optional multi-factor labels (exact iff)
* `FtsSat.More`      – composition of transformations, home structure of new labels, ordered union,
  prefix non-example, drop rules (self-loop labels, dominance by words)
* `FtsSat.Merge`     – merging factors (plans and synchronisability preserved), union of
  multi-factor labels, horizon compression, invariant-based synchronisation
* `FtsSat.Phase`     – multi-label union (repetition-free words), compression to synchronisation
  points (plan length ≤ #synchronising labels + 1)
* `FtsSat.PerFactor` – per-factor macros (`extendF`), weak τ-labels, weak baking
* `FtsSat.Inference` – exact structural characterisation of back-inference (free FTS), multi-factor
  labels must be mandatory, swapping two labels, non-closure under star
* `FtsSat.Guarded`   – guarded macros (`extendE`, factored per-factor guards), elastic and
  one-rigid-factor closures, guarded union, goal relaxation, selective τ-baking (the
  transformations of the FD code base), strictness counterexamples
* `FtsSat.OpenQuestions` – dropping modulo simulation, guarded union with alternatives, horizon
  bounds from ranks, periodic closures, weak selective baking
* `FtsSat.Compaction` – forced successors (`k` must be followed by `l`: rearrangement and
  contraction `k ↦ k l`, plan length `|π| - #k`), factor-wise check with co-reachability,
  fixed-word macros and their `∃`-step makespan
* `FtsSat.SimPrune`  – pruning transitions and dropping labels dominated modulo per-factor
  simulations (exact plan sets / renaming plan correspondence)
* `FtsSat.FactorDrop` – dropping a factor that is a homomorphic image of the others (exact),
  single-factor abstraction check
* `FtsSat.Refine`    – ∃-refinable replacements (easier task, harder plan extraction): replacing
  a factor by any NFA it weakly simulates up to padding (`replace_refine`, `replace_complete`),
  local SCC collapse (`quotient_exists_iff`), free-factor elimination (`free_exists_iff`),
  initial/goal closure, in-place baking with label deletion, group quotients (extraction needs
  reachability in the product of the group)
* `FtsSat.Collapse`  – collapse of a factor (quotient + in-place baking + deletion of padding
  labels) under a partition-refinement test (`CollapseTest`, `collapse_exists_iff`), free-factor
  test and elimination, group collapse, ∃-label merging, padded dominance
* `FtsSat.Split`     – padded transition pruning, independent components
* `FtsSat.Mtauun`    – the `-mtauun` front end step by step: FD's τ-baking (one factor and all
  factors at once), dead states/labels, goal-transition pruning, weak-bisimulation shrinking,
  label union
* `FtsSat.Undecidable.*` – back-inference (`Rect`) of regular languages is undecidable, already
  for two factors (`rect_undecidable`): computation histories of a fixed finite TM0 machine
  compiled from a universal code (`Machine`), the local rule and good histories (`History`),
  profile relations of two-factor languages (`Profile`), a regular expression whose profile
  relation is the complement of the halting computations (`Lang`), a primitive recursive coding
  of regular expressions (`RECode`), and the computable reduction from the halting problem (`Final`)
* `FtsSat.Orderings`  – the label ordering as an explicit parameter `ord : LabelOrder α`;
  all results stated for every ordering (`TAV.correct_all`, `TAC.correct_all`,
  `MicroStep.correct_all`, `IJCAI.SelfLoop.correct_all`, `IJCAI.SelfLoop.satisfiable_indep`)

See the separate document `FormalisationDeviations` (not part of this repository) for all differences between the papers and the formalisation.

Main results (for every horizon `N`):

* `FtsSat.TAV.correct       : (TAV.cnf F N).Satisfiable ↔ F.HasExStepPlan N`
* `FtsSat.TAC.correct       : (TAC.cnf F N).Satisfiable ↔ F.HasExStepPlan N`
* `FtsSat.MicroStep.correct : (MicroStep.cnf F N).Satisfiable ↔ F.HasExStepPlan N`
* `FtsSat.MicroStep.correctD : (MicroStep.cnfD F D N).Satisfiable ↔ F.HasExStepPlan N`
* `FtsSat.IJCAI.Seq.correct_config :
     (Seq.cnf (C.family F hC) N).Satisfiable ↔ ∃ π, F.IsPlan π ∧ π.length = N`
* `FtsSat.IJCAI.SelfLoop.correct_config :
     (SelfLoop.cnf (family F C m hC) N).Satisfiable ↔ Nonempty (ParPlan F m N)`
  with `SelfLoop.seq_iff` (sequential mode = plans of length `≤ N`) and `ParPlan.isPlan`
  (every ordering of every step is a plan: Theorem 1 of the IJCAI paper)

together with `FTS.HasExStepPlan.exists_plan` (soundness w.r.t. plans of the product) and
`FTS.IsPlan.hasExStepPlan` (every plan of length `≤ N` is an `∃`-step plan of makespan `N`).
-/
import FtsSat.TAV
import FtsSat.TAC
import FtsSat.MicroStep
import FtsSat.MicroStepDual
import FtsSat.IJCAI.Seq
import FtsSat.IJCAI.SelfLoopFamily
import FtsSat.Orderings
import FtsSat.Transform
import FtsSat.Drop
import FtsSat.TransformAt
import FtsSat.DropAt
import FtsSat.Catalogue
import FtsSat.Trace
import FtsSat.More
import FtsSat.Merge
import FtsSat.Phase
import FtsSat.PerFactor
import FtsSat.Inference
import FtsSat.Guarded
import FtsSat.OpenQuestions
import FtsSat.Compaction
import FtsSat.SimPrune
import FtsSat.FactorDrop
import FtsSat.Refine
import FtsSat.Collapse
import FtsSat.Split
import FtsSat.Mtauun
import FtsSat.Undecidable.Final
import FtsSat.Notions
