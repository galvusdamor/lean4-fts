/-
# IJCAI 2026 encodings, sequential (Sections 3 and 4.1–4.2)

The sequential encodings consist of
* (1)–(4): exactly one state per factor and time point, initial and goal states (`baseCNF`),
* (5), (6): exactly one label per time step,
* clauses encoding the transition relation of every factor, over `s^t`, `l^t`, `s^{t+1}`.

The paper discusses many equivalent ways to encode the transition relation: the baseline
primal constraints (7) (= the constraint-per-line primal constraints (8) in CNF), the dual
constraints (9), the projection constraints (13) with omission of covered primal
constraints, and six kinds of aggregated ("2D") dual constraints.

We first prove a generic theorem (`correct`): *any* family of local clauses that is
(a) satisfied by every transition of the factor and (b) violated by every non-transition
gives a correct encoding.  We then define a concrete, configurable family (`Config.family`)
covering all the constraint types of Sections 4.1–4.2, and show that every well-formed
configuration (every omitted primal cell is covered by a generated clause) satisfies (a) and
(b).  The baseline encoding and the paper's default choices are instances.

Semantics: the encoding with horizon `N` is satisfiable iff there is a plan of length
*exactly* `N` (constraint (5) forces a label in every time step).
-/
import FtsSat.IJCAI.Common

namespace FtsSat.IJCAI.Seq

open SAT

universe u v w

variable {ι : Type u} {α : Type v} {σ : ι → Type w} (F : FTS ι α σ)

/-- A local family of clauses encoding the transition relation of every factor in the
sequential setting (exactly one label per step). -/
structure LocalFamily where
  fam : (i : ι) → CNF (LVar (σ i) α)
  /-- every transition satisfies the clauses -/
  valid : ∀ i x l y (b : Prop), F.T i x l y → CNF.Sat (pt x (· = l) y b) (fam i)
  /-- every non-transition violates some clause -/
  excl : ∀ i x l y (b : Prop), ¬ F.T i x l y → ¬ CNF.Sat (pt x (· = l) y b) (fam i)

variable {F}

/-- The sequential encoding with horizon `N` for a local family `Φ`. -/
def cnf (Φ : LocalFamily F) (N : ℕ) : CNF (Var ι α σ) :=
  baseCNF F N Var.state ∪
    ⋃ (t) (_ : t < N), (exactlyOne (Var.label t) ∪ ⋃ i, (Φ.fam i).map (embed t i))

theorem sound {Φ : LocalFamily F} {N : ℕ} (h : (cnf Φ N).Satisfiable) :
    ∃ π, F.IsPlan π ∧ π.length = N := by
  classical
  obtain ⟨a, ha⟩ := h
  simp only [cnf, CNF.sat_union, sat_baseCNF_iff, CNF.sat_iUnion, sat_exactlyOne,
    CNF.sat_map] at ha
  obtain ⟨hb, hstep⟩ := ha
  choose lab hlab using fun (t : Fin N) => (hstep t t.2).1
  set q := hb.state F N
  refine ⟨List.ofFn lab, ?_, by simp⟩
  apply isPlan_of_run F q
  · intro i
    obtain ⟨s, hs, has⟩ := hb.init i
    rw [hb.eq_state (Nat.zero_le _) has] at hs; exact hs
  · intro i
    obtain ⟨s, hs, has⟩ := hb.goal i
    simp only [List.length_ofFn]
    rw [hb.eq_state le_rfl has] at hs; exact hs
  · intro t ht i
    simp only [List.length_ofFn] at ht
    simp only [List.getElem_ofFn]
    have hfam := (hstep t ht).2 i
    rw [comp_embed_eq hb ht i] at hfam
    have hA : (fun l => a (Var.label t l)) = (· = lab ⟨t, ht⟩) := by
      funext l
      exact propext ⟨fun h => (hlab ⟨t, ht⟩).2 l h, fun h => h ▸ (hlab ⟨t, ht⟩).1⟩
    rw [hA] at hfam
    by_contra hT
    exact Φ.excl i _ _ _ _ hT hfam

theorem complete {Φ : LocalFamily F} {N : ℕ} {π : List α} (h : F.IsPlan π)
    (hN : π.length = N) : (cnf Φ N).Satisfiable := by
  obtain ⟨q, h0, hg, hT⟩ := IsPlan.exists_run F h
  let a : Assignment (Var ι α σ)
    | .state t i s => s = q t i
    | .label t l => ∃ ht : t < π.length, π[t] = l
    | _ => False
  refine ⟨a, ?_⟩
  simp only [cnf, CNF.sat_union, sat_baseCNF_iff, CNF.sat_iUnion, sat_exactlyOne,
    CNF.sat_map]
  refine ⟨⟨fun t _ i => ⟨q t i, rfl, fun _ h => h⟩, fun i => ⟨q 0 i, h0 i, rfl⟩,
    fun i => ⟨q N i, hN ▸ hg i, rfl⟩⟩, fun t ht => ⟨?_, fun i => ?_⟩⟩
  · subst hN
    exact ⟨π[t], ⟨ht, rfl⟩, fun l ⟨_, hl⟩ => hl.symm⟩
  · subst hN
    have : a ∘ embed t i = pt (q t i) (· = π[t]) (q (t + 1) i) False := by
      funext v
      cases v with
      | src s => rfl
      | tgt s => rfl
      | lab l => exact propext ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨ht, h.symm⟩⟩
      | ns => rfl
    rw [this]
    exact Φ.valid i _ _ _ _ (hT t ht i)

/-- **Correctness of the sequential encodings**: for every local family that is satisfied by
all transitions and violated by all non-transitions, the encoding with horizon `N` is
satisfiable iff there is a plan of length `N`. -/
theorem correct {Φ : LocalFamily F} {N : ℕ} :
    (cnf Φ N).Satisfiable ↔ ∃ π, F.IsPlan π ∧ π.length = N :=
  ⟨sound, fun ⟨_, h, hN⟩ => complete h hN⟩

/-! ## The concrete constraint types of Sections 4.1 and 4.2 -/

/-- Which constraints of Sections 4.1–4.2 are generated (for every factor). -/
structure Config (ι : Type u) (α : Type v) (σ : ι → Type w) where
  /-- generate the dual constraint (9) for row `(l, x)` -/
  dual : (i : ι) → α → σ i → Prop
  /-- do *not* generate the primal constraint (7)/(8) for the cell `(x, l, y)` -/
  noPrimal : (i : ι) → σ i → α → σ i → Prop
  /-- generate the projection constraints (13) -/
  proj : Prop
  /-- aggregated duals: `x^t → ⋁ {l^t | l applicable in x}` -/
  dSL : (i : ι) → σ i → Prop
  /-- aggregated duals: `l^t → ⋁ {x^t | l applicable in x}` -/
  dLS : (i : ι) → α → Prop
  /-- aggregated duals: `y^{t+1} → ⋁ {l^t | l has a transition into y}` -/
  dTL : (i : ι) → σ i → Prop
  /-- aggregated duals: `l^t → ⋁ {y^{t+1} | l has a transition into y}` -/
  dLT : (i : ι) → α → Prop
  /-- aggregated duals: `x^t → ⋁ {y^{t+1} | some transition x → y}` -/
  dST : (i : ι) → σ i → Prop
  /-- aggregated duals: `y^{t+1} → ⋁ {x^t | some transition x → y}` -/
  dTS : (i : ι) → σ i → Prop

namespace Config

variable (F) (C : Config ι α σ)

/-- The cell `(x, l, y)` is excluded by some other generated clause. -/
def Covered (i : ι) (x : σ i) (l : α) (y : σ i) : Prop :=
  C.dual i l x ∨
  ((¬ ∃ y', F.T i x l y') ∧ (C.proj ∨ C.dSL i x ∨ C.dLS i l)) ∨
  ((¬ ∃ x', F.T i x' l y) ∧ (C.proj ∨ C.dTL i y ∨ C.dLT i l)) ∨
  ((¬ ∃ l', F.T i x l' y) ∧ (C.proj ∨ C.dST i x ∨ C.dTS i y))

/-- Well-formedness: primal constraints are only omitted for covered cells. -/
def WF : Prop := ∀ i x l y, ¬ F.T i x l y → C.noPrimal i x l y → C.Covered F i x l y

/-- The local clauses of factor `i` generated by the configuration. -/
def localCNF (i : ι) : CNF (LVar (σ i) α) :=
  -- (7)/(8): primal constraints
  (⋃ (x) (l) (y) (_ : ¬ F.T i x l y) (_ : ¬ C.noPrimal i x l y),
    CNF.imp {.lab l, .src x, .tgt y} ∅) ∪
  -- (9): dual constraints
  (⋃ (l) (x) (_ : C.dual i l x), CNF.imp {.lab l, .src x} (LVar.tgt '' {y | F.T i x l y})) ∪
  -- (13): projections onto (source, label), (label, target), (source, target)
  (⋃ (_ : C.proj) (x) (l) (_ : ¬ ∃ y, F.T i x l y), CNF.imp {.src x, .lab l} ∅) ∪
  (⋃ (_ : C.proj) (l) (y) (_ : ¬ ∃ x, F.T i x l y), CNF.imp {.lab l, .tgt y} ∅) ∪
  (⋃ (_ : C.proj) (x) (y) (_ : ¬ ∃ l, F.T i x l y), CNF.imp {.src x, .tgt y} ∅) ∪
  -- aggregated dual constraints
  (⋃ (x) (_ : C.dSL i x), CNF.imp {.src x} (LVar.lab '' {l | ∃ y, F.T i x l y})) ∪
  (⋃ (l) (_ : C.dLS i l), CNF.imp {.lab l} (LVar.src '' {x | ∃ y, F.T i x l y})) ∪
  (⋃ (y) (_ : C.dTL i y), CNF.imp {.tgt y} (LVar.lab '' {l | ∃ x, F.T i x l y})) ∪
  (⋃ (l) (_ : C.dLT i l), CNF.imp {.lab l} (LVar.tgt '' {y | ∃ x, F.T i x l y})) ∪
  (⋃ (x) (_ : C.dST i x), CNF.imp {.src x} (LVar.tgt '' {y | ∃ l, F.T i x l y})) ∪
  (⋃ (y) (_ : C.dTS i y), CNF.imp {.tgt y} (LVar.src '' {x | ∃ l, F.T i x l y}))

variable {F} in
theorem sat_localCNF_iff {i : ι} {x y : σ i} {l : α} {b : Prop} :
    CNF.Sat (pt x (· = l) y b) (C.localCNF F i) ↔
      (¬ F.T i x l y → C.noPrimal i x l y) ∧
      (C.dual i l x → F.T i x l y) ∧
      (C.proj → (∃ y', F.T i x l y') ∧ (∃ x', F.T i x' l y) ∧ (∃ l', F.T i x l' y)) ∧
      (C.dSL i x → ∃ y', F.T i x l y') ∧ (C.dLS i l → ∃ y', F.T i x l y') ∧
      (C.dTL i y → ∃ x', F.T i x' l y) ∧ (C.dLT i l → ∃ x', F.T i x' l y) ∧
      (C.dST i x → ∃ l', F.T i x l' y) ∧ (C.dTS i y → ∃ l', F.T i x l' y) := by
  simp only [localCNF, CNF.sat_union, CNF.sat_iUnion, CNF.sat_imp, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, pt_lab, pt_src, pt_tgt,
    Set.mem_empty_iff_false, false_and, exists_false, imp_false, Set.exists_mem_image,
    Set.mem_ofPred_eq, exists_eq_right, not_and, and_imp, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨fun hT => ?_, fun hd => h2 l x hd rfl rfl, fun hp => ⟨?_, ?_, ?_⟩, fun hd => h6 x hd rfl,
      fun hd => h7 l hd rfl, fun hd => h8 y hd rfl, fun hd => h9 l hd rfl,
      fun hd => h10 x hd rfl, fun hd => h11 y hd rfl⟩
    · by_contra ho; exact h1 x l y hT ho rfl rfl rfl
    · by_contra hn; exact h3 hp x l hn rfl rfl
    · by_contra hn; exact h4 hp l y hn rfl rfl
    · by_contra hn; exact h5 hp x y hn rfl rfl
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x' l' y' hT ho rfl rfl rfl; exact ho (h1 hT)
    · rintro l' x' hd rfl rfl; exact h2 hd
    · rintro hp x' l' hn rfl rfl; exact hn (h3 hp).1
    · rintro hp l' y' hn rfl rfl; exact hn (h3 hp).2.1
    · rintro hp x' y' hn rfl rfl; exact hn (h3 hp).2.2
    · rintro x' hd rfl; exact h4 hd
    · rintro l' hd rfl; exact h5 hd
    · rintro y' hd rfl; exact h6 hd
    · rintro l' hd rfl; exact h7 hd
    · rintro x' hd rfl; exact h8 hd
    · rintro y' hd rfl; exact h9 hd

/-- Every well-formed configuration yields a valid local family. -/
def family (hC : C.WF F) : LocalFamily F where
  fam := C.localCNF F
  valid i x l y b hT := by
    rw [sat_localCNF_iff]
    exact ⟨fun h => absurd hT h, fun _ => hT, fun _ => ⟨⟨y, hT⟩, ⟨x, hT⟩, ⟨l, hT⟩⟩,
      fun _ => ⟨y, hT⟩, fun _ => ⟨y, hT⟩, fun _ => ⟨x, hT⟩, fun _ => ⟨x, hT⟩, fun _ => ⟨l, hT⟩,
      fun _ => ⟨l, hT⟩⟩
  excl i x l y b hT := by
    rw [sat_localCNF_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rcases hC i x l y hT (h1 hT) with hd | ⟨hn, hp | hd | hd⟩ | ⟨hn, hp | hd | hd⟩ |
      ⟨hn, hp | hd | hd⟩
    · exact hT (h2 hd)
    · exact hn (h3 hp).1
    · exact hn (h4 hd)
    · exact hn (h5 hd)
    · exact hn (h3 hp).2.1
    · exact hn (h6 hd)
    · exact hn (h7 hd)
    · exact hn (h3 hp).2.2
    · exact hn (h8 hd)
    · exact hn (h9 hd)

end Config

/-- The baseline encoding: only the primal constraints (7). -/
def Config.baseline : Config ι α σ where
  dual _ _ _ := False
  noPrimal _ _ _ _ := False
  proj := False
  dSL _ _ := False
  dLS _ _ := False
  dTL _ _ := False
  dLT _ _ := False
  dST _ _ := False
  dTS _ _ := False

theorem Config.baseline_wf : (Config.baseline (ι := ι) (α := α) (σ := σ)).WF F := fun _ _ _ _ _ h => h.elim

variable (F) in
/-- The paper's choices (with projections enabled iff `proj`): a dual constraint is generated
iff its right-hand side has a single literal, and every primal constraint covered by another
generated constraint is omitted. -/
def Config.paper (proj : Prop) : Config ι α σ where
  dual i l x := ∃! y, F.T i x l y
  noPrimal i x l y := (Config.mk (fun i l x => ∃! y, F.T i x l y) (fun _ _ _ _ => False) proj
    (fun i x => ∃! l, ∃ y, F.T i x l y) (fun i l => ∃! x, ∃ y, F.T i x l y)
    (fun i y => ∃! l, ∃ x, F.T i x l y) (fun i l => ∃! y, ∃ x, F.T i x l y)
    (fun i x => ∃! y, ∃ l, F.T i x l y) (fun i y => ∃! x, ∃ l, F.T i x l y)).Covered F i x l y
  proj := proj
  dSL i x := ∃! l, ∃ y, F.T i x l y
  dLS i l := ∃! x, ∃ y, F.T i x l y
  dTL i y := ∃! l, ∃ x, F.T i x l y
  dLT i l := ∃! y, ∃ x, F.T i x l y
  dST i x := ∃! y, ∃ l, F.T i x l y
  dTS i y := ∃! x, ∃ l, F.T i x l y

theorem Config.paper_wf (proj : Prop) : (Config.paper F proj).WF F := fun _ _ _ _ _ h => h

/-- **Correctness of every well-formed configuration** of the sequential encoding. -/
theorem correct_config {C : Config ι α σ} (hC : C.WF F) {N : ℕ} :
    (cnf (C.family F hC) N).Satisfiable ↔ ∃ π, F.IsPlan π ∧ π.length = N :=
  correct

/-- **Correctness of the baseline encoding** (constraints (1)–(7)). -/
theorem correct_baseline {N : ℕ} :
    (cnf (Config.baseline.family F Config.baseline_wf) N).Satisfiable ↔
      ∃ π, F.IsPlan π ∧ π.length = N :=
  correct

/-- **Correctness of the paper's configuration** (constraint-per-line with duals, projections,
aggregated duals). -/
theorem correct_paper {proj : Prop} {N : ℕ} :
    (cnf ((Config.paper F proj).family F (Config.paper_wf proj)) N).Satisfiable ↔
      ∃ π, F.IsPlan π ∧ π.length = N :=
  correct

end FtsSat.IJCAI.Seq
