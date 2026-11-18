/-
# IJCAI 2026: the concrete transition constraints with the self-loop optimisation

Section 4.3: with the self-loop optimisation, "we remove all primal [constraints] containing
`l^t` [for `l ∈ L◦_k`] and all dual constraints with `l^t` on the left-hand side.  If an
`l ∈ L◦_k` appears on the right-hand side of a projected dual clause, [...] we replace all
occurrences of `l ∈ L◦_k` with `¬NS^t_k`".  Section 5.2: for chains parallelism, dual
constraints with labels on the right-hand side do no longer exclude impossible transitions.

We reuse the configuration type of the sequential encodings (`Seq.Config`) and define the
corresponding clauses over `s^t`, `l^t`, `s^{t+1}`, `NS^t_k`.  A configuration is well formed
for a mode if every omitted primal cell is covered by a clause that excludes it *in that mode*
(aggregated duals with labels on the right-hand side only exclude in the modes `seq` and
`slpar`).  Every well-formed configuration gives a valid local family, hence a correct
encoding (`correct_config`).

Deviation from the paper (see the separate document `FormalisationDeviations` (not part of this repository)): projection constraints (13) on the
(source, target) plane are only generated for `x ≠ y`, and the aggregated duals
`x^t → ⋁ y^{t+1}` / `y^{t+1} → ⋁ x^t` always contain the diagonal literal; otherwise empty
steps (no label selected), which the self-loop optimisation is designed to allow, would be
excluded for states without any self-loop.
-/
import FtsSat.IJCAI.SelfLoop
import FtsSat.IJCAI.Seq

namespace FtsSat.IJCAI.SelfLoop

open SAT

universe u v w

variable {ι : Type u} {α : Type v} {σ : ι → Type w} (F : FTS ι α σ) (C : Seq.Config ι α σ)

/-- The cell `(x, l, y)` is excluded in mode `m` by some other generated clause. -/
def Covered (m : Mode) (i : ι) (x : σ i) (l : α) (y : σ i) : Prop :=
  C.dual i l x ∨
  ((¬ ∃ y', F.T i x l y') ∧ (C.proj ∨ C.dLS i l ∨ (m ≠ .chains ∧ C.dSL i x))) ∨
  ((¬ ∃ x', F.T i x' l y) ∧ (C.proj ∨ C.dLT i l ∨ (m ≠ .chains ∧ C.dTL i y))) ∨
  (x ≠ y ∧ (¬ ∃ l', F.T i x l' y) ∧ (C.proj ∨ C.dST i x ∨ C.dTS i y))

/-- Well-formedness: primal constraints of moving labels are only omitted for covered cells. -/
def WF (m : Mode) : Prop :=
  ∀ i x l y, Moving F i l → ¬ F.T i x l y → C.noPrimal i x l y → Covered F C m i x l y

/-- The local clauses of factor `i`. -/
def localCNF (i : ι) : CNF (LVar (σ i) α) :=
  -- (7)/(8) for moving labels
  (⋃ (x) (l) (y) (_ : Moving F i l) (_ : ¬ F.T i x l y) (_ : ¬ C.noPrimal i x l y),
    CNF.imp {.lab l, .src x, .tgt y} ∅) ∪
  -- (9) for moving labels
  (⋃ (l) (x) (_ : Moving F i l) (_ : C.dual i l x),
    CNF.imp {.lab l, .src x} (LVar.tgt '' {y | F.T i x l y})) ∪
  -- (13)
  (⋃ (_ : C.proj) (x) (l) (_ : Moving F i l) (_ : ¬ ∃ y, F.T i x l y),
    CNF.imp {.src x, .lab l} ∅) ∪
  (⋃ (_ : C.proj) (l) (y) (_ : Moving F i l) (_ : ¬ ∃ x, F.T i x l y),
    CNF.imp {.lab l, .tgt y} ∅) ∪
  (⋃ (_ : C.proj) (x) (y) (_ : x ≠ y) (_ : ¬ ∃ l, F.T i x l y), CNF.imp {.src x, .tgt y} ∅) ∪
  -- aggregated duals; labels of `L◦` replaced by `¬NS`
  (⋃ (x) (_ : C.dSL i x),
    CNF.imp {.src x, .ns} (LVar.lab '' {l | Moving F i l ∧ ∃ y, F.T i x l y})) ∪
  (⋃ (l) (_ : Moving F i l) (_ : C.dLS i l),
    CNF.imp {.lab l} (LVar.src '' {x | ∃ y, F.T i x l y})) ∪
  (⋃ (y) (_ : C.dTL i y),
    CNF.imp {.tgt y, .ns} (LVar.lab '' {l | Moving F i l ∧ ∃ x, F.T i x l y})) ∪
  (⋃ (l) (_ : Moving F i l) (_ : C.dLT i l),
    CNF.imp {.lab l} (LVar.tgt '' {y | ∃ x, F.T i x l y})) ∪
  (⋃ (x) (_ : C.dST i x),
    CNF.imp {.src x} (insert (.tgt x) (LVar.tgt '' {y | ∃ l, F.T i x l y}))) ∪
  (⋃ (y) (_ : C.dTS i y),
    CNF.imp {.tgt y} (insert (.src y) (LVar.src '' {x | ∃ l, F.T i x l y})))

variable {F C} in
/-- In a legal step that changes the state, some selected moving label performs the change. -/
theorem _root_.FtsSat.IJCAI.LegalStep.exists_moving {i : ι} {x y : σ i} {A : α → Prop} (hL : LegalStep F i x A y)
    (hxy : x ≠ y) : ∃ l, A l ∧ Moving F i l ∧ F.T i x l y := by
  by_contra h
  push Not at h
  exact hxy (hL.stay fun l hA hM => absurd (hL.moving l hA hM) (h l hA hM))

variable [LinearOrder α]

/-- Every well-formed configuration gives a valid local family for mode `m`. -/
def family (m : Mode) (hC : WF F C m) : LocalFamily F m where
  fam := localCNF F C
  valid i x A y hL _ := by
    simp only [localCNF, CNF.sat_union, CNF.sat_iUnion, CNF.sat_imp, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, pt_lab, pt_src, pt_tgt, pt_ns,
      Set.mem_empty_iff_false, false_and, exists_false, imp_false, Set.exists_mem_image,
      Set.mem_ofPred_eq, exists_eq_or_imp, not_and, and_imp, and_assoc, exists_eq_right]
    have hstep : x ≠ y → ∃ l, F.T i x l y := fun hxy =>
      let ⟨l, _, _, hT⟩ := hL.exists_moving hxy; ⟨l, hT⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x' l y' hM hT - hA rfl rfl; exact hT (hL.moving l hA hM)
    · rintro l x' hM - hA rfl; exact hL.moving l hA hM
    · rintro - x' l hM hn rfl hA; exact hn ⟨y, hL.moving l hA hM⟩
    · rintro - l y' hM hn hA rfl; exact hn ⟨x, hL.moving l hA hM⟩
    · rintro - x' y' hne hn rfl rfl; exact hn (hstep hne)
    · intro x' _ hx hb
      obtain ⟨l, hA, hM⟩ := hb
      rw [hx]; exact ⟨l, hM, ⟨y, hL.moving l hA hM⟩, hA⟩
    · intro l hM _ hA; exact ⟨y, hL.moving l hA hM⟩
    · intro y' _ hy hb
      obtain ⟨l, hA, hM⟩ := hb
      rw [hy]; exact ⟨l, hM, ⟨x, hL.moving l hA hM⟩, hA⟩
    · intro l hM _ hA; exact ⟨x, hL.moving l hA hM⟩
    · intro x' _ hx
      rw [hx]
      by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr (hstep hxy)
    · intro y' _ hy
      rw [hy]
      by_cases hxy : x = y
      · exact Or.inl hxy.symm
      · exact Or.inr (hstep hxy)
  excl i x A y l hamo hA hM hT := by
    simp only [localCNF, CNF.sat_union, CNF.sat_iUnion, CNF.sat_imp, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, pt_lab, pt_src, pt_tgt, pt_ns,
      Set.mem_empty_iff_false, false_and, exists_false, imp_false, Set.exists_mem_image,
      Set.mem_ofPred_eq, exists_eq_or_imp, not_and, and_imp, and_assoc, exists_eq_right]
    intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    by_cases hnp : C.noPrimal i x l y
    · rcases hC i x l y hM hT hnp with hd | ⟨hn, hp | hd | ⟨hm, hd⟩⟩ |
        ⟨hn, hp | hd | ⟨hm, hd⟩⟩ | ⟨hne, hn, hp | hd | hd⟩
      · exact hT (h2 l x hM hd hA rfl)
      · exact h3 hp x l hM hn rfl hA
      · exact hn (h7 l hM hd hA)
      · obtain ⟨l', hM', hl', hA'⟩ := h6 x hd rfl ⟨l, hA, hM⟩
        exact hn (hamo hm l' l hA' hA hM' hM ▸ hl')
      · exact h4 hp l y hM hn hA rfl
      · exact hn (h9 l hM hd hA)
      · obtain ⟨l', hM', hl', hA'⟩ := h8 y hd rfl ⟨l, hA, hM⟩
        exact hn (hamo hm l' l hA' hA hM' hM ▸ hl')
      · exact h5 hp x y hne hn rfl rfl
      · rcases h10 x hd rfl with h | h
        · exact hne h
        · exact hn h
      · rcases h11 y hd rfl with h | h
        · exact hne h.symm
        · exact hn h
    · exact h1 x l y hM hT hnp hA rfl rfl

variable {F C} in
/-- **Correctness of every well-formed configuration** with the self-loop optimisation, in
every mode. -/
theorem correct_config [Fintype α] {m : Mode} (hC : WF F C m) {N : ℕ} :
    (cnf (family F C m hC) N).Satisfiable ↔ Nonempty (ParPlan F m N) :=
  correct

/-- The dual-constraint choices of the paper (dual iff a single relevant literal on the
right-hand side), without omitting primal constraints. -/
def paperDuals (proj : Prop) : Seq.Config ι α σ where
  dual i l x := ∃! y, F.T i x l y
  noPrimal _ _ _ _ := False
  proj := proj
  dSL i x := {l | Moving F i l ∧ ∃ y, F.T i x l y}.Subsingleton
  dLS i l := ∃! x, ∃ y, F.T i x l y
  dTL i y := {l | Moving F i l ∧ ∃ x, F.T i x l y}.Subsingleton
  dLT i l := ∃! y, ∃ x, F.T i x l y
  dST i x := ∀ y, (∃ l, F.T i x l y) → y = x
  dTS i y := ∀ x, (∃ l, F.T i x l y) → x = y

/-- The paper's configuration for mode `m`: in the modes `seq` and `slpar` every covered primal
constraint is omitted; for chains parallelism "we include both primal and dual constraints
and only omit primal constraints (8) if there is a primal constraint (13) covering it". -/
def paperConfig (m : Mode) (proj : Prop) : Seq.Config ι α σ :=
  { paperDuals F proj with
    noPrimal := fun i x l y =>
      if m = .chains then
        proj ∧ ((¬ ∃ y', F.T i x l y') ∨ (¬ ∃ x', F.T i x' l y) ∨ (x ≠ y ∧ ¬ ∃ l', F.T i x l' y))
      else Covered F (paperDuals F proj) m i x l y }

omit [LinearOrder α] in
theorem paperConfig_wf (m : Mode) (proj : Prop) : WF F (paperConfig F m proj) m := by
  intro i x l y _ _ hnp
  by_cases hm : m = .chains
  · simp only [paperConfig, hm, ite_true] at hnp
    obtain ⟨hp, h | h | ⟨hne, h⟩⟩ := hnp
    · exact Or.inr (Or.inl ⟨h, Or.inl hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, Or.inl hp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hne, h, Or.inl hp⟩))
  · simp only [paperConfig, hm, ite_false] at hnp
    exact hnp

/-- **Correctness of the paper's encodings with the self-loop optimisation** (with or without
projections), for sequential plans, self-loop parallelism and chains parallelism. -/
theorem correct_paper [Fintype α] {m : Mode} {proj : Prop} {N : ℕ} :
    (cnf (family F (paperConfig F m proj) m (paperConfig_wf F m proj)) N).Satisfiable ↔
      Nonempty (ParPlan F m N) :=
  correct

end FtsSat.IJCAI.SelfLoop
