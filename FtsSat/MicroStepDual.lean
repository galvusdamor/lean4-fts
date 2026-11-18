/-
# Micro-step encoding with dual constraints

`layers_in_layers.tex`: "Dual constraints in the sense of [Filipe et al., IJCAI 2026] can also
be generated instead when the right hand side of the implication only contains one literal.
However, (ms-src) and (ms-tgt) can only be generated in the form `label ⇒ state` [...]
Additionally, the dual version of (ms-pair) would need to include on the right hand side of the
implication the state from the left hand side."

For every *row* of a primal constraint family we may generate the dual constraint instead:

* (ms-src)    row `l`:      primal `s^{k-1}_x → ¬l_k` for all `x ∉ src(l_k)`;
                            dual   `l_k → ⋁_{x ∈ src(l_k)} s^{k-1}_x`.
* (ms-tgt)    row `l`:      primal `l_k → ¬s^k_y` for all `y ∉ tgt(l_k)`;
                            dual   `l_k → ⋁_{y ∈ tgt(l_k)} s^k_y`.
* (ms-pair)   row `(l,x)`:  primal `s^{k-1}_x → ¬s^k_y` for all `y ≠ x`, `(x,l_k,y) ∉ T`;
                            dual   `s^{k-1}_x → s^k_x ∨ ⋁_{y ≠ x, (x,l_k,y) ∈ T} s^k_y`.
* (ms-noloop) row `(l,x)`:  primal `s^{k-1}_x ∧ l_k → ¬s^k_x`;
                            dual   `s^{k-1}_x ∧ l_k → ⋁_{y ≠ x, (x,l_k,y) ∈ T} s^k_y`.

The choice is given by an arbitrary `DualConfig` (the paper's policy "dualise iff the dual has a
single literal on the right-hand side" is `DualConfig.paper`).  We show that for *every* choice
the clauses have exactly the same models as the all-primal encoding (`sat_cnfD_iff`), hence the
encoding is correct (`correctD`).
-/
import FtsSat.MicroStep

namespace FtsSat.MicroStep

open SAT Var

universe u v w

variable {ι : Type u} {α : Type v} {σ : ι → Type w} [LinearOrder α] [Fintype α]

/-- Which rows of which constraint families are generated in dual form. -/
structure DualConfig (ι : Type u) (α : Type v) (σ : ι → Type w) where
  src : ι → α → Prop
  tgt : ι → α → Prop
  pair : (i : ι) → α → σ i → Prop
  noloop : (i : ι) → α → σ i → Prop

/-- The all-primal configuration (the encoding of `MicroStep.cnf`). -/
def DualConfig.primal : DualConfig ι α σ := ⟨fun _ _ => False, fun _ _ => False,
  fun _ _ _ => False, fun _ _ _ => False⟩

/-- The paper's policy: use the dual form iff its right-hand side is a single literal. -/
def DualConfig.paper (F : FTS ι α σ) : DualConfig ι α σ where
  src i l := ∃! x, HasOut F i x l
  tgt i l := ∃! y, HasIn F i y l
  pair i l x := ¬ ∃ y, y ≠ x ∧ F.T i x l y
  noloop i l x := ∃! y, y ≠ x ∧ F.T i x l y

variable (F : FTS ι α σ) (D : DualConfig ι α σ)

/-- The clauses of the micro-step encoding with dual constraints, for factor `i`, step `t`. -/
noncomputable def stepCNFD (t : ℕ) (i : ι) : CNF (Var ι α σ) :=
  -- (ms-eo)
  (⋃ (k) (_ : ¬ IsMax k), exactlyOne (layer t i k)) ∪
  -- (ms-frame)
  (⋃ (l) (x), CNF.imp {inVar t i l x} {outVar t i l x, label t l}) ∪
  -- (ms-src), primal rows
  (⋃ (l) (_ : ¬ D.src i l) (x) (_ : ¬ HasOut F i x l), CNF.imp {inVar t i l x, label t l} ∅) ∪
  -- (ms-src), dual rows
  (⋃ (l) (_ : D.src i l), CNF.imp {label t l} ((inVar t i l ·) '' {x | HasOut F i x l})) ∪
  -- (ms-tgt), primal rows
  (⋃ (l) (_ : ¬ D.tgt i l) (y) (_ : ¬ HasIn F i y l), CNF.imp {label t l, outVar t i l y} ∅) ∪
  -- (ms-tgt), dual rows
  (⋃ (l) (_ : D.tgt i l), CNF.imp {label t l} ((outVar t i l ·) '' {y | HasIn F i y l})) ∪
  -- (ms-pair), primal rows
  (⋃ (l) (x) (_ : ¬ D.pair i l x) (y) (_ : x ≠ y) (_ : ¬ F.T i x l y),
    CNF.imp {inVar t i l x, outVar t i l y} ∅) ∪
  -- (ms-pair), dual rows
  (⋃ (l) (x) (_ : D.pair i l x), CNF.imp {inVar t i l x}
    (insert (outVar t i l x) ((outVar t i l ·) '' {y | y ≠ x ∧ F.T i x l y}))) ∪
  -- (ms-noloop), primal rows
  (⋃ (l) (x) (_ : HasOut F i x l) (_ : ¬ F.T i x l x) (_ : ¬ D.noloop i l x),
    CNF.imp {inVar t i l x, label t l, outVar t i l x} ∅) ∪
  -- (ms-noloop), dual rows
  (⋃ (l) (x) (_ : HasOut F i x l) (_ : ¬ F.T i x l x) (_ : D.noloop i l x),
    CNF.imp {inVar t i l x, label t l} ((outVar t i l ·) '' {y | y ≠ x ∧ F.T i x l y}))

/-- The micro-step encoding with dual constraints chosen by `D`. -/
noncomputable def cnfD (N : ℕ) : CNF (Var ι α σ) :=
  baseCNF F N state ∪ ⋃ (t) (_ : t < N) (i), stepCNFD F D t i

variable {F D}

/-- The input layer of every micro-step contains exactly one state. -/
theorem eo_inVar {N t : ℕ} {i : ι} {a : Assignment (Var ι α σ)} (hb : BaseModel F N state a)
    (ht : t < N) (heo : ∀ k, ¬ IsMax k → ∃! s, a (layer t i k s)) (l : α) :
    ∃! s, a (inVar t i l s) := by
  by_cases hl : IsMin l
  · simp_rw [inVar_of_isMin hl]; exact hb.eo t ht.le i
  · simp_rw [inVar_of_covBy (lpred_covBy hl),
      outVar_of_not_isMax (not_isMax_of_lt (lpred_covBy hl).lt)]
    exact heo _ (not_isMax_of_lt (lpred_covBy hl).lt)

omit [Fintype α] in
/-- The output layer of every micro-step contains exactly one state. -/
theorem eo_outVar {N t : ℕ} {i : ι} {a : Assignment (Var ι α σ)} (hb : BaseModel F N state a)
    (ht : t < N) (heo : ∀ k, ¬ IsMax k → ∃! s, a (layer t i k s)) (l : α) :
    ∃! s, a (outVar t i l s) := by
  by_cases hl : IsMax l
  · simp_rw [outVar_of_isMax hl]; exact hb.eo (t + 1) ht i
  · simp_rw [outVar_of_not_isMax hl]; exact heo l hl

theorem sat_stepCNFD_iff {N t : ℕ} {i : ι} {a : Assignment (Var ι α σ)}
    (hb : BaseModel F N state a) (ht : t < N) :
    CNF.Sat a (stepCNFD F D t i) ↔ StepModel F t i a := by
  simp only [stepCNFD, CNF.sat_union, CNF.sat_iUnion, CNF.sat_imp, sat_exactlyOne,
    Set.mem_singleton_iff, forall_eq, Set.mem_insert_iff, exists_eq_or_imp,
    Set.mem_empty_iff_false, false_and, exists_false, imp_false, forall_eq_or_imp,
    exists_eq_left, Set.exists_mem_image, Set.mem_ofPred_eq, and_assoc, not_and]
  constructor
  · rintro ⟨heo, hfr, hsP, hsD, htP, htD, hpP, hpD, hnP, hnD⟩
    have hin := eo_inVar hb ht heo
    have hout := eo_outVar hb ht heo
    refine ⟨heo, ?_, ?_, ?_, ?_, ?_⟩
    · intro l x hx hl
      rcases hfr l x hx with h | h
      · exact h
      · exact absurd h hl
    · intro l x hO hx hl
      by_cases hD : D.src i l
      · obtain ⟨x', hO', hx'⟩ := hsD l hD hl
        exact hO ((hin l).unique hx hx' ▸ hO')
      · exact hsP l hD x hO hx hl
    · intro l y hI hl hy
      by_cases hD : D.tgt i l
      · obtain ⟨y', hI', hy'⟩ := htD l hD hl
        exact hI ((hout l).unique hy hy' ▸ hI')
      · exact htP l hD y hI hl hy
    · intro l x y hxy hT hx hy
      by_cases hD : D.pair i l x
      · rcases hpD l x hD hx with h | ⟨y', hne, hT', hy'⟩
        · exact hxy ((hout l).unique h hy)
        · exact hT ((hout l).unique hy hy' ▸ hT')
      · exact hpP l x hD y hxy hT hx hy
    · intro l x hO hT hx hl hy
      by_cases hD : D.noloop i l x
      · obtain ⟨y', hne, -, hy'⟩ := hnD l x hO hT hD ⟨hx, hl⟩
        exact hne ((hout l).unique hy' hy)
      · exact hnP l x hO hT hD hx hl hy
  · rintro ⟨heo, hfr, hs, htg, hp, hn⟩
    have hin := eo_inVar hb ht heo
    have hout := eo_outVar hb ht heo
    refine ⟨heo, ?_, fun l _ x hO hx hl => hs l x hO hx hl, ?_,
      fun l _ y hI hl hy => htg l y hI hl hy, ?_, fun l x _ y hxy hT hx hy => hp l x y hxy hT hx hy,
      ?_, fun l x hO hT _ hx hl hy => hn l x hO hT hx hl hy, ?_⟩
    · intro l x hx
      by_cases hl : a (label t l)
      · exact Or.inr hl
      · exact Or.inl (hfr l x hx hl)
    · intro l _ hl
      obtain ⟨x, hx, -⟩ := hin l
      refine ⟨x, ?_, hx⟩
      by_contra hO; exact hs l x hO hx hl
    · intro l _ hl
      obtain ⟨y, hy, -⟩ := hout l
      refine ⟨y, ?_, hy⟩
      by_contra hI; exact htg l y hI hl hy
    · intro l x _ hx
      obtain ⟨y, hy, -⟩ := hout l
      by_cases hxy : x = y
      · exact Or.inl (hxy ▸ hy)
      · refine Or.inr ⟨y, Ne.symm hxy, ?_, hy⟩
        by_contra hT; exact hp l x y hxy hT hx hy
    · rintro l x hO hT _ ⟨hx, hl⟩
      obtain ⟨y, hy, -⟩ := hout l
      refine ⟨y, ?_, ?_, hy⟩
      · rintro rfl; exact hn l y hO hT hx hl hy
      · by_contra hT'
        exact hp l x y (by rintro rfl; exact hn l x hO hT hx hl hy) hT' hx hy

/-- For every choice of dual rows, the encoding has exactly the models of the primal one. -/
theorem sat_cnfD_iff {N : ℕ} {a : Assignment (Var ι α σ)} :
    CNF.Sat a (cnfD F D N) ↔ Model F N a := by
  simp only [cnfD, CNF.sat_union, sat_baseCNF_iff, CNF.sat_iUnion]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun t ht i => (sat_stepCNFD_iff hb ht).1 (h t ht i)⟩
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun t ht i => (sat_stepCNFD_iff hb ht).2 (h t ht i)⟩

theorem cnfD_satisfiable_iff {N : ℕ} :
    (cnfD F D N).Satisfiable ↔ (cnf F N).Satisfiable := by
  simp only [CNF.Satisfiable, sat_cnfD_iff, sat_cnf_iff]

/-- **Correctness of the micro-step encoding with dual constraints**, for every choice of
dualised rows. -/
theorem correctD [Nonempty α] {N : ℕ} : (cnfD F D N).Satisfiable ↔ F.HasExStepPlan N := by
  rw [cnfD_satisfiable_iff, correct]

end FtsSat.MicroStep
