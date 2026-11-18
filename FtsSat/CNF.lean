/-
# Propositional CNF formulas

A minimal representation of CNF formulas over a type of variables `V`.  A clause is a set of
literals and a CNF formula is a set of clauses.  When `V` is finite (as it is for the encodings
once the relevant parameters are finite) these are finite objects; using sets keeps the
encodings close to their set-builder description in the paper and avoids decidability
book-keeping.

Assignments are `V → Prop` (classically the same as `V → Bool`).

Most constraints in the paper have the shape `x₁ ∧ ⋯ ∧ xₖ → y₁ ∨ ⋯ ∨ yₘ`, which is the clause
`¬x₁ ∨ ⋯ ∨ ¬xₖ ∨ y₁ ∨ ⋯ ∨ yₘ`; `Clause.imp` builds such a clause from the set of antecedent
variables and the set of consequent variables, and `Clause.sat_imp` shows that it means
exactly the implication.
-/
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed

namespace SAT

/-- A literal over variables `V`. -/
inductive Lit (V : Type*)
  | pos (v : V)
  | neg (v : V)

/-- An assignment of truth values to variables. -/
abbrev Assignment (V : Type*) := V → Prop

namespace Lit

variable {V : Type*}

/-- Truth of a literal under an assignment. -/
def Sat (a : Assignment V) : Lit V → Prop
  | pos v => a v
  | neg v => ¬ a v

@[simp] theorem sat_pos {a : Assignment V} {v : V} : (pos v).Sat a ↔ a v := Iff.rfl
@[simp] theorem sat_neg {a : Assignment V} {v : V} : (neg v).Sat a ↔ ¬ a v := Iff.rfl

/-- Renaming the variable of a literal. -/
def map {W : Type*} (f : V → W) : Lit V → Lit W
  | pos v => pos (f v)
  | neg v => neg (f v)

@[simp] theorem sat_map {W : Type*} {f : V → W} {a : Assignment W} {l : Lit V} :
    (l.map f).Sat a ↔ l.Sat (a ∘ f) := by
  cases l <;> rfl

end Lit

/-- A clause: a disjunction of literals. -/
abbrev Clause (V : Type*) := Set (Lit V)

/-- A CNF formula: a conjunction of clauses. -/
abbrev CNF (V : Type*) := Set (Clause V)

namespace Clause

variable {V : Type*}

/-- A clause is satisfied if one of its literals is. -/
def Sat (a : Assignment V) (c : Clause V) : Prop := ∃ l ∈ c, l.Sat a

/-- The clause `⋀ ante → ⋁ cons`, i.e. `⋁_{v ∈ ante} ¬v ∨ ⋁_{v ∈ cons} v`. -/
def imp (ante cons : Set V) : Clause V := Lit.neg '' ante ∪ Lit.pos '' cons

@[simp] theorem sat_imp {a : Assignment V} {ante cons : Set V} :
    (imp ante cons).Sat a ↔ ((∀ v ∈ ante, a v) → ∃ v ∈ cons, a v) := by
  classical
  simp only [Sat, imp, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨l, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩), hl⟩ h
    · exact absurd (h v hv) hl
    · exact ⟨v, hv, hl⟩
  · intro h
    by_cases H : ∀ v ∈ ante, a v
    · obtain ⟨v, hv, hav⟩ := h H
      exact ⟨_, Or.inr ⟨v, hv, rfl⟩, hav⟩
    · push Not at H
      obtain ⟨v, hv, hav⟩ := H
      exact ⟨_, Or.inl ⟨v, hv, rfl⟩, hav⟩

end Clause

namespace CNF

variable {V : Type*}

/-- An assignment satisfies a CNF formula if it satisfies all of its clauses. -/
def Sat (a : Assignment V) (φ : CNF V) : Prop := ∀ c ∈ φ, c.Sat a

/-- A CNF formula is satisfiable if some assignment satisfies it. -/
def Satisfiable (φ : CNF V) : Prop := ∃ a, Sat a φ

variable {a : Assignment V}

@[simp] theorem sat_union {φ ψ : CNF V} : Sat a (φ ∪ ψ) ↔ Sat a φ ∧ Sat a ψ := by
  simp [Sat, or_imp, forall_and]

@[simp] theorem sat_iUnion {κ : Sort*} {φ : κ → CNF V} : Sat a (⋃ k, φ k) ↔ ∀ k, Sat a (φ k) := by
  simp only [Sat, Set.mem_iUnion]
  exact ⟨fun h k c hc => h c ⟨k, hc⟩, fun h c ⟨k, hc⟩ => h k c hc⟩

@[simp] theorem sat_singleton {c : Clause V} : Sat a {c} ↔ c.Sat a := by
  simp [Sat]

@[simp] theorem sat_empty : Sat a (∅ : CNF V) := by
  simp [Sat]

/-- The CNF formula consisting of the single clause `⋀ ante → ⋁ cons`. -/
def imp (ante cons : Set V) : CNF V := {Clause.imp ante cons}

@[simp] theorem sat_imp {ante cons : Set V} :
    Sat a (imp ante cons) ↔ ((∀ v ∈ ante, a v) → ∃ v ∈ cons, a v) := by
  simp [imp]

/-- Renaming the variables of a CNF formula. -/
def map {W : Type*} (f : V → W) (φ : CNF V) : CNF W := (fun c => Lit.map f '' c) '' φ

@[simp] theorem sat_map {W : Type*} {f : V → W} {a : Assignment W} {φ : CNF V} :
    Sat a (φ.map f) ↔ Sat (a ∘ f) φ := by
  simp [Sat, Clause.Sat, map]

theorem Sat.mono {φ ψ : CNF V} (h : Sat a φ) (hψ : ψ ⊆ φ) : Sat a ψ :=
  fun c hc => h c (hψ hc)

end CNF

end SAT
