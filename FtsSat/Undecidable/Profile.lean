/-
# Back-inference for two factors via profiles

Labels `A ⊕ A`: `inl` letters are relevant only in factor `false`, `inr` letters only in factor
`true` (`rel2`).  The *profile* of a word is the pair of its projections (`xs`, `ys`).
`Rect rel2 L` says that the profile relation of `L` is a rectangle (`rect2_iff`).

`rect_iff_not_sol`: if the profile relation of `L` is the complement of a functional relation
`Sol` that is empty on some first component, then `L` admits back-inference iff `Sol` is empty.
-/
import FtsSat.Inference

namespace FTS.Undec

variable {A : Type*}

/-- Two factors: `inl` letters live in factor `false`, `inr` letters in factor `true`. -/
def rel2 : A ⊕ A → Bool → Bool
  | Sum.inl _, j => !j
  | Sum.inr _, j => j

/-- Projection onto the first factor. -/
def xs : List (A ⊕ A) → List A := List.filterMap Sum.getLeft?

/-- Projection onto the second factor. -/
def ys : List (A ⊕ A) → List A := List.filterMap Sum.getRight?

@[simp] theorem xs_nil : xs ([] : List (A ⊕ A)) = [] := rfl
@[simp] theorem ys_nil : ys ([] : List (A ⊕ A)) = [] := rfl
@[simp] theorem xs_cons_inl (a : A) (u : List (A ⊕ A)) : xs (Sum.inl a :: u) = a :: xs u := rfl
@[simp] theorem xs_cons_inr (a : A) (u : List (A ⊕ A)) : xs (Sum.inr a :: u) = xs u := rfl
@[simp] theorem ys_cons_inl (a : A) (u : List (A ⊕ A)) : ys (Sum.inl a :: u) = ys u := rfl
@[simp] theorem ys_cons_inr (a : A) (u : List (A ⊕ A)) : ys (Sum.inr a :: u) = a :: ys u := rfl
@[simp] theorem xs_append (u v : List (A ⊕ A)) : xs (u ++ v) = xs u ++ xs v :=
  List.filterMap_append
@[simp] theorem ys_append (u v : List (A ⊕ A)) : ys (u ++ v) = ys u ++ ys v :=
  List.filterMap_append
@[simp] theorem xs_map_inl (w : List A) : xs (w.map Sum.inl) = w := by
  induction w <;> simp_all
@[simp] theorem ys_map_inl (w : List A) : ys (w.map Sum.inl) = [] := by
  induction w <;> simp_all
@[simp] theorem xs_map_inr (w : List A) : xs (w.map Sum.inr) = [] := by
  induction w <;> simp_all
@[simp] theorem ys_map_inr (w : List A) : ys (w.map Sum.inr) = w := by
  induction w <;> simp_all

theorem projR_false (u : List (A ⊕ A)) : projR rel2 false u = (xs u).map Sum.inl := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [projR_cons, rel2, ih]

theorem projR_true (u : List (A ⊕ A)) : projR rel2 true u = (ys u).map Sum.inr := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [projR_cons, rel2, ih]

/-- Back-inference for two factors: the profile relation is a rectangle. -/
theorem rect2_iff (L : Language (A ⊕ A)) :
    Rect rel2 L ↔ ∀ u₁ ∈ L, ∀ u₂ ∈ L, ∃ u ∈ L, xs u = xs u₁ ∧ ys u = ys u₂ := by
  constructor
  · intro h u₁ h₁ u₂ h₂
    obtain ⟨u, hu, hp⟩ := h (fun j => if j then u₂ else u₁) (fun j => by cases j <;> simpa)
    refine ⟨u, hu, ?_, ?_⟩
    · have := hp false
      simp only [projR_false, Bool.false_eq_true, ite_false] at this
      exact List.map_injective_iff.2 Sum.inl_injective this
    · have := hp true
      simp only [projR_true, ite_true] at this
      exact List.map_injective_iff.2 Sum.inr_injective this
  · intro h f hf
    obtain ⟨u, hu, h1, h2⟩ := h (f false) (hf false) (f true) (hf true)
    refine ⟨u, hu, fun j => ?_⟩
    cases j
    · rw [projR_false, projR_false, h1]
    · rw [projR_true, projR_true, h2]

/-- **Back-inference of a profile complement.** -/
theorem rect_iff_not_sol [Inhabited A] (L : Language (A ⊕ A)) (Sol : List A → List A → Prop)
    (hprof : ∀ w z, (∃ u ∈ L, xs u = w ∧ ys u = z) ↔ ¬ Sol w z)
    (hfun : ∀ w z z', Sol w z → Sol w z' → z = z') (w₀ : List A) (hw₀ : ∀ z, ¬ Sol w₀ z) :
    Rect rel2 L ↔ ∀ w z, ¬ Sol w z := by
  rw [rect2_iff]
  constructor
  · intro h w z hs
    have hne : z ++ [default] ≠ z := by simp
    obtain ⟨u₁, h₁, e₁, -⟩ := (hprof w (z ++ [default])).2 (fun hs' => hne (hfun _ _ _ hs' hs))
    obtain ⟨u₂, h₂, -, e₂⟩ := (hprof w₀ z).2 (hw₀ z)
    obtain ⟨u, hu, e, e'⟩ := h u₁ h₁ u₂ h₂
    exact (hprof w z).1 ⟨u, hu, e.trans e₁, e'.trans e₂⟩ hs
  · intro h u₁ _ u₂ _
    exact (hprof (xs u₁) (ys u₂)).2 (h _ _)

end FTS.Undec
