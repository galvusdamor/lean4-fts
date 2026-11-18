/-
# Multi-label union and compression to synchronisation points

Labels of `A` are single-home (τ outside their home factor, `HomeTau`).

* **Multi-label union** (`mem_parStep_iff_of_injOn`, `multiUnion_correspondence`): if the labels
  of `A` have pairwise different homes, the parallel-step language of `A` is exactly the set of
  all repetition-free words over `A` – the union of `l₁, …, lₙ` generalising
  `{ε, l, l', l l', l' l}`.  Labels sharing a home are alternatives: at most one of them per
  factor (`parStep` in general).
* **Compression to synchronisation points** (`phase_correspondence`): add one macro `A∗` and,
  for every label `c`, one macro `A∗ c`; drop all original labels.  Plans correspond, and every
  plan `π` of `F` is the expansion of a transformed plan of length at most
  `1 + #(labels of π outside A)`: all single-home labels between two synchronising labels are
  collapsed into the next synchronising label.
-/
import FtsSat.Trace

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {σ : ι → Type*}

/-! ## Multi-label union -/

section MultiUnion

variable [DecidableEq ι] {home : α → ι} {F : FTS ι α σ} {A : Set α}

theorem proj_eq_nil_or_singleton_of_parP {j : ι} {w : List α} (h : proj home j w ∈ parP home A j) :
    proj home j w = [] ∨ ∃ a ∈ A, home a = j ∧ proj home j w = [a] := h

theorem mem_proj_iff {j : ι} {w : List α} {a : α} : a ∈ proj home j w ↔ a ∈ w ∧ home a = j := by
  simp [proj, List.mem_filter]

/-- **Multi-label union.**  If the homes of the labels in `A` are pairwise different, the
parallel-step language of `A` consists exactly of the repetition-free words over `A`. -/
theorem mem_parStep_iff_of_injOn (hinj : Set.InjOn home A) {w : List α} :
    w ∈ parStep home A ↔ Over A w ∧ w.Nodup := by
  classical
  constructor
  · rintro ⟨hA, hP⟩
    refine ⟨hA, ?_⟩
    -- two equal letters would give a projection of length ≥ 2
    rw [List.nodup_iff_count_le_one]
    intro a
    by_contra hc
    push Not at hc
    have hcount : 2 ≤ (proj home (home a) w).count a := by
      rw [proj, List.count_filter (by simp)]; omega
    rcases hP (home a) with h | ⟨b, -, -, h⟩
    · rw [h] at hcount; simp at hcount
    · rw [h] at hcount
      have : [b].count a ≤ 1 := by
        rw [List.count_singleton]; split_ifs <;> omega
      omega
  · rintro ⟨hA, hnd⟩
    refine ⟨hA, fun j => ?_⟩
    by_cases hex : ∃ a ∈ w, home a = j
    · obtain ⟨a, ha, haj⟩ := hex
      refine Or.inr ⟨a, hA a ha, haj, ?_⟩
      -- the projection contains `a` and nothing else, and `a` only once
      have hsub : ∀ b ∈ proj home j w, b = a := by
        intro b hb
        rw [mem_proj_iff] at hb
        exact hinj (hA b hb.1) (hA a ha) (hb.2.trans haj.symm)
      have hnd' : (proj home j w).Nodup := hnd.filter _
      have hmem : a ∈ proj home j w := mem_proj_iff.2 ⟨ha, haj⟩
      have hrep : proj home j w = List.replicate (proj home j w).length a :=
        List.eq_replicate_iff.2 ⟨rfl, hsub⟩
      have hle : (proj home j w).length ≤ 1 := by
        have := hnd'
        rw [hrep, List.nodup_replicate] at this
        omega
      have hpos : 0 < (proj home j w).length := List.length_pos_of_mem hmem
      have h1 : (proj home j w).length = 1 := by omega
      rw [hrep, h1]; rfl
    · push Not at hex
      refine Or.inl ?_
      simp only [proj, List.filter_eq_nil_iff, decide_eq_true_eq]
      exact fun a ha => hex a ha

/-- **Multi-label union transformation.**  Add the union of the labels of `A` (pairwise different
homes) and drop them: plans correspond. -/
theorem multiUnion_correspondence [Fintype ι] (h : F.HomeTau home A) :
    let L : Unit → Language α := fun _ => parStep home A
    (∀ π', ((F.extend L).restrict (keepNot A)).IsPlan π' → ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend L).restrict (keepNot A)).IsPlan π' ∧
      π ∈ expand L π') :=
  parStep_correspondence h

end MultiUnion

/-! ## Compression to synchronisation points -/

section PhaseSec

variable [DecidableEq ι] {home : α → ι} {F : FTS ι α σ} {A : Set α}

/-- All words over `A`. -/
def localStar (A : Set α) : Language α := {w | Over A w}

/-- The phase macros: `none ↦ A∗`, `some c ↦ A∗ c`. -/
def phaseL (A : Set α) : Option α → Language α
  | none => localStar A
  | some c => localStar A * {[c]}

theorem synchronisable_phaseL [Fintype ι] (h : F.HomeTau home A) (o : Option α) :
    F.Synchronisable (phaseL A o) := by
  have hs : F.Synchronisable (localStar A) := synchronisable_kstar_local h
  cases o with
  | none => exact hs
  | some c => exact hs.mul (synchronisable_singleton _)

/-- Every word is the expansion of a nonempty phase word with at most one letter per label
outside `A`, plus one. -/
theorem exists_phase_word :
    ∀ π : List α, ∃ π' : List (Option α), π' ≠ [] ∧
      π ∈ expand (phaseL A) (π'.map Sum.inr) ∧ π'.length ≤ dcount A π + 1
  | [] => ⟨[none], by simp, mem_expand_cons.2 ⟨[], fun _ h => absurd h List.not_mem_nil, [],
      (Language.mem_one _).2 rfl, rfl⟩, by simp [dcount]⟩
  | a :: π => by
    obtain ⟨π', hne, hexp, hlen⟩ := exists_phase_word π
    obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.map_cons] at hexp
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_expand_cons.1 hexp
    change u ∈ phaseL A x at hu
    by_cases ha : a ∈ A
    · -- prepend `a` to the first phase
      refine ⟨x :: rest, by simp, ?_, by rw [dcount_cons_of_mem ha]; exact hlen⟩
      rw [List.map_cons]
      refine mem_expand_cons.2 ⟨a :: u, ?_, v, hv, rfl⟩
      change a :: u ∈ phaseL A x
      cases x with
      | none => exact over_cons.2 ⟨ha, hu⟩
      | some c =>
        obtain ⟨u₁, hu₁, c', hc', rfl⟩ := Language.mem_mul.1 hu
        exact Language.mem_mul.2 ⟨a :: u₁, over_cons.2 ⟨ha, hu₁⟩, c', hc', rfl⟩
    · -- a new phase ending in `a`
      refine ⟨some a :: x :: rest, by simp, ?_, ?_⟩
      · rw [List.map_cons]
        refine mem_expand_cons.2 ⟨[a], ?_, u ++ v, ?_, rfl⟩
        · exact Language.mem_mul.2 ⟨[], fun _ h => absurd h List.not_mem_nil, [a], rfl, rfl⟩
        · rw [List.map_cons]; exact mem_expand_cons.2 ⟨u, hu, v, hv, rfl⟩
      · rw [dcount_cons_of_not_mem ha]; simp only [List.length_cons] at hlen ⊢; omega

/-- **Compression to synchronisation points.**  Add the phase macros (`A∗` and `A∗ c` for every
label `c`) and drop all original labels.  Plans correspond, and every plan `π` of `F` is an
expansion of a plan of the transformed task of length at most `1 + #(labels of π outside A)`. -/
theorem phase_correspondence [Fintype ι] (h : F.HomeTau home A) :
    (∀ π', ((F.extend (phaseL A)).restrict (keepNot Set.univ)).IsPlan π' →
      ∃ π ∈ expand (phaseL A) π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extend (phaseL A)).restrict (keepNot Set.univ)).IsPlan π' ∧
      π ∈ expand (phaseL A) π' ∧ π'.length ≤ dcount A π + 1) := by
  refine ⟨fun π' hp => Sound.of_synchronisable (synchronisable_phaseL h) π' hp.of_restrict,
    fun π hπ => ?_⟩
  obtain ⟨π', -, hexp, hlen⟩ := exists_phase_word (A := A) π
  refine ⟨π'.map Sum.inr, ?_, hexp, by simpa using hlen⟩
  refine (isPlan_extend_of_mem_expand hexp hπ).restrict ?_
  intro x hx d _ hxd
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
  exact Sum.inr_ne_inl hxd

end PhaseSec

end FTS
