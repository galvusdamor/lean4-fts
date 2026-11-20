import FtsSat.Mtauun
import FtsSat.Compaction
import FtsSat.SimPrune
import FtsSat.FactorDrop
import FtsSat.Guarded

/-!
# Notions of correspondence and the classification of all transformations

A transformation of `F` (labels `α`) into `G` (labels `β`) is classified by two relations
between plans (`FtsSat.Refine`):

* **reconstruction** `G.SoundBy F R`: every plan `π'` of `G` has a plan `π` of `F` with `R π' π`;
* **completeness** `G.CompleteBy F R`: every plan `π` of `F` has a plan `π'` of `G` with `R π' π`.

Both are monotone in `R` (`SoundBy.mono`, `CompleteBy.mono`) and compose along relational
composition (`SoundBy.trans`, `CompleteBy.trans`); any pair of them gives equivalence of
solvability (`solvable_iff`).  The relations used, from strongest to weakest:

* `Eq` -- identical plans;
* renaming `π' = π.map r`, deletion `π' = π.filter (· ∉ D)` -- plans only get shorter;
* expansion `π ∈ expand L π'` (macro labels) and `LangRef ρ` (each label replaced by a word of a
  language);
* `EmRef F j` -- each label replaced by a word that emulates it outside factor `j`, plus
  prefix/suffix words that emulate `ε` there: the reconstruction needs a search in factor `j`;
* `fun _ _ => True` -- solvability only.

`Eq ≤ EmRef F j` (`emRef_of_eq`) and `Eq ≤ LangRef (fun a => {[a]})` (`langRef_singleton_of_eq`)
make "identical plans" the strongest notion; every relation implies `True`.

The second part proves, for every transformation of the paper's catalogue, which relation it
satisfies in each direction (theorems `cls_*`).
-/

namespace FTS

universe u v w

section General

variable {ι₁ ι₂ ι₃ : Type*} {α₁ α₂ α₃ : Type*} {σ₁ : ι₁ → Type*} {σ₂ : ι₂ → Type*}
  {σ₃ : ι₃ → Type*}
  {H : FTS ι₃ α₃ σ₃} {G : FTS ι₂ α₂ σ₂} {F : FTS ι₁ α₁ σ₁}

/-- Relational composition. -/
def RComp (R₁ : List α₃ → List α₂ → Prop) (R₂ : List α₂ → List α₁ → Prop) :
    List α₃ → List α₁ → Prop :=
  fun π'' π => ∃ π', R₁ π'' π' ∧ R₂ π' π

theorem SoundBy.mono {R R' : List α₂ → List α₁ → Prop} (h : G.SoundBy F R)
    (hR : ∀ π' π, R π' π → R' π' π) : G.SoundBy F R' :=
  fun π' hπ' => let ⟨π, hr, hp⟩ := h π' hπ'; ⟨π, hR _ _ hr, hp⟩

theorem CompleteBy.mono {R R' : List α₂ → List α₁ → Prop} (h : G.CompleteBy F R)
    (hR : ∀ π' π, R π' π → R' π' π) : G.CompleteBy F R' :=
  fun π hπ => let ⟨π', hp, hr⟩ := h π hπ; ⟨π', hp, hR _ _ hr⟩

/-- Reconstructions compose: first reconstruct a plan of `G`, then one of `F`. -/
theorem SoundBy.trans {R₁ : List α₃ → List α₂ → Prop} {R₂ : List α₂ → List α₁ → Prop}
    (h₁ : H.SoundBy G R₁) (h₂ : G.SoundBy F R₂) : H.SoundBy F (RComp R₁ R₂) :=
  fun π'' hπ'' =>
    let ⟨π', r₁, hp'⟩ := h₁ π'' hπ''
    let ⟨π, r₂, hp⟩ := h₂ π' hp'
    ⟨π, ⟨π', r₁, r₂⟩, hp⟩

theorem CompleteBy.trans {R₁ : List α₃ → List α₂ → Prop} {R₂ : List α₂ → List α₁ → Prop}
    (h₁ : H.CompleteBy G R₁) (h₂ : G.CompleteBy F R₂) : H.CompleteBy F (RComp R₁ R₂) :=
  fun π hπ =>
    let ⟨π', hp', r₂⟩ := h₂ π hπ
    let ⟨π'', hp'', r₁⟩ := h₁ π' hp'
    ⟨π'', hp'', ⟨π', r₁, r₂⟩⟩

/-- Any reconstruction together with any completeness statement preserves solvability. -/
theorem solvable_iff {R R' : List α₂ → List α₁ → Prop} (hs : G.SoundBy F R)
    (hc : G.CompleteBy F R') : (∃ π', G.IsPlan π') ↔ ∃ π, F.IsPlan π :=
  ⟨fun ⟨_, h⟩ => hs.solvable h, fun ⟨_, h⟩ => hc.solvable h⟩

/-- Solvability preservation is exactly reconstruction and completeness along `True`. -/
theorem soundBy_top_iff : G.SoundBy F (fun _ _ => True) ↔ ((∃ π', G.IsPlan π') → ∃ π, F.IsPlan π) :=
  ⟨fun h ⟨_, hp⟩ => h.solvable hp, fun h π' hp =>
    let ⟨π, hπ⟩ := h ⟨π', hp⟩; ⟨π, trivial, hπ⟩⟩

theorem completeBy_top_iff :
    G.CompleteBy F (fun _ _ => True) ↔ ((∃ π, F.IsPlan π) → ∃ π', G.IsPlan π') :=
  ⟨fun h ⟨_, hp⟩ => h.solvable hp, fun h π hp =>
    let ⟨π', hπ'⟩ := h ⟨π, hp⟩; ⟨π', hπ', trivial⟩⟩

end General

theorem flatten_map_singleton {α : Type*} (π : List α) : (π.map fun a => [a]).flatten = π := by
  induction π with
  | nil => rfl
  | cons a π ih => simp [ih]

section SameLabels

variable {ι₁ ι₂ : Type*} {α : Type*} {σ₁ : ι₁ → Type*} {σ₂ : ι₂ → Type*}
  {G : FTS ι₂ α σ₂} {F : FTS ι₁ α σ₁}

/-- Reconstruction along `Eq` is inclusion of plan sets. -/
theorem soundBy_eq_iff : G.SoundBy F Eq ↔ ∀ π, G.IsPlan π → F.IsPlan π :=
  ⟨fun h π hπ => let ⟨_, e, hp⟩ := h π hπ; e ▸ hp, fun h π hπ => ⟨π, rfl, h π hπ⟩⟩

theorem completeBy_eq_iff : G.CompleteBy F Eq ↔ ∀ π, F.IsPlan π → G.IsPlan π :=
  ⟨fun h π hπ => let ⟨_, hp, e⟩ := h π hπ; e ▸ hp, fun h π hπ => ⟨π, h π hπ, rfl⟩⟩

/-- Identical plans are the strongest notion: `Eq` is a refinement by singletons. -/
theorem langRef_singleton_of_eq {π' π : List α} (h : π' = π) :
    LangRef (fun a : α => ({[a]} : Set (List α))) π' π := by
  subst h
  refine ⟨π'.map fun a => [a], ?_, ?_⟩
  · induction π' with
    | nil => exact List.Forall₂.nil
    | cons a π ih => exact List.Forall₂.cons rfl ih
  · exact (flatten_map_singleton π').symm

end SameLabels

section EmRefOrder

variable {ι : Type u} {α : Type w} {σ : ι → Type v} {F : FTS ι α σ} {j : ι}

/-- `Eq` implies refinement by emulation. -/
theorem emRef_of_eq {π' π : List α} (h : π' = π) : F.EmRef j π' π := by
  subst h
  refine ⟨[], π'.map fun a => [a], [], emul_refl [], ?_, emul_refl [], by simp [flatten_map_singleton]⟩
  induction π' with
  | nil => exact List.Forall₂.nil
  | cons a π ih => exact List.Forall₂.cons (emul_refl [a]) ih

/-- Deletion of padding labels is undone by an `EmRef` reconstruction in the other direction:
if `π' = π.filter (· ∉ D)` with `D` local to `j`, then `π` refines `π'` along `EmRef`. -/
theorem emRef_filter {D : Set α} [DecidablePred (· ∈ D)]
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) (π : List α) :
    F.EmRef j (π.filter fun a => decide (a ∉ D)) π := by
  have hpad : ∀ u, Over D u → F.Emul j u [] := fun u hu =>
    emul_nil_of_weakTau fun a ha i hi => isWeakTau_of_isTau (hD a (hu a ha) i hi)
  -- group every kept label with the `D`-labels that precede it; the tail is the suffix
  have key : ∀ (π u : List α), Over D u → ∃ ws w₁, List.Forall₂ (fun w a => F.Emul j w [a]) ws
      (π.filter fun a => decide (a ∉ D)) ∧ Over D w₁ ∧ u ++ π = ws.flatten ++ w₁ := by
    intro π
    induction π with
    | nil => intro u hu; exact ⟨[], u, List.Forall₂.nil, hu, by simp⟩
    | cons a π ih =>
      intro u hu
      by_cases ha : a ∈ D
      · rw [List.filter_cons_of_neg (by simpa using ha)]
        obtain ⟨ws, w₁, h1, h2, h3⟩ := ih (u ++ [a]) (over_append.2 ⟨hu, by simp [Over, ha]⟩)
        exact ⟨ws, w₁, h1, h2, by simpa using h3⟩
      · rw [List.filter_cons_of_pos (by simpa using ha)]
        obtain ⟨ws, w₁, h1, h2, h3⟩ := ih [] (by simp [Over])
        refine ⟨(u ++ [a]) :: ws, w₁, List.Forall₂.cons ?_ h1, h2, by rw [List.nil_append] at h3; simp [h3]⟩
        simpa using (hpad u hu).append (emul_refl [a])
  obtain ⟨ws, w₁, h1, h2, h3⟩ := key π [] (by simp [Over])
  exact ⟨[], ws, w₁, emul_refl [], h1, hpad w₁ h2, by simpa using h3⟩

end EmRefOrder

/-! ## Classification of the catalogue -/

section Identical

variable {ι : Type*} {κ : Type*} {α : Type*} {σ : ι → Type*} {F : FTS ι α σ}

/-- Merging factors: identical plans. -/
theorem cls_merge (g : ι → κ) : (F.merge g).SoundBy F Eq ∧ (F.merge g).CompleteBy F Eq :=
  ⟨soundBy_eq_iff.2 fun _ h => isPlan_merge_iff.1 h,
   completeBy_eq_iff.2 fun _ h => isPlan_merge_iff.2 h⟩

/-- Pruning transitions dominated modulo a goal-respecting simulation: identical plans. -/
theorem cls_prune {le : ∀ i, σ i → σ i → Prop} {Keep : ∀ i, σ i → α → σ i → Prop}
    (hsim : F.IsSim Set.univ le)
    (hcov : ∀ a i (s t : σ i), F.T i s a t → ∃ t', F.T i s a t' ∧ Keep i s a t' ∧ le i t t') :
    (F.prune Keep).SoundBy F Eq ∧ (F.prune Keep).CompleteBy F Eq :=
  ⟨soundBy_eq_iff.2 fun _ h => (prune_transitions_isPlan_iff hsim hcov).1 h,
   completeBy_eq_iff.2 fun _ h => (prune_transitions_isPlan_iff hsim hcov).2 h⟩

/-- Label dominance modulo simulation: plans of the pruned task are plans (`Eq`), and plans map
by renaming dominated labels. -/
theorem cls_dominance {le : ∀ i, σ i → σ i → Prop} {Keep : ∀ i, σ i → α → σ i → Prop}
    (hsim : F.IsSim Set.univ le) (dom : α → α)
    (hcov : ∀ a i (s t : σ i), F.T i s a t →
      ∃ t', F.T i s (dom a) t' ∧ Keep i s (dom a) t' ∧ le i t t')
    (hcov_self : ∀ a i (s t : σ i), F.T i s a t → Keep i s a t → dom a = a) :
    (F.prune Keep).SoundBy F Eq ∧ (F.prune Keep).CompleteBy F (fun π' π => π' = π.map dom) :=
  ⟨soundBy_eq_iff.2 fun _ h => subFTS_prune.isPlan h,
   fun π h => ⟨π.map dom, prune_dominance_correspondence hsim dom hcov hcov_self h, rfl⟩⟩

end Identical

section IdenticalU

variable {ι : Type u} {α : Type w} {σ : ι → Type v} {F : FTS ι α σ}

/-- Trimming dead states: identical plans. -/
theorem cls_trim : F.trimAll.SoundBy F Eq ∧ F.trimAll.CompleteBy F Eq :=
  ⟨soundBy_eq_iff.2 fun _ h => (trimAll_isPlan_iff F).1 h,
   completeBy_eq_iff.2 fun _ h => (trimAll_isPlan_iff F).2 h⟩

/-- Deleting labels that are blocked in some factor: identical plans. -/
theorem cls_killLabels {K : Set α} (hK : ∀ a ∈ K, ∃ i, ∀ s t, ¬ F.T i s a t) :
    (F.killLabels K).SoundBy F Eq ∧ (F.killLabels K).CompleteBy F Eq :=
  ⟨soundBy_eq_iff.2 fun _ h => (killLabels_isPlan_iff hK).1 h,
   completeBy_eq_iff.2 fun _ h => (killLabels_isPlan_iff hK).2 h⟩

end IdenticalU

section DropFactor

variable {ι : Type*} {α : Type*} {σ : ι → Type*} {F : FTS ι α σ} {j : ι}

/-- Dropping a factor: always a relaxation (`Eq` completeness); identical plans if the factor
is a homomorphic image of the others on an invariant. -/
theorem cls_dropFactor :
    (F.dropFactor j).CompleteBy F Eq :=
  completeBy_eq_iff.2 fun _ h => isPlan_dropFactor h

theorem cls_dropFactor_exact [DecidableEq ι] (Inv : (∀ i : {i // i ≠ j}, σ i.1) → Prop)
    (h : (∀ i : {i // i ≠ j}, σ i.1) → σ j)
    (hinit : ∀ x, (∀ i, x i ∈ (F.factor i.1).start) → Inv x ∧ h x ∈ (F.factor j).start)
    (hstep : ∀ a x y, Inv x → (∀ i, F.T i.1 (x i) a (y i)) → Inv y ∧ F.T j (h x) a (h y))
    (hgoal : ∀ x, Inv x → (∀ i, x i ∈ (F.factor i.1).accept) → h x ∈ (F.factor j).accept) :
    (F.dropFactor j).SoundBy F Eq ∧ (F.dropFactor j).CompleteBy F Eq :=
  ⟨soundBy_eq_iff.2 fun _ hp => (dropFactor_isPlan_iff Inv h hinit hstep hgoal).1 hp,
   cls_dropFactor⟩

end DropFactor

section Macros

variable {ι : Type*} {α : Type*} {β : Type*} {σ : ι → Type*} {F : FTS ι α σ}
  {L : β → Language α}

/-- Expansion of macro labels. -/
def ExpRel (L : β → Language α) (π' : List (α ⊕ β)) (π : List α) : Prop := π ∈ expand L π'

/-- Soundness of a macro transformation *is* reconstruction along expansion. -/
theorem sound_iff_soundBy : F.Sound L ↔ (F.extend L).SoundBy F (ExpRel L) := Iff.rfl

/-- Adding macros is always complete along expansion. -/
theorem cls_extend_complete : (F.extend L).CompleteBy F (ExpRel L) :=
  fun π hπ => ⟨π.map Sum.inl, isPlan_extend_of_mem_expand (mem_expand_map_inl π) hπ,
    mem_expand_map_inl π⟩

/-- Synchronisable macros: plans correspond via expansion in both directions. -/
theorem cls_extend (hL : ∀ b, F.Synchronisable (L b)) :
    (F.extend L).SoundBy F (ExpRel L) ∧ (F.extend L).CompleteBy F (ExpRel L) :=
  ⟨Sound.of_synchronisable hL, cls_extend_complete⟩

/-- Transform, then drop the covered labels: correspondence via expansion. -/
theorem cls_extend_drop (hL : ∀ b, F.Synchronisable (L b)) (D : Set α)
    (hD : ∀ d ∈ D, ∃ b, [d] ∈ L b) :
    ((F.extend L).restrict (keepNot D)).SoundBy F (ExpRel L) ∧
      ((F.extend L).restrict (keepNot D)).CompleteBy F (ExpRel L) :=
  let h := extend_drop_correspondence hL D hD
  ⟨fun π' hπ' => let ⟨π, hm, hp⟩ := h.1 π' hπ'; ⟨π, hm, hp⟩,
   fun π hπ => let ⟨π', hp, hm⟩ := h.2 π hπ; ⟨π', hp, hm⟩⟩

end Macros

section Restrict

variable {ι : Type u} {α : Type w} {σ : ι → Type v} {F : FTS ι α σ}

/-- Dropping labels: plans of the restricted task are plans (`Eq`); padded dominance gives
completeness for solvability only. -/
theorem cls_restrict_sound (K : Set α) : (F.restrict K).SoundBy F Eq :=
  soundBy_eq_iff.2 fun _ h => h.of_restrict

theorem cls_paddedDominance (K : Set α) (home : α → ι) (p q : α → List α) (dom : α → α)
    (hK : ∀ d ∉ K, dom d ∈ K ∧ Over K (p d) ∧ Over K (q d))
    (hloc : ∀ d ∉ K, ∀ a ∈ p d ++ q d, ∀ i, i ≠ home d → F.IsTau i a)
    (hhome : ∀ d ∉ K, ∀ s t, F.T (home d) s d t →
      F.Reach (home d) s (p d ++ dom d :: q d) t)
    (hother : ∀ d ∉ K, ∀ i, i ≠ home d → ∀ s t, F.T i s d t → F.T i s (dom d) t) :
    (F.restrict K).SoundBy F Eq ∧ (F.restrict K).CompleteBy F (fun _ _ => True) :=
  ⟨cls_restrict_sound K, completeBy_top_iff.2 fun h =>
    (padded_dominance_exists_iff K home p q dom hK hloc hhome hother).2 h⟩

end Restrict

section Forced

variable {ι : Type*} {α : Type*} {σ : ι → Type*} {F : FTS ι α σ} [DecidableEq α]
  {Inv P : (∀ i, σ i) → Prop} {k l : α}

/-- Forced contraction: reconstruction by expansion; every plan `π` has a plan `π'` of the
contracted task that expands to a *permutation* of `π`, and `|π'| = |π| - #k(π)`. -/
theorem cls_forced (h : F.Forced Inv P k l) (hkl : k ≠ l) :
    ((F.extend (pairL k l)).restrict (keepNot {k})).SoundBy F (ExpRel (pairL k l)) ∧
    ((F.extend (pairL k l)).restrict (keepNot {k})).CompleteBy F
      (fun π' π => (∃ π₀, π₀.Perm π ∧ π₀ ∈ expand (pairL k l) π') ∧
        π'.length + π.count k = π.length) := by
  refine ⟨fun π' hπ' => (forced_contraction_correspondence h hkl).1 π' hπ', fun π hπ => ?_⟩
  obtain ⟨π₀, hperm, hK, h₀⟩ := h.exists_plan hkl hπ
  refine ⟨contract k l π₀, (isPlan_extend_of_mem_expand (mem_expand_contract k l π₀) h₀).restrict
    (over_contract k l π₀ hK), ⟨π₀, hperm, mem_expand_contract k l π₀⟩, ?_⟩
  rw [← hperm.count_eq, ← hperm.length_eq]
  exact length_contract k l hkl π₀ hK

end Forced

section Selective

variable {ι : Type*} {α : Type*} {σ : ι → Type*} {F : FTS ι α σ} [Fintype ι]

/-- Selective τ-baking with goal relaxation: plans expand, followed by local words of every
factor, to plans; completeness only for solvability. -/
theorem cls_selective :
    (selTask F).SoundBy F (fun π' π => ∃ π₀ ∈ expand (selL F) π', ∃ u : ι → List α,
      (∀ i, u i ∈ F.localWords i) ∧ π = π₀ ++ (Finset.univ.toList.map u).flatten) ∧
    (selTask F).CompleteBy F (fun _ _ => True) := by
  obtain ⟨h1, h2⟩ := selective_bake_correspondence (F := F)
  refine ⟨fun π' hπ' => ?_, completeBy_top_iff.2 fun ⟨π, hπ⟩ => h2 π hπ⟩
  obtain ⟨π₀, hm, u, hu, hp⟩ := h1 π' hπ'
  exact ⟨_, ⟨π₀, hm, u, hu, rfl⟩, hp⟩

end Selective

section Replace

variable {ι : Type u} {α : Type w} {σ : ι → Type v} {F : FTS ι α σ} {j : ι}

/-- Local SCC collapse (quotient by padding-connected classes): reconstruction along `EmRef`,
identical-plan completeness, and deletion of labels that stay inside classes. -/
theorem cls_quotient (P : σ j → Prop) {τ : Type v} (h : σ j → τ)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hconn : ∀ s s', P s → P s' → h s = h s' → ∃ w, F.Emul j w [] ∧ F.Reach j s w s') :
    (F.replace j (F.imageNFA j P h)).SoundBy F (F.EmRef j) ∧
      (F.replace j (F.imageNFA j P h)).CompleteBy F Eq :=
  ⟨quotient_soundBy P h hP₀ hP hconn, fun π hπ => ⟨π, by
    simpa using replace_complete (N := F.imageNFA j P h) P h id hP₀ hP
      (fun s hs => ⟨s, hs, rfl⟩) (fun s a t hs hT => ⟨s, t, hs, rfl, rfl, hT⟩)
      (fun s hs hacc => ⟨s, hs, hacc, rfl⟩) (fun _ _ _ _ _ hT => hT) hπ, rfl⟩⟩

/-- Free-factor elimination: reconstruction along `EmRef`; completeness with deletion of the
labels that only loop outside `j`. -/
theorem cls_free (P : σ j → Prop) (A : Set α)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hne : ((F.factor j).start).Nonempty)
    (henable : ∀ s a, P s → a ∈ A → ∃ w t, F.Emul j w [a] ∧ F.Reach j s w t)
    (hfin : ∀ s, P s → ∃ w t, F.Emul j w [] ∧ F.Reach j s w t ∧ t ∈ (F.factor j).accept)
    (hA : ∀ s a t, P s → F.T j s a t → a ∈ A)
    (D : Set α) [DecidablePred (· ∈ D)]
    (hDo : ∀ d ∈ D, ∀ i, i ≠ j → ∀ s t : σ i, F.T i s d t → t = s) :
    (F.replace j (freeNFA A)).SoundBy F (F.EmRef j) ∧
      (F.replace j (freeNFA A)).CompleteBy F (fun π' π => π' = π.filter fun a => decide (a ∉ D)) :=
  ⟨free_soundBy P A hP₀ hP hne henable hfin,
   fun _ hπ => ⟨_, free_filter P A hP₀ hP hA D hDo hπ, rfl⟩⟩

/-- Initial/goal closure: reconstruction along `EmRef`, identical-plan completeness. -/
theorem cls_close :
    (F.replace j (F.closeNFA j)).SoundBy F (F.EmRef j) ∧
      (F.replace j (F.closeNFA j)).CompleteBy F Eq :=
  ⟨close_soundBy, fun π hπ => ⟨π, by
    simpa using replace_complete (N := F.closeNFA j) (fun _ => True) id id (fun _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun s hs => ⟨s, hs, [], emul_refl [], reach_nil.2 rfl⟩)
      (fun _ _ _ _ hT => hT) (fun s _ hacc => ⟨[], s, emul_refl [], reach_nil.2 rfl, hacc⟩)
      (fun _ _ _ _ _ hT => hT) hπ, rfl⟩⟩

/-- In-place baking: reconstruction along `EmRef`; completeness with deletion of `D`. -/
theorem cls_bake {D : Set α} [DecidablePred (· ∈ D)] (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) :
    (F.replace j (F.bakeNFA j D)).SoundBy F (F.EmRef j) ∧
      (F.replace j (F.bakeNFA j D)).CompleteBy F
        (fun π' π => π' = π.filter fun a => decide (a ∉ D)) :=
  ⟨bake_soundBy hD, fun _ hπ => ⟨_, bake_filter hD hπ, rfl⟩⟩

/-- Collapse: reconstruction along `EmRef`; completeness with deletion of the padding labels. -/
theorem cls_collapse (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α)
    [DecidablePred (· ∈ D)] (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hT : F.CollapseTest j P h D) :
    (F.replace j (F.collapseNFA j P h D)).SoundBy F (F.EmRef j) ∧
      (F.replace j (F.collapseNFA j P h D)).CompleteBy F
        (fun π' π => π' = π.filter fun a => decide (a ∉ D)) :=
  ⟨collapse_soundBy P h D hD hP₀ hP hT, fun _ hπ => ⟨_, collapse_filter P h D hD hP₀ hP hπ, rfl⟩⟩

/-- ∃-label merging (exact label reduction in place): reconstruction along `EmRef` (choose a
preimage label per step), completeness by renaming. -/
theorem cls_relabel (r : α → α)
    (hr : ∀ i, i ≠ j → ∀ (s : σ i) b t, F.T i s b t ↔ F.T i s (r b) t) :
    (F.replace j (F.relabelNFA j r)).SoundBy F (F.EmRef j) ∧
      (F.replace j (F.relabelNFA j r)).CompleteBy F (fun π' π => π' = π.map r) :=
  ⟨relabel_soundBy r hr, fun π hπ => ⟨π.map r, replace_complete (N := F.relabelNFA j r)
    (fun _ => True) id r (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ hs => hs)
    (fun _ a _ _ hT => ⟨a, rfl, hT⟩) (fun _ _ hacc => hacc)
    (fun i hi s a t hT => (hr i hi s a t).1 hT) hπ, rfl⟩⟩

/-- Padded transition pruning: reconstruction along `EmRef`; completeness for solvability. -/
theorem cls_padPrune (Keep : σ j → α → σ j → Prop) (D : Set α)
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hKeepD : ∀ s d t, d ∈ D → F.T j s d t → Keep s d t)
    (hcov : ∀ s a t, F.T j s a t →
      ∃ t', F.T j s a t' ∧ Keep s a t' ∧ ∃ u, Over D u ∧ F.Reach j t' u t) :
    (F.replace j (F.pruneNFA j Keep)).SoundBy F (F.EmRef j) ∧
      (F.replace j (F.pruneNFA j Keep)).CompleteBy F (fun _ _ => True) :=
  ⟨padPrune_soundBy Keep, completeBy_top_iff.2 fun h =>
    (padPrune_exists_iff Keep D hD hKeepD hcov).2 h⟩

/-- Weak-bisimulation shrinking: reconstruction along `EmRef`, identical-plan completeness. -/
theorem cls_weakBisim (P : σ j → Prop) {τ : Type v} (h : σ j → τ) (D : Set α)
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d)
    (hP₀ : ∀ s ∈ (F.factor j).start, P s) (hP : ∀ s a t, P s → F.T j s a t → P t)
    (hT : F.WeakBisimTest j P h D) :
    (F.replace j (F.imageNFA j P h)).SoundBy F (F.EmRef j) ∧
      (F.replace j (F.imageNFA j P h)).CompleteBy F Eq :=
  ⟨weakBisim_soundBy P h D hD hP₀ hP hT, fun π hπ => ⟨π, by
    simpa using replace_complete (N := F.imageNFA j P h) P h id hP₀ hP
      (fun s hs => ⟨s, hs, rfl⟩) (fun s a t hs hT => ⟨s, t, hs, rfl, rfl, hT⟩)
      (fun s hs hacc => ⟨s, hs, hacc, rfl⟩) (fun _ _ _ _ _ hT => hT) hπ, rfl⟩⟩

/-- Goal-transition pruning: reconstruction along `EmRef`; completeness for solvability. -/
theorem cls_goalStop (N : NFA α (σ j))
    (hall : ∀ i, i ≠ j → ∀ s, s ∈ (F.factor i).accept)
    (hstart : N.start = (F.factor j).start) (hacc : N.accept = (F.factor j).accept)
    (hsub : ∀ s a t, t ∈ N.step s a → F.T j s a t)
    (hkeep : ∀ s a t, s ∉ (F.factor j).accept → F.T j s a t → t ∈ N.step s a) :
    (F.replace j N).SoundBy F (F.EmRef j) ∧ (F.replace j N).CompleteBy F (fun _ _ => True) :=
  ⟨goalStop_soundBy N hstart hacc hsub, completeBy_top_iff.2 fun h =>
    (goalStop_exists_iff N hall hstart hacc hsub hkeep).2 h⟩

/-- τ-baking of one factor (as in FD): reconstruction along `EmRef`; completeness with deletion. -/
theorem cls_tauBake {D : Set α} [DecidablePred (· ∈ D)] (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) :
    (F.replace j (tauBakeN (F.factor j) D)).SoundBy F (F.EmRef j) ∧
      (F.replace j (tauBakeN (F.factor j) D)).CompleteBy F
        (fun π' π => π' = π.filter fun a => decide (a ∉ D)) :=
  ⟨tauBake_soundBy hD, fun _ hπ => ⟨_, tauBake_filter hD hπ, rfl⟩⟩

end Replace

section Union

variable {ι : Type u} {α : Type w} {σ : ι → Type v} {β : Type*} {F : FTS ι α σ}

/-- Label union: reconstruction replacing each new label by a sublist of its members;
completeness by renaming every label to its union label. -/
theorem cls_union (M : β → List α) (mv : α → ι) (r : α → β) (hr : ∀ a, a ∈ M (r a))
    (hok : ∀ b, (∃ a, M b = [a]) ∨ F.UnionOk (M b) mv) :
    (F.unionFTS M).SoundBy F (LangRef fun b => {w | w.Sublist (M b)}) ∧
      (F.unionFTS M).CompleteBy F (fun π' π => π' = π.map r) := by
  refine ⟨union_soundBy M mv hok, fun π hπ => ⟨π.map r, ?_, rfl⟩⟩
  obtain ⟨s, t, hs, ht, hrr⟩ := isPlan_iff_reach.1 hπ
  have key : ∀ i (w : List α) (s t : σ i), F.Reach i s w t →
      (F.unionFTS M).Reach i s (w.map r) t := by
    intro i w
    induction w with
    | nil => intro s t h; exact h
    | cons a w ih =>
      intro s t h
      obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
      exact reach_cons.2 ⟨m, ⟨a, hr a, hm⟩, ih m t hmt⟩
  exact isPlan_iff_reach.2 ⟨s, t, hs, ht, fun i => key i π _ _ (hrr i)⟩

end Union

section BakeAll

variable {ι : Type u} {α : Type w} {σ : ι → Type v} {F : FTS ι α σ}

/-- τ-baking of all factors at once: solvability in both directions (it is the composition of
single-factor bakes, `cls_tauBake`, with a different factor each time). -/
theorem cls_bakeAll [DecidableEq ι] (D : ι → Set α)
    (hD : ∀ j, ∀ d ∈ D j, ∀ i, i ≠ j → F.IsTau i d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (S : Finset ι) :
    (F.bakeAll D S).SoundBy F (fun _ _ => True) ∧ (F.bakeAll D S).CompleteBy F (fun _ _ => True) :=
  ⟨soundBy_top_iff.2 fun h => (bakeAll_exists_iff D hD hdisj S).1 h,
   completeBy_top_iff.2 fun h => (bakeAll_exists_iff D hD hdisj S).2 h⟩

end BakeAll

section Extract

variable {ι : Type u} {α : Type w} {σ : ι → Type v} {F : FTS ι α σ} {j : ι}

/-- **Extraction is a search in factor `j`.**  Let `π'` be a plan of `F.replace j N` and `π` any
word of the shape `EmRef F j π' π`.  If factor `j` alone accepts `π` (from one of its initial
states to one of its goal states), then `π` is a plan of `F`: the other factors follow by
emulation.  So any search in factor `j` over words of this shape yields a plan. -/
theorem emRef_extract {τ : Type v} {N : NFA α τ} {π' π : List α}
    (hπ' : (F.replace j N).IsPlan π') (hR : F.EmRef j π' π)
    (hj : ∃ s ∈ (F.factor j).start, ∃ t ∈ (F.factor j).accept, F.Reach j s π t) :
    F.IsPlan π := by
  classical
  obtain ⟨w₀, ws, w₁, h₀, hws, h₁, rfl⟩ := hR
  have he : F.Emul j (w₀ ++ ws.flatten ++ w₁) π' := by
    simpa using (h₀.append (Emul.flatten hws)).append h₁
  obtain ⟨S, T, hS, hT, hr⟩ := isPlan_iff_reach.1 hπ'
  obtain ⟨s, hs, t, ht, hrj⟩ := hj
  refine isPlan_iff_reach.2 ⟨extendState (someState S) s,
    extendState (someState T) t, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · by_cases h : i = j
    · subst h; rw [extendState_self]; exact hs
    · rw [extendState_ne _ _ h]; exact hS (some ⟨i, h⟩)
  · by_cases h : i = j
    · subst h; rw [extendState_self]; exact ht
    · rw [extendState_ne _ _ h]; exact hT (some ⟨i, h⟩)
  · by_cases h : i = j
    · subst h; rw [extendState_self, extendState_self]; exact hrj
    · rw [extendState_ne _ _ h, extendState_ne _ _ h]; exact he i h _ _ (hr (some ⟨i, h⟩))

/-- A padded label `u a v` (`u`, `v` over labels local to `j`) emulates `a` outside `j`. -/
theorem emul_padded {D : Set α} (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) {u v : List α}
    (hu : Over D u) (hv : Over D v) (a : α) : F.Emul j (u ++ [a] ++ v) [a] := by
  have hnil : ∀ x, Over D x → F.Emul j x [] := fun x hx =>
    emul_nil_of_weakTau fun b hb i hi => isWeakTau_of_isTau (hD b (hx b hb) i hi)
  simpa using ((hnil u hu).append (emul_refl [a])).append (hnil v hv)

/-- **Search language `D∗ a D∗`.**  For labels `D` local to `j`: any word
`w₀ (u₁ a₁ v₁) ⋯ (uₙ aₙ vₙ) w_g` with `w₀, w_g, uₖ, vₖ ∈ D∗`, where `a₁ ⋯ aₙ` is a plan of
`F.replace j N`, that factor `j` accepts is a plan of `F`. -/
theorem extract_padded {τ : Type v} {N : NFA α τ} {D : Set α}
    (hD : ∀ d ∈ D, ∀ i, i ≠ j → F.IsTau i d) {π' : List α} (hπ' : (F.replace j N).IsPlan π')
    {w₀ w₁ : List α} {ws : List (List α)} (h₀ : Over D w₀) (h₁ : Over D w₁)
    (hws : List.Forall₂ (fun w a => ∃ u v, Over D u ∧ Over D v ∧ w = u ++ [a] ++ v) ws π')
    (hj : ∃ s ∈ (F.factor j).start, ∃ t ∈ (F.factor j).accept,
      F.Reach j s (w₀ ++ ws.flatten ++ w₁) t) :
    F.IsPlan (w₀ ++ ws.flatten ++ w₁) := by
  have hnil : ∀ x, Over D x → F.Emul j x [] := fun x hx =>
    emul_nil_of_weakTau fun b hb i hi => isWeakTau_of_isTau (hD b (hx b hb) i hi)
  refine emRef_extract hπ' ⟨w₀, ws, w₁, hnil w₀ h₀, hws.imp fun w a hw => ?_, hnil w₁ h₁, rfl⟩ hj
  obtain ⟨u, v, hu, hv, e⟩ := hw
  rw [e]; exact emul_padded hD hu hv a

end Extract

section GroupCollapse

variable {ι : Type u} {κ : Type u} {α : Type w} {σ : ι → Type v} {F : FTS ι α σ}
  {g : ι → κ} {k : κ}

/-- **Group collapse** = merging (`cls_merge`) followed by collapse of the merged factor
(`cls_collapse`), composed with `SoundBy.trans` / `CompleteBy.trans`: reconstruction by
emulation outside the group, completeness by deletion of `D`. -/
theorem cls_groupCollapse (P : (∀ i : {i // g i = k}, σ i.1) → Prop)
    {τ : Type (max u v)} (h : (∀ i : {i // g i = k}, σ i.1) → τ) (D : Set α)
    [DecidablePred (· ∈ D)] (hD : ∀ d ∈ D, ∀ i, g i ≠ k → F.IsTau i d)
    (hP₀ : ∀ S ∈ ((F.merge g).factor k).start, P S)
    (hP : ∀ S a T, P S → (F.merge g).T k S a T → P T)
    (hT : (F.merge g).CollapseTest k P h D) :
    ((F.merge g).replace k ((F.merge g).collapseNFA k P h D)).SoundBy F ((F.merge g).EmRef k) ∧
      ((F.merge g).replace k ((F.merge g).collapseNFA k P h D)).CompleteBy F
        (fun π' π => π' = π.filter fun a => decide (a ∉ D)) := by
  have c := cls_collapse (F := F.merge g) (j := k) P h D
    (fun d hd k' hk' => isTau_merge fun i hi => hD d hd i (by rw [hi]; exact hk')) hP₀ hP hT
  exact ⟨(c.1.trans (cls_merge g).1).mono fun _ _ ⟨_, r, e⟩ => e ▸ r,
    (c.2.trans (cls_merge g).2).mono fun _ _ ⟨_, r, e⟩ => e ▸ r⟩

end GroupCollapse

end FTS
