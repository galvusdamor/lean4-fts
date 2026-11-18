/-
# Answers to the open questions

* **Dropping modulo simulation** (`exists_plan_over_of_sim`, `droppable_of_sim`): a label `d`
  may be dropped if, in every factor, each `d`-transition is matched by a word of kept labels
  up to a goal-respecting simulation preorder for the kept labels (Torralba-style label
  dominance).  Equality is the special case of `droppableAt_of_dominated_word`.
* **Guarded union with alternatives** (`syncE_guardedUnionAlt`, `guardedUnionAlt_correspondence`):
  several members may share a home; at most one member per home fires.
* **Horizon bound from rank functions / SCCs** (`dcount_le_sum_rank`, `phase_horizon`,
  `rank_reach_card`): if every synchronising label strictly decreases a rank in some factor
  (e.g. it never stays inside an SCC there), the compressed task has a plan of length at most
  `1 + Σⱼ rⱼ(init)` whenever the task is solvable -- a completeness threshold.
* **Periodic closures** (`syncE_periodic`, `not_synchronisable_lplus_flip2`): `l⁺` with guard
  pairs whose length sets are eventually arithmetic progressions with pairwise coprime periods
  is sound (Chinese remainder theorem); equal periods break it.
-/
import FtsSat.Guarded
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace FTS

open NFA
open scoped Computability

variable {ι : Type*} {α : Type*} {β : Type*} {σ : ι → Type*}

/-! ## Dropping modulo simulation -/

section Simulation

variable {F : FTS ι α σ} {K : Set α}

/-- A family of preorders `le i` on the factor states that is a simulation for the kept labels
`K` and respects goals. -/
structure IsSim (F : FTS ι α σ) (K : Set α) (le : ∀ i, σ i → σ i → Prop) : Prop where
  refl : ∀ i s, le i s s
  trans : ∀ i s t u, le i s t → le i t u → le i s u
  sim : ∀ a ∈ K, ∀ i s s' t, le i s s' → F.T i s a t → ∃ t', F.T i s' a t' ∧ le i t t'
  goal : ∀ i s s', le i s s' → s ∈ (F.factor i).accept → s' ∈ (F.factor i).accept

variable {le : ∀ i, σ i → σ i → Prop}

theorem IsSim.reach (h : F.IsSim K le) {i : ι} {u : List α} (hu : Over K u) :
    ∀ {s s' t : σ i}, le i s s' → F.Reach i s u t → ∃ t', F.Reach i s' u t' ∧ le i t t' := by
  induction u with
  | nil => intro s s' t hle hr; rw [reach_nil] at hr; subst hr; exact ⟨s', reach_nil.2 rfl, hle⟩
  | cons a u ih =>
    intro s s' t hle hr
    rw [over_cons] at hu
    obtain ⟨m, hm, hmt⟩ := reach_cons.1 hr
    obtain ⟨m', hm', hle'⟩ := h.sim a hu.1 i s s' m hle hm
    obtain ⟨t', ht', hle''⟩ := ih hu.2 hle' hmt
    exact ⟨t', reach_cons.2 ⟨m', hm', ht'⟩, hle''⟩

/-- **Dropping modulo simulation.**  If every dropped label `d ∉ K` is covered by a word `u d`
of kept labels up to the simulation (in every factor), every plan can be replaced by a plan over
`K`. -/
theorem exists_plan_over_of_sim (h : F.IsSim K le) (u : α → List α)
    (hu : ∀ d ∉ K, Over K (u d))
    (hcov : ∀ d ∉ K, ∀ i (s t : σ i), F.T i s d t → ∃ t', F.Reach i s (u d) t' ∧ le i t t')
    {π : List α} (hπ : F.IsPlan π) : ∃ π', Over K π' ∧ F.IsPlan π' := by
  have key : ∀ (π : List α) (s s' t : ∀ i, σ i), (∀ i, le i (s i) (s' i)) → F.PReach s π t →
      ∃ π' t', Over K π' ∧ F.PReach s' π' t' ∧ ∀ i, le i (t i) (t' i) := by
    intro π
    induction π with
    | nil =>
      intro s s' t hle hr
      rw [pReach_nil] at hr; subst hr
      exact ⟨[], s', fun _ h => absurd h List.not_mem_nil, pReach_refl _, hle⟩
    | cons a π ih =>
      intro s s' t hle hr
      obtain ⟨m, hm, hmt⟩ := pReach_cons.1 hr
      by_cases ha : a ∈ K
      · choose m' hm' hle' using fun i => h.sim a ha i _ _ _ (hle i) (hm i)
        obtain ⟨π', t', hK, hr', hle''⟩ := ih m m' t hle' hmt
        exact ⟨a :: π', t', over_cons.2 ⟨ha, hK⟩, pReach_cons.2 ⟨m', hm', hr'⟩, hle''⟩
      · -- cover `a` by `u a` from `s`, then simulate `u a` from `s'`
        have hm'' : ∀ i, ∃ m', F.Reach i (s' i) (u a) m' ∧ le i (m i) m' := by
          intro i
          obtain ⟨x, hx, hlex⟩ := hcov a ha i _ _ (hm i)
          obtain ⟨y, hy, hley⟩ := h.reach (hu a ha) (hle i) hx
          exact ⟨y, hy, h.trans i _ _ _ hlex hley⟩
        choose m' hm' hle' using hm''
        obtain ⟨π', t', hK, hr', hle''⟩ := ih m m' t hle' hmt
        refine ⟨u a ++ π', t', fun x hx => ?_, pReach_append.2 ⟨m', hm', hr'⟩, hle''⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact hu a ha x hx
        · exact hK x hx
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 hπ
  obtain ⟨π', t', hK, hr', hle⟩ := key π s s t (fun i => h.refl i _) hr
  exact ⟨π', hK, isPlan_iff_reach.2 ⟨s, t', hs, fun i => h.goal i _ _ (hle i) (ht i), hr'⟩⟩

/-- **Simulation-based drop** (plan existence). -/
theorem droppable_of_sim (h : F.IsSim K le) (u : α → List α) (hu : ∀ d ∉ K, Over K (u d))
    (hcov : ∀ d ∉ K, ∀ i (s t : σ i), F.T i s d t → ∃ t', F.Reach i s (u d) t' ∧ le i t t') :
    (∃ π, (F.restrict K).IsPlan π) ↔ ∃ π, F.IsPlan π :=
  ⟨fun ⟨π, h⟩ => ⟨π, h.of_restrict⟩, fun ⟨_, hπ⟩ =>
    let ⟨π', hK, h'⟩ := exists_plan_over_of_sim h u hu hcov hπ; ⟨π', h'.restrict hK⟩⟩

/-- Equality is a simulation (recovering the drop by dominating words). -/
theorem isSim_eq : F.IsSim K (fun _ => Eq) where
  refl _ _ := rfl
  trans _ _ _ _ h1 h2 := h1.trans h2
  sim _ _ _ _ _ _ hle h := ⟨_, hle ▸ h, rfl⟩
  goal _ _ _ hle h := hle ▸ h

end Simulation

/-! ## Guarded union with alternatives -/

section UnionAlt

variable {F : FTS ι α σ} {home : α → ι} {A : Set α}

/-- Like `GuardedUnion`, but several members may share a home (alternatives). -/
structure GuardedUnionAlt (F : FTS ι α σ) (home : α → ι) (A : Set α) : Prop where
  loop : ∀ a ∈ A, ∀ j, j ≠ home a → ∀ s t : σ j, F.T j s a t → t = s
  tau : ∀ a ∈ A, ∀ b ∈ A, home b ≠ home a → F.IsTau (home b) a
  guard : ∀ a ∈ A, ∀ b ∈ A, ∀ j, (∀ c ∈ A, home c ≠ j) → ∀ s t : σ j, F.T j s a t ↔ F.T j s b t

/-- Words over `A` with at most one letter per home. -/
def homeNodupLang (home : α → ι) (A : Set α) : Language α := {w | Over A w ∧ (w.map home).Nodup}

theorem GuardedUnion.alt (h : F.GuardedUnion home A) : F.GuardedUnionAlt home A where
  loop := h.loop
  tau a ha b hb hne := h.tau a ha b hb fun e => hne (e ▸ rfl)
  guard := h.guard

/-- **Guarded union with alternatives is sound.** -/
theorem syncE_guardedUnionAlt [Fintype ι] (h : F.GuardedUnionAlt home A) :
    F.SyncE (unionE F A) (fun _ => homeNodupLang home A) := by
  classical
  intro _ s m hm
  choose a ha hT using hm
  have hhome : ∀ i, s i ≠ m i → home (a i) = i := by
    intro i hne
    by_contra hc
    exact hne (h.loop _ (ha i) i (Ne.symm hc) _ _ (hT i)).symm
  set l := (Finset.univ.filter fun i => s i ≠ m i).toList with hl
  have hnd : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ i, i ∈ l ↔ s i ≠ m i := by intro i; simp [hl]
  refine ⟨l.map a, ⟨?_, ?_⟩, fun j => ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ha i
  · have : (l.map a).map home = l := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun i hi => hhome i ((hmem i).1 hi)
    rw [this]; exact hnd
  · by_cases hj : j ∈ l
    · refine (reach_map_single hnd hj fun k hk hkj => ?_).2 (hT j)
      have e1 := hhome k ((hmem k).1 hk)
      have e2 := hhome j ((hmem j).1 hj)
      exact e2 ▸ h.tau (a k) (ha k) (a j) (ha j) (by rw [e1, e2]; exact Ne.symm hkj)
    · have hsm : m j = s j := by
        by_contra hc; exact hj ((hmem j).2 (Ne.symm hc))
      rw [hsm]
      by_cases hc : ∃ c ∈ A, home c = j
      · obtain ⟨c, hcA, rfl⟩ := hc
        refine (reach_of_tau fun x hx => ?_).2 rfl
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        have e1 := hhome k ((hmem k).1 hk)
        exact h.tau (a k) (ha k) c hcA fun e => hj (by rw [e, e1]; exact hk)
      · push Not at hc
        refine reach_self_of_loops fun x hx => ?_
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
        have := hT j
        rw [hsm] at this
        exact (h.guard (a k) (ha k) (a j) (ha j) j hc _ _).2 this

/-- **Guarded union with alternatives, then drop the members: plan correspondence.** -/
theorem guardedUnionAlt_correspondence [Fintype ι] (h : F.GuardedUnionAlt home A) :
    let L : Unit → Language α := fun _ => homeNodupLang home A
    (∀ π', ((F.extendE (unionE F A)).restrict (keepNot A)).IsPlan π' →
      ∃ π ∈ expand L π', F.IsPlan π) ∧
    (∀ π, F.IsPlan π → ∃ π', ((F.extendE (unionE F A)).restrict (keepNot A)).IsPlan π' ∧
      π ∈ expand L π') :=
  extendE_drop_correspondence (syncE_guardedUnionAlt h) A fun d hd =>
    ⟨(), ⟨fun x hx => by rw [List.mem_singleton.1 hx]; exact hd, List.nodup_singleton _⟩,
      fun _ _ _ hT => ⟨d, hd, hT⟩⟩

end UnionAlt

/-! ## Horizon bounds from ranks (SCC structure) -/

section Rank

variable {F : FTS ι α σ}

/-- In a factor with a rank that never increases, every application of a label of `C` (which
strictly decreases the rank) is paid for by the rank. -/
theorem dcount_add_rank_le {j : ι} (r : σ j → ℕ) (hmono : ∀ a (s t : σ j), F.T j s a t → r t ≤ r s)
    {C : Set α} (hC : ∀ c ∈ C, ∀ s t : σ j, F.T j s c t → r t < r s) :
    ∀ {π : List α} {s t : σ j}, F.Reach j s π t → dcount Cᶜ π + r t ≤ r s := by
  intro π
  induction π with
  | nil => intro s t h; rw [reach_nil] at h; subst h; simp [dcount]
  | cons a π ih =>
    intro s t h
    obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
    have := ih hmt
    by_cases ha : a ∈ C
    · rw [dcount_cons_of_not_mem (by simpa using ha)]
      have := hC a ha s m hm
      omega
    · rw [dcount_cons_of_mem (by simpa using ha)]
      have := hmono a s m hm
      omega

open Classical in
theorem dcount_le_sum [Fintype ι] {A : Set α} (C : ι → Set α) (hA : ∀ a ∉ A, ∃ j, a ∈ C j) :
    ∀ π : List α, dcount A π ≤ ∑ j, dcount (C j)ᶜ π
  | [] => by simp [dcount]
  | a :: π => by
    have ih := dcount_le_sum C hA π
    by_cases ha : a ∈ A
    · rw [dcount_cons_of_mem ha]
      refine ih.trans (Finset.sum_le_sum fun j _ => ?_)
      simp only [dcount]; omega
    · rw [dcount_cons_of_not_mem ha]
      obtain ⟨j₀, hj₀⟩ := hA a ha
      have hsplit : ∀ j, dcount (C j)ᶜ (a :: π) = (if a ∈ C j then 1 else 0) + dcount (C j)ᶜ π := by
        intro j
        by_cases h : a ∈ C j
        · rw [dcount_cons_of_not_mem (by simpa using h)]; simp [h, add_comm]
        · rw [dcount_cons_of_mem (by simpa using h)]; simp [h]
      simp only [hsplit, Finset.sum_add_distrib]
      have : 1 ≤ ∑ j, (if a ∈ C j then 1 else 0) :=
        (by simp [hj₀] : 1 ≤ (if a ∈ C j₀ then 1 else 0)).trans
          (Finset.single_le_sum (f := fun j => if a ∈ C j then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
      omega

/-- **Occurrence bound.**  If every label outside `A` strictly decreases the rank of some factor
in which ranks never increase, then the number of such labels in any run is bounded by the sum
of the initial ranks. -/
theorem dcount_le_sum_rank [Fintype ι] {A : Set α} (r : ∀ j, σ j → ℕ)
    (hmono : ∀ j a (s t : σ j), F.T j s a t → r j t ≤ r j s) (C : ι → Set α)
    (hC : ∀ j, ∀ c ∈ C j, ∀ s t : σ j, F.T j s c t → r j t < r j s)
    (hA : ∀ a ∉ A, ∃ j, a ∈ C j) {π : List α} {s t : ∀ i, σ i} (h : F.PReach s π t) :
    dcount A π ≤ ∑ j, r j (s j) :=
  (dcount_le_sum C hA π).trans (Finset.sum_le_sum fun j _ =>
    (Nat.le_add_right _ _).trans (dcount_add_rank_le (r j) (hmono j) (hC j) (h j)))

/-- **Completeness threshold for compressed plans.**  Under the rank conditions, a solvable task
has a compressed plan (phase macros, all original labels dropped) of length at most
`B + 1`, where `B` bounds the rank sum of the initial states. -/
theorem phase_horizon [Fintype ι] [DecidableEq ι] {home : α → ι} {A : Set α}
    (hA : F.HomeTau home A) (r : ∀ j, σ j → ℕ)
    (hmono : ∀ j a (s t : σ j), F.T j s a t → r j t ≤ r j s) (C : ι → Set α)
    (hC : ∀ j, ∀ c ∈ C j, ∀ s t : σ j, F.T j s c t → r j t < r j s)
    (hAC : ∀ a ∉ A, ∃ j, a ∈ C j) (B : ℕ)
    (hB : ∀ s : ∀ i, σ i, (∀ i, s i ∈ (F.factor i).start) → ∑ j, r j (s j) ≤ B) :
    (∃ π, F.IsPlan π) ↔
      ∃ π', ((F.extend (phaseL A)).restrict (keepNot Set.univ)).IsPlan π' ∧ π'.length ≤ B + 1 := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨π', hp, -, hlen⟩ := (phase_correspondence hA).2 π hπ
    obtain ⟨s, t, hs, -, hr⟩ := isPlan_iff_reach.1 hπ
    exact ⟨π', hp, hlen.trans (by
      have := (dcount_le_sum_rank r hmono C hC hAC hr).trans (hB s hs); omega)⟩
  · rintro ⟨π', hp, -⟩
    obtain ⟨π, -, h⟩ := (phase_correspondence hA).1 π' hp
    exact ⟨π, h⟩

/-- The one-step graph of factor `j` (any label). -/
def StepRel (F : FTS ι α σ) (j : ι) (s t : σ j) : Prop := ∃ a, F.T j s a t

open Classical in
/-- The SCC rank: the number of states reachable from `s`.  It never increases along
transitions and strictly decreases along transitions that leave an SCC. -/
noncomputable def sccRank (F : FTS ι α σ) (j : ι) [Fintype (σ j)] (s : σ j) : ℕ :=
  (Finset.univ.filter fun t => Relation.ReflTransGen (F.StepRel j) s t).card

theorem sccRank_mono {j : ι} [Fintype (σ j)] {a : α} {s t : σ j} (h : F.T j s a t) :
    F.sccRank j t ≤ F.sccRank j s := by
  classical
  unfold sccRank
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact Relation.ReflTransGen.head ⟨a, h⟩ hx

/-- A transition that leaves the SCC of its source (its target cannot reach back) strictly
decreases the SCC rank. -/
theorem sccRank_lt {j : ι} [Fintype (σ j)] {a : α} {s t : σ j} (h : F.T j s a t)
    (hback : ¬ Relation.ReflTransGen (F.StepRel j) t s) : F.sccRank j t < F.sccRank j s := by
  classical
  unfold sccRank
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Relation.ReflTransGen.head ⟨a, h⟩ hx
  · have : s ∈ Finset.univ.filter fun x => Relation.ReflTransGen (F.StepRel j) t x :=
      hsub (by simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen (F.StepRel j) s s))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hback this

end Rank

/-! ## Periodic closures -/

section Periodic

variable {F : FTS ι α σ}

/-- **Periodic closure (Chinese remainder theorem).**  If every guard pair of factor `i` is
realised by `lⁿ` for all large `n` in one residue class modulo a period `p i`, and the periods
are pairwise coprime, the guarded `l⁺` is sound.  Elastic closures are the case `p i = 1`. -/
theorem syncE_periodic [Fintype ι] {E : β → ∀ i, σ i → σ i → Prop} {l : β → α} (p : ι → ℕ)
    (hp : ∀ i, p i ≠ 0) (hcop : Set.Pairwise (↑(Finset.univ : Finset ι) : Set ι) (Function.onFun Nat.Coprime p))
    (hE : ∀ b i s t, E b i s t → ∃ c a, ∀ n, c ≤ n → n ≡ a [MOD p i] →
      F.Reach i s (List.replicate n (l b)) t) :
    F.SyncE E (fun b => lplus (l b)) := by
  intro b s m hm
  choose c a hr using fun i => hE b i _ _ (hm i)
  let k := (Nat.chineseRemainderOfFinset a p Finset.univ (fun i _ => hp i) hcop)
  set P := ∏ i, p i with hP
  have hPpos : 0 < P := Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (hp i)
  set n := (k : ℕ) + P * (Finset.univ.sup c + 1) with hn
  have hcn : ∀ i, c i ≤ n := by
    intro i
    have h1 : c i ≤ Finset.univ.sup c := Finset.le_sup (Finset.mem_univ i)
    have h2 : Finset.univ.sup c + 1 ≤ P * (Finset.univ.sup c + 1) :=
      Nat.le_mul_of_pos_left _ hPpos
    omega
  refine ⟨List.replicate n (l b), ⟨n, ?_, rfl⟩, fun i => hr i n (hcn i) ?_⟩
  · have : 1 ≤ P * (Finset.univ.sup c + 1) := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.1 hPpos) (Nat.succ_ne_zero _))
    omega
  · have hk : (k : ℕ) ≡ a i [MOD p i] := k.2 i (Finset.mem_univ i)
    have hdvd : p i ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    refine (Nat.ModEq.add_right_cancel' 0 ?_).trans hk
    simp only [add_zero]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).2 (by
      rw [Nat.add_sub_cancel_left]; exact hdvd.mul_right _) |>.symm

/-- **Eventually-realised guards** (period `1`): if every guard pair is realised by `lⁿ` for
all sufficiently large `n`, the guarded `l⁺` is sound.  Covers mixtures of elastic pairs
(`ElasticPair.reach`) and stretchable pairs (idempotent factors), as used by FD's
`label_closure(add_elastic=true, stretch_idempotent=true)`. -/
theorem syncE_eventually [Fintype ι] {E : β → ∀ i, σ i → σ i → Prop} {l : β → α}
    (hE : ∀ b i s t, E b i s t → ∃ c, ∀ n, c ≤ n → F.Reach i s (List.replicate n (l b)) t) :
    F.SyncE E (fun b => lplus (l b)) :=
  syncE_periodic (fun _ => 1) (fun _ => one_ne_zero)
    (fun _ _ _ _ _ => Nat.coprime_one_left 1) fun b i s t h =>
      let ⟨c, hc⟩ := hE b i s t h
      ⟨c, 0, fun n hn _ => hc n hn⟩

theorem Stretchable.eventually {i : ι} {l : α} {s t : σ i} (h : F.Stretchable i l s t) :
    ∃ c, ∀ n, c ≤ n → F.Reach i s (List.replicate n l) t :=
  ⟨1, fun n hn => h n hn⟩

theorem ElasticPair.eventually {i : ι} {l : α} {s t : σ i} (h : F.ElasticPair i l s t) :
    ∃ c, ∀ n, c ≤ n → F.Reach i s (List.replicate n l) t :=
  let ⟨k₀, _, hk⟩ := h.reach; ⟨k₀, hk⟩

/-- Two flip factors (period 2 each). -/
def flip2 : FTS Bool Unit (fun _ => Bool) where
  factor _ := ⟨fun s _ => {t | t = !s}, Set.univ, Set.univ⟩

theorem flip2_reach {i : Bool} : ∀ (n : ℕ) {s t : Bool},
    flip2.Reach i s (List.replicate n ()) t → t = if n % 2 = 0 then s else !s
  | 0, s, t, h => by rw [List.replicate_zero, reach_nil] at h; simp [h]
  | n + 1, s, t, h => by
    rw [List.replicate_succ] at h
    obtain ⟨m, hm, hr⟩ := reach_cons.1 h
    have hm' : m = !s := hm
    rw [flip2_reach n hr, hm']
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · have : (n + 1) % 2 = 1 := by omega
      simp [h2, this]
    · have : (n + 1) % 2 = 0 := by omega
      simp [h2, this]

/-- **Equal periods break periodic closures**: for a label flipping two factors, `l⁺` is not
synchronisable (one factor needs an even, the other an odd number of flips). -/
theorem not_synchronisable_lplus_flip2 : ¬ flip2.Synchronisable (lplus ()) := by
  intro h
  have hex : ∀ i, ∃ w ∈ lplus (), flip2.Reach i ((fun _ => false) i) w
      ((fun i : Bool => i) i) := by
    intro i
    cases i
    · exact ⟨[(), ()], ⟨2, by decide, rfl⟩,
        reach_cons.2 ⟨true, rfl, reach_cons.2 ⟨false, rfl, reach_nil.2 rfl⟩⟩⟩
    · exact ⟨[()], singleton_mem_lplus (), reach_cons.2 ⟨true, rfl, reach_nil.2 rfl⟩⟩
  obtain ⟨w, ⟨n, -, rfl⟩, hw⟩ := h _ _ hex
  have h0 := flip2_reach n (hw false)
  have h1 := flip2_reach n (hw true)
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] at h0 h1

end Periodic

/-! ## ∃-step compatibility of the union -/

section ExStep

variable [LinearOrder α] {F : FTS ι α σ} {home : α → ι} {A : Set α}

/-- FD-style in-place union: the representative `r` gets the union of the members'
transitions, the other members lose all transitions, all other labels are unchanged. -/
def unionInPlace (F : FTS ι α σ) (A : Set α) (r : α) : FTS ι α σ where
  factor i :=
    { step := fun s a => {t | (a = r ∧ ∃ b ∈ A, F.T i s b t) ∨ (a ∉ A ∧ F.T i s a t)}
      start := (F.factor i).start
      accept := (F.factor i).accept }

omit [LinearOrder α] in
theorem unionInPlace_T_of_not_mem {r : α} (hr : r ∈ A) {i : ι} {s t : σ i} {a : α} (ha : a ∉ A) :
    (F.unionInPlace A r).T i s a t ↔ F.T i s a t := by
  change (a = r ∧ _) ∨ (a ∉ A ∧ _) ↔ _
  constructor
  · rintro (⟨rfl, -⟩ | ⟨-, h⟩)
    · exact absurd hr ha
    · exact h
  · exact fun h => Or.inr ⟨ha, h⟩

omit [LinearOrder α] in
theorem pReach_unionInPlace_of_not_mem {r : α} (hr : r ∈ A) :
    ∀ {w : List α} {s t : ∀ i, σ i}, (∀ a ∈ w, a ∉ A) → F.PReach s w t →
      (F.unionInPlace A r).PReach s w t
  | [], _, _, _, h => h
  | a :: w, s, t, hw, h => by
    obtain ⟨m, hm, hmt⟩ := pReach_cons.1 h
    exact pReach_cons.2 ⟨m, fun i => (unionInPlace_T_of_not_mem hr (hw a (by simp))).2 (hm i),
      pReach_unionInPlace_of_not_mem hr (fun b hb => hw b (by simp [hb])) hmt⟩

omit [LinearOrder α] in
theorem reach_eq_of_loops {j : ι} :
    ∀ {w : List α} {s t : σ j}, (∀ a ∈ w, ∀ s t : σ j, F.T j s a t → t = s) →
      F.Reach j s w t → t = s
  | [], _, _, _, h => reach_nil.1 h
  | a :: w, s, t, hw, h => by
    obtain ⟨m, hm, hmt⟩ := reach_cons.1 h
    have e := hw a (by simp) _ _ hm
    subst e
    exact reach_eq_of_loops (fun b hb => hw b (by simp [hb])) hmt

omit [LinearOrder α] in
/-- A nonempty repetition-free block of members acts, in every factor, like one transition
of some member. -/
theorem block_union (h : F.GuardedUnion home A) {M : List α} (hM : Over A M) (hnd : M.Nodup)
    (hne : M ≠ []) {s m : ∀ i, σ i} (hr : F.PReach s M m) (j : ι) :
    ∃ b ∈ A, F.T j (s j) b (m j) := by
  classical
  obtain ⟨b₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  by_cases hex : ∃ b ∈ b₀ :: rest, home b = j
  · obtain ⟨b, hb, rfl⟩ := hex
    refine ⟨b, hM b hb, (reach_map_single (f := id) (k₀ := b) hnd hb fun k hk hkb => ?_).1
      (by simpa using hr (home b))⟩
    exact h.tau k (hM k hk) b (hM b hb) (Ne.symm hkb)
  · push Not at hex
    have hb₀ := hM b₀ (by simp)
    by_cases hc : ∃ c ∈ A, home c = j
    · obtain ⟨c, hcA, rfl⟩ := hc
      have htau : ∀ x ∈ b₀ :: rest, F.IsTau (home c) x := fun x hx =>
        h.tau x (hM x hx) c hcA fun e => hex x hx (e ▸ rfl)
      have hsm : m (home c) = s (home c) := (reach_of_tau htau).1 (hr (home c))
      exact ⟨b₀, hb₀, hsm ▸ ((htau b₀ (by simp)) _ _).2 rfl⟩
    · obtain ⟨x, hx, hxm⟩ := reach_cons.1 (hr j)
      have hloop : ∀ a ∈ b₀ :: rest, ∀ s t : σ j, F.T j s a t → t = s := fun a ha =>
        h.loop a (hM a ha) j fun e => hex a ha e.symm
      have e1 : x = s j := hloop b₀ (by simp) _ _ hx
      have e2 : m j = x := reach_eq_of_loops (fun a ha => hloop a (by simp [ha])) hxm
      exact ⟨b₀, hb₀, by rw [e2]; exact hx⟩

omit [LinearOrder α] in
theorem count_filter_ite [DecidableEq α] (p : α → Bool) (l : List α) (a : α) :
    (l.filter p).count a = if p a then l.count a else 0 := by
  split_ifs with h
  · exact List.count_filter h
  · exact List.count_eq_zero.2 fun hm => h (List.mem_filter.1 hm).2

open Classical in
/-- Collapse the (contiguous) block of members of a sorted step into the representative. -/
noncomputable def collapse (A : Set α) (r : α) (w : List α) : List α :=
  if w.filter (fun x => decide (x ∈ A)) = [] then w
  else w.filter (fun x => decide (x ∉ A ∧ x < r)) ++ r :: w.filter (fun x => decide (x ∉ A ∧ r < x))

open Classical in
theorem collapse_spec {r : α} (hr : r ∈ A) (hint : ∀ a ∈ A, ∀ b ∈ A, ∀ c, a < c → c < b → c ∈ A)
    {w : List α} (hw : w.SortedLT) :
    (collapse A r w).SortedLT ∧
      (w.filter (fun x => decide (x ∈ A)) = [] ∧ collapse A r w = w ∨
       w.filter (fun x => decide (x ∈ A)) ≠ [] ∧
       w = w.filter (fun x => decide (x ∉ A ∧ x < r)) ++ w.filter (fun x => decide (x ∈ A)) ++
         w.filter (fun x => decide (x ∉ A ∧ r < x)) ∧
       collapse A r w = w.filter (fun x => decide (x ∉ A ∧ x < r)) ++
         r :: w.filter (fun x => decide (x ∉ A ∧ r < x))) := by
  rw [List.sortedLT_iff_pairwise] at hw
  set P := w.filter (fun x => decide (x ∉ A ∧ x < r))
  set M := w.filter (fun x => decide (x ∈ A))
  set R := w.filter (fun x => decide (x ∉ A ∧ r < x))
  have hP : P.Pairwise (· < ·) := hw.filter _
  have hR : R.Pairwise (· < ·) := hw.filter _
  have hPr : ∀ x ∈ P, x < r := fun x hx => by simp [P] at hx; exact hx.2.2
  have hRr : ∀ x ∈ R, r < x := fun x hx => by simp [R] at hx; exact hx.2.2
  by_cases hM : M = []
  · refine ⟨?_, Or.inl ⟨hM, by unfold collapse; exact ite_eq_left hM⟩⟩
    unfold collapse
    rw [ite_eq_left hM]
    exact List.sortedLT_iff_pairwise.2 hw
  · have hcol : collapse A r w = P ++ r :: R := by unfold collapse; exact ite_eq_right hM
    refine ⟨?_, Or.inr ⟨hM, ?_, hcol⟩⟩
    · rw [hcol, List.sortedLT_iff_pairwise, List.pairwise_append, List.pairwise_cons]
      refine ⟨hP, ⟨fun x hx => hRr x hx, hR⟩, fun x hx y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hPr x hx
      · exact (hPr x hx).trans (hRr y hy)
    · -- the three parts are sorted against each other, so `w` is their concatenation
      have hPM : ∀ x ∈ P, ∀ y ∈ M, x < y := by
        intro x hx y hy
        simp [P] at hx; simp [M] at hy
        by_contra hc
        push Not at hc
        rcases hc.lt_or_eq with hc | hc
        · exact hx.2.1 (hint y hy.2 r hr x hc hx.2.2)
        · exact hx.2.1 (hc ▸ hy.2)
      have hMR : ∀ y ∈ M, ∀ z ∈ R, y < z := by
        intro y hy z hz
        simp [M] at hy; simp [R] at hz
        by_contra hc
        push Not at hc
        rcases hc.lt_or_eq with hc | hc
        · exact hz.2.1 (hint r hr y hy.2 z hz.2.2 hc)
        · exact hz.2.1 (hc ▸ hy.2)
      have hpair : (P ++ M ++ R).Pairwise (· ≤ ·) := by
        rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hP.imp le_of_lt, (hw.filter _).imp le_of_lt, fun x hx y hy => (hPM x hx y hy).le⟩,
          hR.imp le_of_lt, fun x hx z hz => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact ((hPr x hx).trans (hRr z hz)).le
        · exact (hMR x hx z hz).le
      have hperm : w.Perm (P ++ M ++ R) := by
        rw [List.perm_iff_count]
        intro a
        simp only [List.count_append, P, M, R, count_filter_ite]
        by_cases haA : a ∈ A
        · simp [haA]
        · rcases lt_trichotomy a r with h1 | h1 | h1
          · simp [haA, h1, not_lt.2 h1.le]
          · exact absurd (h1 ▸ hr) haA
          · simp [haA, h1, not_lt.2 h1.le]
      exact List.Perm.eq_of_sortedLE (List.sortedLE_iff_pairwise.2 (hw.imp le_of_lt))
        (List.sortedLE_iff_pairwise.2 hpair) hperm

/-- **∃-step compatibility of the union.**  If the members of the union form an *interval* of the
label order and the representative is a member, every `∃`-step plan of makespan `N` gives one
of the in-place union task (each step's block of members is replaced by the representative). -/
theorem hasExStepPlan_unionInPlace (h : F.GuardedUnion home A) {r : α} (hr : r ∈ A)
    (hint : ∀ a ∈ A, ∀ b ∈ A, ∀ c, a < c → c < b → c ∈ A) {N : ℕ} (hN : F.HasExStepPlan N) :
    (F.unionInPlace A r).HasExStepPlan N := by
  classical
  obtain ⟨steps, hlen, hsort, hplan⟩ := hN
  -- each step is simulated by its collapse
  have hstep : ∀ w, w.SortedLT → ∀ {s t : ∀ i, σ i}, F.PReach s w t →
      (F.unionInPlace A r).PReach s (collapse A r w) t := by
    intro w hw s t hst
    rcases (collapse_spec hr hint hw).2 with ⟨hM, hcol⟩ | ⟨hM, hw', hcol⟩
    · rw [hcol]
      refine pReach_unionInPlace_of_not_mem hr (fun a ha haA => ?_) hst
      have : a ∈ w.filter (fun x => decide (x ∈ A)) := List.mem_filter.2 ⟨ha, by simpa using haA⟩
      rw [hM] at this; exact absurd this List.not_mem_nil
    · rw [hcol]
      rw [hw'] at hst
      obtain ⟨m₁, h1, h23⟩ := pReach_append.1 (List.append_assoc _ _ _ ▸ hst)
      obtain ⟨m₂, h2, h3⟩ := pReach_append.1 h23
      have hnA : ∀ (p : α → Prop) [DecidablePred p], ∀ a ∈ w.filter (fun x => decide (x ∉ A ∧ p x)),
          a ∉ A := fun p _ a ha => by simp at ha; exact ha.2.1
      refine pReach_append.2 ⟨m₁, pReach_unionInPlace_of_not_mem hr (hnA (· < r)) h1,
        pReach_cons.2 ⟨m₂, fun i => ?_, pReach_unionInPlace_of_not_mem hr (hnA (r < ·)) h3⟩⟩
      obtain ⟨b, hb, hT⟩ := block_union h (fun a ha => by simp at ha; exact ha.2)
        (((List.sortedLT_iff_pairwise.1 hw).filter _).imp ne_of_lt |>.nodup) hM h2 i
      exact Or.inl ⟨rfl, b, hb, hT⟩
  have hall : ∀ (ss : List (List α)), (∀ w ∈ ss, w.SortedLT) → ∀ {s t : ∀ i, σ i},
      F.PReach s ss.flatten t → (F.unionInPlace A r).PReach s (ss.map (collapse A r)).flatten t := by
    intro ss
    induction ss with
    | nil => intro _ s t h; exact h
    | cons w ss ih =>
      intro hs s t h
      rw [List.flatten_cons] at h
      obtain ⟨m, h1, h2⟩ := pReach_append.1 h
      rw [List.map_cons, List.flatten_cons]
      exact pReach_append.2 ⟨m, hstep w (hs w (by simp)) h1,
        ih (fun v hv => hs v (by simp [hv])) h2⟩
  refine ⟨steps.map (collapse A r), by simp [hlen], fun w hw => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact (collapse_spec hr hint (hsort v hv)).1
  · obtain ⟨s, t, hs, ht, hst⟩ := isPlan_iff_reach.1 hplan
    exact isPlan_iff_reach.2 ⟨s, t, hs, ht, hall steps hsort hst⟩

end ExStep

/-! ## Weak selective τ-baking (FD `tau_baking(weak=true)`) -/

section WeakBake

variable {F : FTS ι α σ}

/-- Words of weak τ-labels of factor `i` (self-loops on every state of every other factor). -/
def weakLocalWords (F : FTS ι α σ) (i : ι) : Language α := {w | ∀ a ∈ w, ∀ j ≠ i, F.IsWeakTau j a}

/-- Weak goal relaxation. -/
def relaxGoalW (F : FTS ι α σ) : FTS ι α σ where
  factor i :=
    { step := (F.factor i).step
      start := (F.factor i).start
      accept := {s | ∃ w ∈ F.weakLocalWords i, ∃ t ∈ (F.factor i).accept, F.Reach i s w t} }

/-- Weak selective baking, per factor. -/
def selLfW (F : FTS ι α σ) : α → ι → Language α :=
  fun x j => {w | ∃ v ∈ F.weakLocalWords j, w = v ++ [x] ∧ (F.IsTau j x → v = [])}

/-- Weak selective baking, globally. -/
def selLW (F : FTS ι α σ) : α → Language α :=
  fun x => {w | ∃ u, w = u ++ [x] ∧ ∀ a ∈ u, ∃ k, ∀ j ≠ k, F.IsWeakTau j a}

theorem reach_flatten_mem_weak {w : ι → List α} (hw : ∀ i, w i ∈ F.weakLocalWords i) :
    ∀ {l : List ι}, l.Nodup → ∀ {j : ι}, j ∈ l → ∀ {x y : σ j}, F.Reach j x (w j) y →
      F.Reach j x (l.map w).flatten y
  | [], _, _, h, _, _, _ => absurd h List.not_mem_nil
  | k :: l, hnd, j, hj, x, y, h => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.flatten_cons]
    have hself : ∀ {l' : List ι}, j ∉ l' → ∀ z : σ j, F.Reach j z (l'.map w).flatten z := by
      intro l' hj' z
      refine reach_self_of_weakTau (fun a ha => ?_) z
      obtain ⟨y', hy', hay⟩ := List.mem_flatten.1 ha
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hy'
      exact hw k' a hay j fun e => hj' (e ▸ hk')
    by_cases hk : k = j
    · subst hk
      exact reach_append.2 ⟨y, h, hself hnd.1 y⟩
    · refine reach_append.2 ⟨x, reach_self_of_weakTau (fun a ha => hw k a ha j (Ne.symm hk)) x, ?_⟩
      exact reach_flatten_mem_weak hw hnd.2 ((List.mem_cons.1 hj).resolve_left (Ne.symm hk)) h

/-- **Weak goal relaxation is sound.** -/
theorem exists_isPlan_of_relaxGoalW [Fintype ι] {π : List α} (h : F.relaxGoalW.IsPlan π) :
    ∃ u : ι → List α, (∀ i, u i ∈ F.weakLocalWords i) ∧
      F.IsPlan (π ++ (Finset.univ.toList.map u).flatten) := by
  obtain ⟨s, t, hs, ht, hr⟩ := isPlan_iff_reach.1 h
  have ht' : ∀ i, ∃ w ∈ F.weakLocalWords i, ∃ g ∈ (F.factor i).accept, F.Reach i (t i) w g := ht
  choose u hu g hg hug using ht'
  exact ⟨u, hu, isPlan_iff_reach.2 ⟨s, g, hs, hg, fun j => reach_append.2 ⟨t j, hr j,
    reach_flatten_mem_weak hu (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ j))
      (hug j)⟩⟩⟩

theorem syncF_selW [Fintype ι] : F.SyncF (selLfW F) (selLW F) := by
  intro x s m hm
  choose w hw hr using hm
  choose v hv hwv _ using hw
  have hr' : ∀ j, ∃ o, F.Reach j (s j) (v j) o ∧ F.T j o x (m j) := by
    intro j
    have := hr j
    rw [hwv j, reach_append] at this
    obtain ⟨o, h1, h2⟩ := this
    exact ⟨o, h1, reach_singleton.1 h2⟩
  choose o ho hox using hr'
  refine ⟨(Finset.univ.toList.map v).flatten ++ [x], ⟨_, rfl, fun a ha => ?_⟩, fun j => ?_⟩
  · obtain ⟨y, hy, hay⟩ := List.mem_flatten.1 ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨k, hv k a hay⟩
  · exact reach_append.2 ⟨o j, reach_flatten_mem_weak hv (Finset.nodup_toList _)
      (Finset.mem_toList.2 (Finset.mem_univ j)) (ho j), reach_singleton.2 (hox j)⟩

/-- **Weak selective τ-baking with weak goal relaxation.**  All original labels are kept (weak
τ-labels may be needed for their other transitions).  Transformed plans expand, followed by
weak τ-words, to plans; every plan of `F` is a plan of the transformed task.  (Strict τ-labels
are weak τ-labels; FD additionally drops them, and completeness of that combination follows from
`selective_bake_correspondence`, because baking with more labels only adds transitions and goal
states.) -/
theorem weak_selective_bake_correspondence [Fintype ι] :
    (∀ π', (F.relaxGoalW.extendF (selLfW F)).IsPlan π' → ∃ π ∈ expand (selLW F) π',
      ∃ u : ι → List α, (∀ i, u i ∈ F.weakLocalWords i) ∧
        F.IsPlan (π ++ (Finset.univ.toList.map u).flatten)) ∧
    (∀ π, F.IsPlan π → (F.relaxGoalW.extendF (selLfW F)).IsPlan (π.map Sum.inl)) := by
  refine ⟨fun π' hp => ?_, fun π hπ => ?_⟩
  · obtain ⟨π, hπ, hplan⟩ := soundF (F := F.relaxGoalW) (Lf := selLfW F) (L := selLW F)
      syncF_selW hp
    exact ⟨π, hπ, exists_isPlan_of_relaxGoalW hplan⟩
  · obtain ⟨s, g, hs, hg, hr⟩ := isPlan_iff_reach.1 hπ
    refine isPlan_iff_reach.2 ⟨s, g, hs, fun j => ⟨[], fun _ h => absurd h List.not_mem_nil, g j,
      hg j, reach_nil.2 rfl⟩, fun j => ?_⟩
    have key : ∀ (π : List α) (x y : σ j), F.Reach j x π y →
        (F.relaxGoalW.extendF (selLfW F)).Reach j x (π.map Sum.inl) y := by
      intro π
      induction π with
      | nil => intro x y h; exact h
      | cons a π ih =>
        intro x y h
        obtain ⟨m, hm, hmy⟩ := reach_cons.1 h
        exact reach_cons.2 ⟨m, hm, ih m y hmy⟩
    exact key π _ _ (hr j)

end WeakBake

end FTS
