/-
# A fixed finite TM0 machine with undecidable halting

From Mathlib's compilation of partial recursive functions into Turing machines
(`Turing.PartrecToTM2`, `Turing.TM2to1`, `Turing.TM1to0`) and a universal code we obtain one fixed
TM0 machine `M₀` with *finite* state and tape alphabets such that, for every `m : ℕ`,
`M₀` halts on the input `inp m` iff the universal function halts on `m`
(`halts_iff`), i.e. iff the code `(unpair m).1` halts on `(unpair m).2`.
-/
import FtsSat.Undecidable.Lang
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.Halting

set_option linter.unusedSectionVars false

namespace FTS.Undec

open Turing Turing.PartrecToTM2

instance : Fintype K' :=
  ⟨{K'.main, K'.rev, K'.aux, K'.stack}, by intro x; cases x <;> simp⟩

/-! ## A universal code -/

/-- The universal partial function: `m ↦ eval (ofNat Code m.unpair.1) m.unpair.2`. -/
def univF : List.Vector ℕ 1 →. ℕ := fun v =>
  Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code v.head.unpair.1) v.head.unpair.2

theorem univF_partrec : Nat.Partrec' univF := by
  rw [Nat.Partrec'.part_iff]
  have h1 : Computable fun v : List.Vector ℕ 1 =>
      Denumerable.ofNat Nat.Partrec.Code v.head.unpair.1 :=
    (Primrec.ofNat _).to_comp.comp (Computable.fst.comp (Computable.unpair.comp Computable.vector_head))
  have h2 : Computable fun v : List.Vector ℕ 1 => v.head.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.vector_head)
  exact Nat.Partrec.Code.eval_part.comp h1 h2

theorem exists_univ : ∃ u : ToPartrec.Code, ∀ v : List.Vector ℕ 1, u.eval v.1 = pure <$> univF v :=
  ToPartrec.Code.exists_code univF_partrec

/-- A fixed universal code. -/
noncomputable def univ : ToPartrec.Code := Classical.choose exists_univ

theorem univ_eval (m : ℕ) : univ.eval [m] = pure <$> Nat.Partrec.Code.eval
    (Denumerable.ofNat Nat.Partrec.Code m.unpair.1) m.unpair.2 :=
  Classical.choose_spec exists_univ ⟨[m], rfl⟩

theorem univ_dom (m : ℕ) : (univ.eval [m]).Dom ↔
    (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code m.unpair.1) m.unpair.2).Dom := by
  rw [univ_eval]; simp

/-! ## The machines -/

/-- The initial label of the TM2 machine, used as its default label. -/
noncomputable instance (priority := high) instΛ : Inhabited Λ' := ⟨trNormal univ Cont'.halt⟩

/-- The TM1 machine. -/
noncomputable def M₁ := TM2to1.tr (K := K') (Γ := fun _ => Γ') (Λ := Λ') (σ := Option Γ') tr

/-- Tape alphabet. -/
abbrev Γ₀ := TM2to1.Γ' K' (fun _ => Γ')

/-- The TM0 machine (with infinitely many labels). -/
noncomputable def M₀' := TM1to0.tr M₁

/-- The input tape for `m`. -/
noncomputable def inp (m : ℕ) : List Γ₀ := TM2to1.trInit K'.main (trList [m])

theorem tm2_init (m : ℕ) :
    TM2.init (Γ := fun _ => Γ') (Λ := Λ') (σ := Option Γ') K'.main (trList [m]) = init univ [m] := by
  simp only [TM2.init, init]
  congr 1
  funext k
  cases k <;> rfl

theorem halts'_iff (m : ℕ) : (TM0.eval M₀' (inp m)).Dom ↔ (univ.eval [m]).Dom := by
  rw [M₀', inp, TM1to0.tr_eval]
  refine (TM2to1.tr_eval_dom (K := K') (Γ := fun _ => Γ') (Λ := Λ') (σ := Option Γ') tr K'.main
    (trList [m])).trans ?_
  change ((StateTransition.eval (TM2.step tr) (TM2.init K'.main (trList [m]))).map _).Dom ↔ _
  rw [Part.map_Dom, tm2_init, tr_eval]
  simp

/-- The finite set of reachable labels. -/
noncomputable def S₀ : Finset (TM1to0.Λ' M₁) :=
  TM1to0.trStmts M₁ (TM2to1.trSupp tr (codeSupp univ Cont'.halt))

theorem supports : TM0.Supports M₀' ↑S₀ :=
  TM1to0.tr_supports M₁ (TM2to1.tr_supports tr (tr_supports univ Cont'.halt))

/-- Finite labels. -/
abbrev Q₀ := {q // q ∈ S₀}

noncomputable instance : Inhabited Q₀ := ⟨⟨default, supports.1⟩⟩

noncomputable instance : DecidableEq Q₀ := Classical.decEq _

/-- **The fixed finite TM0 machine.** -/
noncomputable def M₀ : TM0.Machine Γ₀ Q₀ := fun q a =>
  match h : M₀' q.1 a with
  | none => none
  | some x => some (⟨x.1, supports.2 (show (x.1, x.2) ∈ M₀' q.1 a by rw [h]; rfl) q.2⟩, x.2)

/-- Forget that the labels are reachable. -/
def up (c : TM0.Cfg Γ₀ Q₀) : TM0.Cfg Γ₀ (TM1to0.Λ' M₁) := ⟨c.q.1, c.Tape⟩

theorem step_up (c : TM0.Cfg Γ₀ Q₀) : TM0.step M₀' (up c) = (TM0.step M₀ c).map up := by
  obtain ⟨q, T⟩ := c
  simp only [TM0.step, up, M₀]
  split
  next h => simp [h]
  next x h => simp [h, up]

theorem halts_iff' (l : List Γ₀) : (TM0.eval M₀ l).Dom ↔ (TM0.eval M₀' l).Dom := by
  simp only [TM0.eval, Part.map_Dom]
  have hres : StateTransition.Respects (TM0.step M₀) (TM0.step M₀') (fun c c' => up c = c') := by
    intro c c' hc
    subst hc
    cases h : TM0.step M₀ c with
    | none => simp [step_up, h]
    | some b => exact ⟨up b, rfl, Relation.TransGen.single (by simp [step_up, h])⟩
  exact (StateTransition.tr_eval_dom hres (show up (TM0.init l) = TM0.init l from rfl)).symm

/-- **Halting of the fixed finite machine is the halting problem.** -/
theorem halts_iff (m : ℕ) : (StateTransition.eval (TM0.step M₀) (TM0.init (inp m))).Dom ↔
    (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code m.unpair.1) m.unpair.2).Dom := by
  rw [← univ_dom, ← halts'_iff, ← halts_iff']
  simp [TM0.eval]

end FTS.Undec
