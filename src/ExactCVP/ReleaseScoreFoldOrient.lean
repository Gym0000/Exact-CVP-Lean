import ExactCVP.ReleaseScoreFoldPair

/-! # Live two-reply handoff, including exact physical tie breaking -/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}
variable {d : ℕ} {P : Program} {v : State}

/-- Identify the source pointer in the caller's memory. The two descriptor
pointers occur at offsets one and three. -/
def sourcePtr (B : Basis m n) (t : Fin m → ℚ) (s : Memory) (d : ℕ) :
    Reply n → Reply n → ℤ
  | none, none => s 223
  | some _, none => s (d+1)
  | none, some _ => s (d+3)
  | some x, some z =>
      if Tiny.score B t z.2 < Tiny.score B t x.2 then s (d+3) else s (d+1)

theorem source_eq (ds : StreamAt W w s d [a,c]) (win : Winner W w B t (advance B t a c) y)
    (miss : a = none → c = none → y 217 = s 223) : y 217 = sourcePtr B t s d a c := by
  cases a with
  | none =>
    cases c with
    | none => exact miss rfl rfl
    | some z => exact (win.payload z rfl).1.trans (ds.tail.head.payload z rfl).1.symm
  | some x =>
    cases c with
    | none => exact (win.payload x rfl).1.trans (ds.head.payload x rfl).1.symm
    | some z =>
      rw [sourcePtr]
      rw [advance] at win
      split
      · rename_i lt
        rw [ite_eq_left lt] at win
        exact (win.payload z rfl).1.trans (ds.tail.head.payload z rfl).1.symm
      · rename_i ge
        rw [ite_eq_right ge] at win
        exact (win.payload x rfl).1.trans (ds.head.payload x rfl).1.symm

/-- The pointer is total, while the cache remains optional. On double
absence the caller can consume a zero row without admitting it as a rival
to any present reply. -/
structure Combined (W : Window) (p q d w : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (a c : Reply n) (s y : Memory) : Prop where
  winner : Winner W w B t (advance B t a c) y
  first : FirstRead B t [a,c] s y
  pointer : y 217 = sourcePtr B t s d a c
  row : Located W y ((y 217).toNat, Orient.combine B t (value a) (value c))
  read : rowView y (y 217).toNat n = Orient.combine B t (value a) (value c)
  original : rowView s (y 217).toNat n = Orient.combine B t (value a) (value c)
  optional : readWinner n y = DenseCoeff.choose B t [value a, value c]
  input : Inputs W p q w B t y
  descriptors : StreamAt W w y d [a,c]
  frame : SameOutside clientWrites s y
  unchanged : ∀ i, 258 ≤ i → y i = s i

theorem combined (h : Inputs W p q w B t s) (ds : StreamAt W w s d [a,c])
    (fr : SameOutside clientWrites s y) (win : Winner W w B t (advance B t a c) y)
    (loc : Located W y ((y 217).toNat, Orient.combine B t (value a) (value c)))
    (miss : a = none → c = none → y 217 = s 223) : Combined W p q d w B t a c s y := by
  have first := first_best B t [a,c]
  rw [bestRow, List.foldl_cons, advance_none, List.foldl_cons, List.foldl_nil] at first
  refine ⟨win, first_read win first fr, source_eq ds win miss, loc, funext loc.data, ?_,
    (win.chronological first).2, h.keep fr, ds.keep fr, fr, high_frame fr⟩
  funext i
  exact (high_frame fr _ (loc.high.trans (Nat.le_add_right ..))).symm.trans (loc.data i)

theorem pair_contract (h : Inputs W p q w B t s) (ds : StreamAt W w s d [a,c])
    (addr : s 222 = (d : ℤ)) (clean : a = none → c = none → ZeroRow W n s)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W pairText s (pairTicks m a c) clientWrites (Combined W p q d w B t a c s) ∧
    PrefixIn pairText s (pairTicks m a c) clientWrites ∧
    Observed pairText s (pairLog p q d B t a c) ∧ stores (pairLog p q d B t a c) = [] := by
  obtain ⟨_, path, win, loc, miss⟩ := pair_exact h ds addr clean wide
  exact ⟨path.runs (combined h ds path.frame win loc miss), path.writes, path.accesses,
    pair_no_stores ..⟩

theorem pair_placed (h : Inputs (window H w m n) p q w B t v.mem)
    (ds : StreamAt (window H w m n) w v.mem d [a,c]) (addr : v.mem 222 = (d : ℤ))
    (clean : a = none → c = none → ZeroRow (window H w m n) n v.mem)
    (live : v.halted = false) (code : At P v.pc (pairProgram v.pc)) (limit : v.pc+119 ≤ L) :
    ∃ b, Paid H L w m n P v b 119 (pairTicks m a c) clientWrites (pairLog p q d B t a c) ∧
      Combined (window H w m n) p q d w B t a c v.mem b.mem := by
  obtain ⟨_, path, win, loc, miss⟩ := pair_exact h ds addr clean (window_fits ..)
  exact pay (post := Combined (window H w m n) p q d w B t a c v.mem) path
    (pair_no_stores ..) (combined h ds path.frame win loc miss) live code limit

/-- The two optional replies need no extra logical addresses. -/
theorem orient_run (left right : Option (Coeff n)) (h : Inputs W p q w B t s)
    (ds : StreamAt W w s d (attach s d [left,right])) (addr : s 222 = (d : ℤ))
    (clean : left = none → right = none → ZeroRow W n s)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ ticks, Runs W pairText s ticks clientWrites (fun y =>
      rowView y (y 217).toNat n = Orient.combine B t left right ∧
      rowView s (y 217).toNat n = Orient.combine B t left right ∧
      readWinner n y = DenseCoeff.choose B t [left,right] ∧ SameOutside clientWrites s y) := by
  let a : Reply n := left.map fun z => ((s (d+1)).toNat,z)
  let c : Reply n := right.map fun z => ((s (d+3)).toNat,z)
  have eq : attach s d [left,right] = [a,c] := by cases left <;> cases right <;> rfl
  have ea : value a = left := by cases left <;> rfl
  have ec : value c = right := by cases right <;> rfl
  have backup (ha : a = none) (hc : c = none) : ZeroRow W n s :=
    clean (ea.symm.trans (congrArg value ha)) (ec.symm.trans (congrArg value hc))
  rw [eq] at ds
  obtain ⟨_, path, win, loc, miss⟩ := pair_exact h ds addr backup wide
  have out := combined h ds path.frame win loc miss
  refine ⟨pairTicks m a c, path.runs ?_⟩
  rw [← ea, ← ec]
  exact ⟨out.read, out.original, out.optional, path.frame⟩

#print axioms source_eq
#print axioms combined
#print axioms pair_contract
#print axioms pair_placed
#print axioms orient_run

end CVPRelease.ScoreFold
