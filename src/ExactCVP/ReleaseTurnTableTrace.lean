import ExactCVP.ReleaseTurnTableRun

/-! # Indirect accesses of the individual passes -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s : Memory} {X c Y h N f k a n : ℕ}

open Edge (ExactRun Observed Log loopLog loopLog_length)
open Chunks (blockLog indirect)
variable {make : Text} {cost : ℕ} {r : Request} {R : ℕ → Request}

def emitLog (a : ℕ) (r : Request) : Log :=
  [some (.write a r.kind), none, some (.write (a+1) r.x), none,
   some (.write (a+2) r.y), none]

def roundLog (a cost : ℕ) (r : Request) : Log :=
  (List.replicate cost none ++ emitLog a r) ++ [none, none]

def bodyLog (f cost : ℕ) (R : ℕ → Request) (i : Fin n) : Log :=
  roundLog (f+3*(n-(i.val+1))) cost (R (n-(i.val+1)))

def passLog (f n cost : ℕ) (R : ℕ → Request) :=
  loopLog (bodyLog f cost R) n le_rfl

theorem body_length (i : Fin n) :
    (bodyLog f cost R i).length = cost+6+2 := by
  simp only [bodyLog, roundLog, List.length_append, List.length_replicate]
  rfl

theorem pass_length (f n cost : ℕ) (R : ℕ → Request) :
    (passLog f n cost R).length = passTicks n cost :=
  loopLog_length (fun _ => body_length _) _ _

theorem push_seen (p : Fin 256) (ptr : s 212 = (a:ℤ)) (word : s p.val = (n:ℤ)) :
    Observed (block (pushOps p)) s [some (.write a n), none] := by
  apply Observed.ops _ (by simp [pushOps, Named.Op.lower])
  simp [pushOps, blockLog, Named.Op.lower, instruction, indirect, ptr, word]

theorem emit_seen (lo : 258 ≤ a) (hi : a+3 ≤ W.hi)
    (one : s 20 = 1) (ptr : s 212 = (a:ℤ)) (ready : Ready W r s) :
    Observed emit s (emitLog a r) := by
  obtain ⟨_, p, _, p1⟩ := push_exact r[23] lo (by omega) ready.kindBound one ptr ready.tag
  have one' := (p.frame 20 (by simp; omega)).trans one
  have x := (p.frame 24 (by simp; omega)).trans ready.first
  have y := (p.frame 25 (by simp; omega)).trans ready.second
  obtain ⟨_, q, _, p2⟩ := push_exact r[24] (by omega) (by omega) ready.xBound one' p1 x
  have y' := (q.frame 25 (by simp; omega)).trans y
  have first := (push_seen r[23] ptr ready.tag).seq p rfl (push_seen r[24] p1 x)
  have path := (p.enlarge Finset.subset_union_left).seq (q.enlarge Finset.subset_union_right)
  exact first.seq path rfl (push_seen r[25] p2 y')

theorem event_seen (lo : 258 ≤ a) (hi : a+3 ≤ W.hi) (one : s 20 = 1)
    (ptr : s 212 = (a:ℤ))
    (gen : ∃ v, ExactRun W make s v cost (rg 23 4) ∧ Ready W r v)
    (silent : Observed make s (List.replicate cost none)) :
    Observed (.seq make emit) s (List.replicate cost none ++ emitLog a r) := by
  obtain ⟨_, path, ready⟩ := gen
  exact silent.seq path List.length_replicate (emit_seen lo hi
    ((path.frame 20 (by decide)).trans one) ((path.frame 212 (by decide)).trans ptr) ready)

theorem pass_seen (hf : 258 ≤ f) (hi : f+3*n ≤ W.hi)
    (gen : Generator W X c Y h N n R make cost)
    (silent : ∀ i < n, ∀ v : Memory, Inputs X c Y h N v → v 22 = (i:ℤ) →
      Observed make v (List.replicate cost none))
    (args : Inputs X c Y h N s)
    (one : s 20 = 1) (left : s 21 = (n:ℤ)) (idx : s 22 = 0) (ptr : s 212 = (f:ℤ)) :
    Observed (pass make) s (passLog f n cost R) := by
  have start : Filling X c Y h N f n R n s :=
    ⟨args, one, left, by simp [idx], by simp [ptr], by simp [encode]⟩
  refine Observed.countdown (reg := r[21]) (I := Filling X c Y h N f n R)
    (b := .seq (.seq make emit) (block advanceOps)) (f := bodyLog f cost R)
    (fun i => body_length i) (fun _ _ x => x.left) (fun _ _ x => x.stable hf)
    (fun _ _ hj x => x.round hj hf hi gen) ?_ start
  intro i v inv
  have small : n-(i.val+1) < n := by omega
  have g := gen _ small _ inv.args inv.index
  obtain ⟨w,path,_⟩ := event_exact (by omega) (by omega) inv.one inv.ptr g
  have head := event_seen (by omega) (by omega) inv.one inv.ptr g
    (silent _ small _ inv.args inv.index)
  have tail : Observed (block advanceOps) w [none,none] :=
    Observed.ops _ (by simp [advanceOps, Named.Op.lower]) rfl
  exact head.seq path (by rw [List.length_append, List.length_replicate]; rfl) tail

theorem hot_silent (lim : Limits W X c Y h N) (hk : k < c*h*N)
    (args : Inputs X c Y h N s) (index : s 22 = (k:ℤ)) :
    Observed hotText s (List.replicate 9 none) := by
  obtain ⟨v,path,_⟩ := split_exact lim hk args index
  have a : Observed (block splitOps) s (List.replicate 4 none) :=
    Observed.ops _ (by simp [splitOps, Named.Op.lower]) rfl
  have b : Observed (block pointerOps) v (List.replicate 5 none) :=
    Observed.ops _ (by simp [pointerOps, Named.Op.lower]) rfl
  exact a.seq path rfl b

/-- Wire transfers in their actual CPU slots, including the exit instructions. -/
def trace (X c Y h N f : ℕ) : Log :=
  (((List.replicate 4 none ++ passLog f c 4 (direct X)) ++
    (List.replicate 3 none ++ emitLog (f+3*c) fallback)) ++ List.replicate 5 none) ++
    passLog (f+3*c+3) (c*h*N) 9 (hotAt X Y h N)

theorem trace_length (X c Y h N f : ℕ) : (trace X c Y h N f).length = ticks c h N := by
  simp only [trace, List.length_append, pass_length, List.length_replicate]
  rfl

theorem observed_in (lim : Limits W X c Y h N) (hf : 258 ≤ f) (endp : f+3*count c h N ≤ W.hi)
    (args : Inputs X c Y h N s) (free : s 212 = (f:ℤ)) :
    Observed text s (trace X c Y h N f) := by
  have dg : Generator W X c Y h N c (direct X) (block directOps) 4 :=
    fun _ hk _ => direct_exact lim hk
  have hg : Generator W X c Y h N (c*h*N) (hotAt X Y h N) hotText 9 :=
    fun _ hk _ => hot_exact lim hk
  unfold count at endp
  obtain ⟨_, p, one, full, zero, _⟩ := start_exact lim (by omega) args free
  have a1 := args.keep p.frame (by
    intro i lo hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega)
  have ptr1 := (p.frame 212 (by decide)).trans free
  have seenP : Observed (block startOps) s (List.replicate 4 none) :=
    Observed.ops _ (by simp [startOps, Named.Op.lower]) rfl
  have seenQ := pass_seen hf (by omega) dg
    (fun _ _ _ _ _ => Observed.ops _ (by simp [directOps, Named.Op.lower]) rfl)
    a1 one full zero ptr1
  obtain ⟨b, q, a2, one2, ptr2, _⟩ := pass_exact hf (by omega) dg a1 one full zero ptr1
  have seenV := event_seen (by omega) (by omega) one2 ptr2 (zero_exact lim.room b)
    (Observed.ops _ (by simp [zeroOps, Named.Op.lower]) rfl)
  obtain ⟨d, v, ptr3, _⟩ := event_exact (by omega) (by omega) one2 ptr2 (zero_exact lim.room b)
  have a3 := a2.keep v.frame (by intro i lo hi; rw [mem_event]; omega)
  have unit := (v.frame 20 (by rw [mem_event]; omega)).trans one2
  obtain ⟨_, w, full', zero', _⟩ := reset_exact lim a3 unit
  have a4 := a3.keep w.frame (by
    intro i lo hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega)
  have seenW : Observed (block resetOps) d (List.replicate 5 none) :=
    Observed.ops _ (by simp [resetOps, Named.Op.lower]) rfl
  have seenY := pass_seen (f := f+3*c+3) (by omega) (by omega) hg
    (fun _ hk _ => hot_silent lim hk) a4 ((w.frame 20 (by decide)).trans unit)
    full' zero' ((w.frame 212 (by decide)).trans ptr3)
  obtain ⟨sp, sq, sv, sw, _⟩ := footprint f c h N
  have pq := (p.enlarge sp).seq (q.enlarge sq)
  have pqv := pq.seq (v.enlarge sv)
  have pqvw := pqv.seq (w.enlarge sw)
  have first := seenP.seq p rfl seenQ
  have middle := first.seq pq (by rw [List.length_append, pass_length]; rfl) seenV
  have before := middle.seq pqv (by simp only [List.length_append, pass_length]; rfl) seenW
  exact before.seq pqvw (by simp only [List.length_append, pass_length]; rfl) seenY

theorem observed (hf : 258 ≤ f) (args : Inputs X c Y h N s) (free : s 212 = (f:ℤ)) :
    Observed text s (trace X c Y h N f) :=
  observed_in (limits hf) hf (by simp only [window]; omega) args free

#print axioms trace
#print axioms observed

end CVPRelease.TurnTable
