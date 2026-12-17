import ExactCVP.ReleaseScheduleRAM
import ExactCVP.ReleaseFlagStage

/-!
# Compiling a list of independent register transfers

Each assignment is one addition after one explicit zero write. Register 20
on the right means the freshly written zero. Old destination contents never
enter the charge. The proof checks the actual physical values read at each
step and permits arbitrary junk in every other register.
-/
namespace CVPRelease.Transfers

open LinftySVP.Algorithm (Program State Memory bits)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ScheduleRAM (Checked Return budget window code)
open FlagImage (Local)

abbrev Link := Fin 256 × Fin 256
def dest (x : Link) : ℕ := x.1.val
def src (x : Link) : ℕ := x.2.val
def op (x : Link) : LinftySVP.Algorithm.Structured.Named.Op (Fin 256) := .add x.1 x.2 ⟨20,by decide⟩
def ops (xs : List Link) : Ops := .const ⟨20,by decide⟩ 0 :: xs.map op
def program (xs : List Link) (pc : ℕ) : Program := code (block (ops xs)) pc

def writes (xs : List Link) : Finset ℕ := (xs.map dest).toFinset
def touched (xs : List Link) := insert 20 (writes xs)
def valid (xs : List Link) : Prop :=
  20 ∉ xs.map dest ∧ (xs.map dest).Nodup ∧ ∀ x ∈ xs, src x ∉ xs.map dest

def read (s : Memory) (i : ℕ) : ℤ := if i = 20 then 0 else s i

def bounded (xs : List Link) (w : ℕ) (s : Memory) : Prop :=
  ∀ x ∈ xs, bits (read s (src x)) ≤ w

def loaded (xs : List Link) (s t : Memory) : Prop :=
  ∀ x ∈ xs, t (dest x) = read s (src x)

def price (xs : List Link) (w : ℕ) := (budget (xs.length+1) w).time

theorem length (xs : List Link) (pc : ℕ) : (program xs pc).length = xs.length+1 := by
  rw [program,ScheduleRAM.block_length,ops,List.length_cons,List.length_map]

variable {w : ℕ} {u v : Memory} {x : Link} {xs : List Link} {P : Program} {s t : State}

theorem one (z : u 20 = 0) (b : bits (u (src x)) ≤ w) :
    Checked w [op x] u (u.update (dest x) (u (src x))) {dest x} := by
  have a := x.1.isLt
  have c := x.2.isLt
  have d : bits (u x.2.val) ≤ ((window w).env 0).width := by
    rw [ScheduleRAM.operand_width]; exact b.trans (Nat.le_add_right ..)
  constructor
  · simp [op,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,operands,memoryAddresses,
      z,d]
    simp [window];omega
  · simp [op,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress,dest]
  · simp [op,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,z,src,dest]

theorem sequence (h : valid xs) (z : u 20 = 0) (b : ∀ x ∈ xs, bits (u (src x)) ≤ w) :
    ∃ v, Checked w (xs.map op) u v (writes xs) ∧ ∀ x ∈ xs, v (dest x) = u (src x) := by
  induction xs generalizing u with
  | nil => exact ⟨u,⟨trivial,trivial,rfl⟩,by simp⟩
  | cons x xs ih =>
    simp only [valid,List.map_cons,List.mem_cons,not_or,List.nodup_cons] at h
    have fresh (y : Link) (m : y ∈ xs) : src y ≠ dest x := (h.2.2 y (.inr m)).1
    let a := u.update (dest x) (u (src x))
    have eq (y : Link) (m : y ∈ xs) : a (src y) = u (src y) := by
      simp [a,Finsupp.update_apply,fresh y m]
    have good : valid xs := ⟨h.1.2,h.2.1.2,fun y m => (h.2.2 y (.inr m)).2⟩
    have zero : a 20 = 0 := by simp [a,Finsupp.update_apply,h.1.1,z]
    obtain ⟨v,tail,done⟩ := ih good zero (fun y m =>
      (eq y m).symm ▸ b y (List.mem_cons_of_mem _ m))
    have first := one z (b x List.mem_cons_self)
    have sub : writes xs ⊆ writes (x::xs) := by
      simp only [writes,List.map_cons,List.toFinset_cons]; exact Finset.subset_insert ..
    refine ⟨v,(first.enlarge (F:=writes (x::xs)) (by simp [writes])).append
      (tail.enlarge sub),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | m
    · rw [tail.frame _ (by simp only [writes,List.mem_toFinset];exact h.2.1.1)]
      simp [a,Finsupp.update_apply]
    · exact (done y m).trans (eq y m)

theorem prepare (h : valid xs) (b : bounded xs w u) :
    ∃ v, Checked w (ops xs) u v (touched xs) ∧ loaded xs u v := by
  have initial : Checked w [.const ⟨20,by decide⟩ 0] u (u.update 20 0) (touched xs) := by
    constructor
    · simp [safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,operands,memoryAddresses,
        window]
    · simp [writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress,touched]
    · rfl
  have eq (i : ℕ) : (u.update 20 0) i = read u i := by simp [read,Finsupp.update_apply]
  obtain ⟨v,mv,out⟩ := sequence (u:=u.update 20 0) (w:=w) h (by simp [eq,read])
    (fun x hx => by rw [eq]; exact b x hx)
  exact ⟨v,initial.append (mv.enlarge (Finset.subset_insert ..)),fun x hx =>
    (out x hx).trans (eq _)⟩

theorem execute (h : valid xs) (b : bounded xs w s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program xs s.pc)) :
    ∃ t, Return P (ops xs) w (xs.length+1) (touched xs) s t ∧
      Local P s t (price xs w) ∧ loaded xs s.mem t.mem := by
  obtain ⟨v,mv,out⟩ := prepare h b
  have len := length xs s.pc
  rw [program,ScheduleRAM.code_length] at len
  obtain ⟨t,r,eq⟩ := mv.placed (n:=xs.length+1) (by simp [ops]) len (Nat.succ_pos _) rfl live site
  refine ⟨t,r,⟨⟨_,?_,r.run_eq⟩,r.paid,r.live⟩,eq.symm ▸ out⟩
  exact Nat.le_mul_of_pos_left _ (by omega)

#print axioms program
#print axioms execute
end CVPRelease.Transfers
