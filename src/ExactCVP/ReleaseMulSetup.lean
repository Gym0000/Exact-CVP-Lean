import ExactCVP.ReleaseFlagBank

/-! # Moving the caller's live pointers to the matrix-product bank -/
namespace CVPRelease.MulSetup
open LinftySVP.Algorithm (Memory State Program addressBits bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.ScheduleRAM
open FlagLayout (Bases Header)
open CVP.Parameters (Schedule)

variable {m n i L p d : ℕ} {c : Schedule} {D : ℤ} {a : Bases}
    {H : Program} {s : State} {v : Memory}

def loadOps : Ops :=
  [.const ⟨20,by decide⟩ 0, .add ⟨210,by decide⟩ ⟨241,by decide⟩ ⟨20,by decide⟩, .add ⟨211,by decide⟩ ⟨240,by decide⟩ ⟨20,by decide⟩,
   .add ⟨212,by decide⟩ ⟨244,by decide⟩ ⟨20,by decide⟩, .add ⟨213,by decide⟩ ⟨245,by decide⟩ ⟨20,by decide⟩, .add ⟨215,by decide⟩ ⟨239,by decide⟩ ⟨20,by decide⟩]

/-- The second factor is immediately below the scratch row used by
the size pass. The first factor is published in register 202. -/
def ops (second : Bool) : Ops :=
  loadOps ++ if second then
    [.mul ⟨214,by decide⟩ ⟨240,by decide⟩ ⟨240,by decide⟩,.sub ⟨214,by decide⟩ ⟨239,by decide⟩ ⟨214,by decide⟩,.sub ⟨214,by decide⟩ ⟨214,by decide⟩ ⟨240,by decide⟩]
  else [.add ⟨214,by decide⟩ ⟨202,by decide⟩ ⟨20,by decide⟩]

def program (second : Bool) (pc : ℕ) := code (block (ops second)) pc
def ticks (second : Bool) := if second then 9 else 7
def writes := insert 20 (rg 210 6)

theorem mem_writes {j : ℕ} : j ∈ writes ↔ j=20 ∨ (210 ≤ j ∧ j < 216) := by
  simp [writes,mem_rg]

theorem length (second : Bool) (pc : ℕ) :
    (program second pc).length = ticks second := by cases second <;> rfl

structure Registers (m n : ℕ) (a : Bases) (p d : ℕ) (v : Memory) : Prop where
  rows : v 210 = (m:ℤ)
  cols : v 211 = (n:ℤ)
  base : v 212 = (a.cols:ℤ)
  left : v 213 = (a.change:ℤ)
  right : v 214 = (p:ℤ)
  target : v 215 = (d:ℤ)

def width (m n d : ℕ) := m.size+n.size+d.size

theorem small (j : ℕ) (le : j ≤ d) :
    addressBits j ≤ ((window (width m n d)).env 0).width :=
  wide ((Nat.size_le_size le).trans (Nat.le_add_left ..))

theorem adapter (hdr : Header c L m n D a i s.mem) (lay : FlagLayout.Layout L m n a)
    (second : Bool) (right : if second then d = p+n*n+n else s.mem 202 = (p:ℤ))
    (dst : s.mem 239 = (d:ℤ)) (low : a.free ≤ p) (endAt : p+n*n ≤ d)
    (live : s.halted = false) (here : Guest.Placed H s.pc (program second s.pc)) :
    ∃ t, Return H (ops second) (width m n d) (ticks second) writes s t ∧
      Registers m n a p d t.mem := by
  have hx := lay.matrix
  have ha := lay.transformation
  have hm : addressBits m ≤ ((window (width m n d)).env 0).width :=
    wide (by unfold width; omega)
  have hn : addressBits n ≤ ((window (width m n d)).env 0).width :=
    wide (by unfold width; omega)
  have hcol := small (m:=m) (n:=n) a.cols (by omega : a.cols ≤ d)
  have hchg := small (m:=m) (n:=n) a.change (by omega : a.change ≤ d)
  have hp := small (m:=m) (n:=n) p (by omega : p ≤ d)
  have hd := small (m:=m) (n:=n) d le_rfl
  have safe : safeBlock (window (width m n d)) (ops second) s.mem := by
    cases second with
    | false =>
      change s.mem 202 = (p:ℤ) at right
      simp [ops,loadOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,
        memoryAddresses,Finsupp.update_apply,hdr.rows,hdr.rank,hdr.cols,hdr.change,dst,
        right,hm,hn,hcol,hchg,hd,hp]
      simp [window]
    | true =>
      change d = p+n*n+n at right
      have sq : (n:ℤ)*n = ((n*n:ℕ):ℤ) := (Nat.cast_mul ..).symm
      have sub : (d:ℤ)-(n:ℤ)*n = ((p+n:ℕ):ℤ) := by omega
      have w₁ := small (m:=m) (n:=n) (n*n) (by omega : n*n ≤ d)
      have w₂ := small (m:=m) (n:=n) (p+n) (by omega : p+n ≤ d)
      have b₁ : bits ((n:ℤ)*n) ≤ ((window (width m n d)).env 0).width := by rw [sq]; exact w₁
      have b₂ : bits ((d:ℤ)-(n:ℤ)*n) ≤ ((window (width m n d)).env 0).width :=
        by rw [sub]; exact w₂
      simp [ops,loadOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,
        memoryAddresses,Finsupp.update_apply,hdr.rows,hdr.rank,hdr.cols,hdr.change,dst,
        hm,hn,hcol,hchg,hd,b₁,b₂]
      simp [window]
  have all : writesIn writes (ops second) s.mem := by
    cases second <;> simp [writesIn,ops,loadOps,Named.Op.lower,writeAddress,mem_writes]
  have cert : Checked (width m n d) (ops second) s.mem (evalBlock (ops second) s.mem) writes :=
    ⟨safe,all,rfl⟩
  obtain ⟨t,mv,eq⟩ := cert.placed (n:=ticks second) (by cases second <;> rfl)
    (by cases second <;> rfl) (by cases second <;> decide) (by cases second <;> rfl) live here
  refine ⟨t,mv,?_⟩
  cases second <;> simp only [Bool.false_eq_true,ite_false,ite_true] at right <;>
    constructor <;> simp [eq,ops,loadOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      hdr.rows,hdr.rank,hdr.cols,hdr.change,dst,right]
  ring

#print axioms program
#print axioms adapter
end CVPRelease.MulSetup
