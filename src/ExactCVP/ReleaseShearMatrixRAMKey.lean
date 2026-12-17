import ExactCVP.ReleaseShearMatrixRAMClients

/-! # Using the 0/1 lift directly in KeyRow -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

variable {a : Request} {W : Window} {s u : Memory}

variable {q r : ℕ} {x : Fin a.n → ℤ}

/-- No permutation or conversion of data is needed between the two programs. -/
def keyRequest (a : Request) (q r : ℕ) (x : Fin a.n → ℤ) : KeyRow.Request :=
  ⟨a.d,a.m,a.J,x,a.M,q,a.lift,r⟩

theorem Output.key_words (o : Output a s) (q r : ℕ) (x : Fin a.n → ℤ) :
    WordsAt s (keyRequest a q r x).mat (zm (KeyRow.liftMatrix (keyRequest a q r x))) :=
  o.words.binary

theorem Output.shear_data (o : Output a s) {p : ShearRAM.Pointers} {i : Fin a.n}
    {row : Fin a.n → ℤ} {b : ℤ} (eq : p.matrix = a.mat)
    (dim : s 210 = (a.n : ℤ)) (base : s 214 = (p.matrix : ℤ))
    (line : WordsAt s p.line (vw row)) (target : s p.target = b) :
    ShearRAM.Data p ⟨i,row,b,Shear.T a.M a.J⟩ s :=
  ⟨dim,base,line,target,eq.symm ▸ o.words.matrix⟩

def keyOps : Ops :=
  [.mul r[213] r[217] r[22], .mul r[214] r[216] r[22], .mul r[215] r[218] r[22]]

def keyText : Text := .seq text (.seq (block keyOps) KeyRow.text)

def keyWrites (a : Request) (q r : ℕ) (x : Fin a.n → ℤ) :=
  writes a ∪ (argsSet ∪ KeyRow.writes (keyRequest a q r x))

def keyTicks (a : Request) := ticks a + (3 + KeyRow.budget a.n a.m a.J)

theorem key_setup (l : Layout a W) (h : Ready a s) (o : Output a s)
    (v : Vector a q r x s) (high : 256 < q) (endq : q ≤ W.hi) (endr : r ≤ W.hi) :
    ∃ u, ExactRun W (block keyOps) s u 3 argsSet ∧ KeyRow.Encoded (keyRequest a q r x) u := by
  have room := l.room
  have w1 : bits (s 22) ≤ (W.env 0).width := h.one ▸ l.one
  have wb : bits (s 216) ≤ (W.env 0).width := h.lift ▸ address_word
    ((Nat.le_add_right ..).trans l.liftEnd)
  have wq : bits (s 217) ≤ (W.env 0).width := v.src ▸ address_word endq
  have wr : bits (s 218) ≤ (W.env 0).width := v.dst ▸ address_word endr
  have safe : safeBlock W keyOps s := by
    simp [keyOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,w1,wb,wq,wr]
    omega
  have wrt : writesIn argsSet keyOps s := by
    simp [keyOps,writesIn,Named.Op.lower,writeAddress,argsSet]
  have tr := ExactRun.ofBlock keyOps safe wrt
  refine ⟨_,tr,?_,?_,(o.preserve l tr.frame).key_words q r x⟩
  · simp [KeyRow.header,keyRequest,wordsAt_cons,wordsAt_nil,keyOps,evalBlock,Named.Op.lower,
      eval,Finsupp.update_apply,h.dim,h.cols,h.level,h.one,h.lift,v.src,v.dst]
  · exact Edge.rowAt_iff_words.mp (fun i => (untouched high tr.frame i.val).trans (v.data i))

theorem key_runs (l : Layout a W) (h : Input a s)
    (lay : KeyRow.Layout (keyRequest a q r x) W) (v : Saved a q r x s) :
    Runs W keyText s (keyTicks a) (keyWrites a q r x) (fun u =>
      WordsAt u r (vw (RouteKey.vectorKey a.M (Shear.order a.d a.m) a.J x)) ∧
      KeyRow.Encoded (keyRequest a q r x) u) := by
  apply (runs l h).seq
  intro u _ out
  obtain ⟨y,step,encoded⟩ := key_setup l out.ready out.output (v.after l out) v.high
    ((Nat.le_add_right q a.n).trans lay.srcEnd) ((Nat.le_add_right r a.n).trans lay.dstEnd)
  apply (step.runs (post := KeyRow.Encoded (keyRequest a q r x)) encoded).seq
  intro t _ ht
  exact (KeyRow.keyRow_words lay ht).result fun _ _ done => ⟨done.1,done.2.1⟩

theorem image_clean : coinFree (lowered imageText) = true := rfl
theorem key_clean : coinFree (lowered keyText) = true := rfl
theorem image_size : (lowered imageText).size = 110 := rfl
theorem key_size : (lowered keyText).size = 155 := rfl

end CVPRelease.ShearMatrixRAM

