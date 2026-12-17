import ExactCVP.ReleaseShearMatrixRAMPower

/-! # Descending scans with a pointwise frame -/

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

variable {n k : ℕ}

def slots (p q : ℕ) : Finset ℕ := insert p (insert q work)

theorem mem_slots {p q i : ℕ} : i ∈ slots p q ↔ i = p ∨ i = q ∨ i ∈ work := by
  simp only [slots, Finset.mem_insert]

theorem slots_sub {p q : ℕ} (hp : p ∈ buffers a) (hq : q ∈ buffers a) :
    slots p q ⊆ scanWrites a := by
  intro i hi
  rw [mem_slots] at hi
  rcases hi with rfl | rfl | hi
  · exact Finset.mem_union_right _ hp
  · exact Finset.mem_union_right _ hq
  · exact Finset.mem_union_left _ hi

theorem work_slots (p q : ℕ) : work ⊆ slots p q :=
  fun _ h => mem_slots.mpr (.inr (.inr h))

theorem high_free {p : ℕ} (h : 256 < p) : p ∉ work := by rw [mem_work]; omega

def startOps (r : Fin 256) : Ops := [.mul r[30] r r[22]]
def decOps : Ops := [.sub r[30] r[30] r[22]]

def scan (r : Fin 256) (body : Text) : Text :=
  .seq (block (startOps r)) (.whilePos r[30] (.seq (block decOps) body))

def scanLog {n : ℕ} (f : Fin n → Log) : Log :=
  idle 1 ++ Edge.loopLog (fun i => idle 1 ++ f i) n le_rfl

def scanTicks (n k : ℕ) := 1 + (n*(1+k+3)+3)

theorem count_scan {test : Option Access → Bool} (h : test none = false)
    {c : ℕ} {f : Fin n → Log} (each : ∀ i, (f i).countP test = c) :
    (scanLog f).countP test = n*c := by
  rw [scanLog, List.countP_append, count_idle h, zero_add]
  exact count_loop h (fun i => by rw [List.countP_append, count_idle h, each, zero_add]) _ _

theorem start_run (l : Layout a W) (r : Fin 256) (h : Ready a s)
    (limit : n ≤ W.hi) (len : s r.val = (n : ℤ)) :
    ∃ u, Trace W (block (startOps r)) s u 1 work (idle 1) ∧ u 30 = (n : ℤ) := by
  have room := l.room
  have reg := r.isLt
  have wd : bits (s r.val) ≤ (W.env 0).width := len ▸ address_word limit
  have one : bits (s 22) ≤ (W.env 0).width := by rw [h.one]; exact l.one
  have safe : safeBlock W (startOps r) s := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, instruction, memoryAddresses,
      operands, wd, one]
    omega
  have wr : writesIn work (startOps r) s := by
    simp [startOps, writesIn, Named.Op.lower, writeAddress, mem_work]
  refine ⟨_,Trace.ofOps _ safe wr (by rfl),?_⟩
  simp [startOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.one, len]

theorem dec_run (l : Layout a W) (h : Ready a s) (limit : n < W.hi)
    (cnt : s 30 = ((n+1 : ℕ) : ℤ)) :
    ∃ u, Trace W (block decOps) s u 1 work (idle 1) ∧ u 30 = (n : ℤ) := by
  have room := l.room
  have wd : bits (s 30) ≤ (W.env 0).width := cnt ▸ address_word limit
  have one : bits (s 22) ≤ (W.env 0).width := by rw [h.one]; exact l.one
  have safe : safeBlock W decOps s := by
    simp [decOps, safeBlock, safeOp, Named.Op.lower, instruction, memoryAddresses, operands, wd, one]
    omega
  have wr : writesIn work decOps s := by simp [decOps, writesIn, Named.Op.lower, writeAddress, mem_work]
  refine ⟨_,Trace.ofOps _ safe wr (by rfl),?_⟩
  simp [decOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.one, cnt]

/-- A single store is represented by identical destinations. -/
structure Plan (n : ℕ) where
  p : Fin n → ℕ
  q : Fin n → ℕ
  value : Fin n → ℤ

structure Legal (a : Request) (b : Plan n) : Prop where
  left : ∀ i, b.p i ∈ buffers a
  right : ∀ i, b.q i ∈ buffers a
  apart : ∀ i j, i ≠ j → b.p i ≠ b.p j ∧ b.p i ≠ b.q j ∧ b.q i ≠ b.p j ∧ b.q i ≠ b.q j

structure Effect (b : Plan n) (s u : Memory) (j : ℕ) : Prop where
  done : ∀ i, j ≤ i.val → u (b.p i) = b.value i ∧ u (b.q i) = b.value i
  keep : ∀ p, 256 < p → (∀ i, p ≠ b.p i ∧ p ≠ b.q i) → u p = s p

variable {b : Plan n}

theorem Effect.advance {v : Memory} {i : Fin n} (l : Layout a W) (ok : Legal a b)
    (e : Effect b s u (i.val+1)) (fr : SameOutside (slots (b.p i) (b.q i)) u v)
    (out : v (b.p i) = b.value i ∧ v (b.q i) = b.value i) :
    Effect b s v i.val := by
  constructor
  · intro j hj
    by_cases eq : j = i
    · exact eq.symm ▸ out
    obtain ⟨pp,pq,qp,qq⟩ := ok.apart j i eq
    obtain ⟨vp,vq⟩ := e.done j (by omega)
    exact ⟨(fr _ (by rw [mem_slots]; exact not_or.mpr ⟨pp,not_or.mpr
      ⟨pq,high_free (l.high (ok.left _))⟩⟩)).trans vp,
      (fr _ (by rw [mem_slots]; exact not_or.mpr ⟨qp,not_or.mpr
      ⟨qq,high_free (l.high (ok.right _))⟩⟩)).trans vq⟩
  · intro p hi avoid
    exact (fr _ (by rw [mem_slots]; exact not_or.mpr ⟨(avoid i).1,
      not_or.mpr ⟨(avoid i).2,high_free hi⟩⟩)).trans (e.keep p hi avoid)

/-- One iteration receives the actual index after decrement, starting
with the last cell. No assumption about the unvisited cells is used. -/
theorem scan_run (l : Layout a W) (h : Ready a s) (ok : Legal a b)
    (r : Fin 256) (bound : n ≤ W.hi) (init : s r.val = (n : ℤ))
    {body : Text} {f : Fin n → Log} (len : ∀ i, (f i).length = k)
    (step : ∀ (i : Fin n) v, Ready a v → v 30 = (i.val : ℤ) →
      ∃ z, Trace W body v z k (slots (b.p i) (b.q i)) (f i) ∧
        z 30 = (i.val : ℤ) ∧ z (b.p i) = b.value i ∧ z (b.q i) = b.value i) :
    ∃ u, Trace W (scan r body) s u (scanTicks n k) (writes a) (scanLog f) (n+1) ∧
      Ready a u ∧ Effect b s u 0 := by
  let I := fun (j : ℕ) v => Ready a v ∧ v 30 = (j : ℤ) ∧ Effect b s v j
  have sub : work ⊆ scanWrites a := Finset.subset_union_left
  have ctrl : ctl ∈ work := by decide
  obtain ⟨u,start,cnt⟩ := start_run l r h bound init
  have first : I n u := ⟨h.frame l (start.frame.mono sub),cnt,
    fun i hi => False.elim (Nat.not_le.mpr i.isLt hi),fun p hi _ => start.frame p (high_free hi)⟩
  have stable : ∀ j v, I j v → I j (v.update ctl 1) := by
    rintro j v ⟨hv,c,e⟩
    have fr := (SameOutside.refl work v).update ctrl 1
    refine ⟨hv.frame l (fr.mono sub),by simpa [Finsupp.update_apply, show ctl = 256 from rfl] using c,
      ?_, fun p hi avoid => (fr _ (high_free hi)).trans (e.keep _ hi avoid)⟩
    intro i hi
    have hit := e.done i hi
    exact ⟨(fr _ (high_free (l.high (ok.left _)))).trans hit.1,
      (fr _ (high_free (l.high (ok.right _)))).trans hit.2⟩
  obtain ⟨z,path,hz,_,done⟩ := Trace.countdown (r := r[30]) (I := I)
    (k := 1+k) (b := .seq (block decOps) body) (f := fun i => idle 1 ++ f i)
    l.room (sub ctrl) (fun _ hi => address_word (hi.trans bound))
    (fun i => by rw [List.length_append, len]; rfl) (fun _ _ g => g.2.1) stable
    (by
      rintro i v ⟨hv,c,e⟩
      obtain ⟨y,d,idx⟩ := dec_run l hv (i.isLt.trans_le bound) c
      obtain ⟨z,tr,cz,hit⟩ := step i y (hv.frame l (d.frame.mono sub)) idx
      have part := (d.enlarge (work_slots _ _)).seq tr
      have full := part.enlarge (slots_sub (ok.left i) (ok.right i))
      exact ⟨z,full,hv.frame l full.frame,cz,e.advance l ok part.frame hit⟩) first
  have full := ((start.enlarge sub).seq path).enlarge scan_sub
  rw [Nat.zero_add] at full
  exact ⟨z,full,hz,done⟩

end CVPRelease.ShearMatrixRAM

