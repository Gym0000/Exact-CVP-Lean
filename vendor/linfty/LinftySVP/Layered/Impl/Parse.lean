module

public import LinftySVP.Layered.Impl.Kit

@[expose] public section


/-! C0 reads the public tagged basis and produces the root matrix packet.
The input can occupy the register bank, including the compiler's control cell. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parse
open Algorithm Structured Model Kit FasterSVP.GDD26
open scoped Classical

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def bankCells : Finset ℕ := Finset.range 257

def Path (w : Window) (d : Finset ℕ) (t : Text) (m : Memory) (K : ℕ)
    (Q : Memory → Prop) : Prop :=
  ∃ u k, Steps w t m u k ∧ k ≤ K ∧ SameOutside d m u ∧ Q u

theorem Path.ofBlock {w d ops m K Q} (safe : safeBlock w ops m)
    (writes : writesIn d ops m) (paid : ops.length ≤ K) (post : Q (evalBlock ops m)) :
    Path w d (block ops) m K Q :=
  ⟨_,_,Steps.block ops safe,paid,evalBlock_frame writes,post⟩

theorem addrWord (w : Window) {n : ℕ} (hn : n ≤ w.hi) :
    bits (n : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le hn).trans (by simp [Window.env]; omega)

theorem absWord {w : Window} {z : ℤ} {B : ℕ} (h : z.natAbs ≤ B)
    (b : bits (B : ℤ) ≤ (w.env 0).width) : bits z ≤ (w.env 0).width :=
  (Nat.size_le_size h).trans b

theorem ctlInBank : ctl ∈ bankCells := by decide
theorem ctl_eq : ctl = 256 := rfl
theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

/-- Interpret only the actual instructions of a straight-line block. -/
local macro "parse_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [evalBlock,safeBlock,safeOp,writesIn,
    Named.Op.lower,bankAddr,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,bankCells,Finset.mem_range,Finset.mem_Ico,ctl_eq,← Nat.cast_add,
    ← Nat.cast_mul,Int.toNat_natCast, *] <;>
  (repeat' first | apply And.intro | exact True.intro) <;>
  first | assumption | omega | skip)

def copyBase (S : ℕ) := 258+S
def copiedCells (S : ℕ) := Finset.range 257 ∪ Finset.Ico (copyBase S+1) (copyBase S+max 256 S+1)

theorem copyHi (a : Input) : copyBase a.S + max 256 a.S + 1 ≤ (rootWindow a).hi := by
  have b : a.S+2 ≤ (a.n+a.S+2)^2048 :=
    (show a.S+2 ≤ a.n+a.S+2 by omega).trans (Nat.le_self_pow (by decide) _)
  have big : 258 ≤ (a.n+a.S+2)^2048 := by
    calc 258 ≤ (2:ℕ)^9 := by decide
         _ ≤ (a.n+a.S+2)^9 := Nat.pow_le_pow_left (by omega) _
         _ ≤ (a.n+a.S+2)^2048 := Nat.pow_le_pow_right (by omega) (by decide)
  have p : (a.n+a.S+2)^2048 ≤ page a.n a.S := by
    unfold page pageFactor
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have pp : page a.n a.S ≤ (treeDepth a.n+100)*page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  change copyBase a.S + max 256 a.S + 1 ≤ cap a.n a.S
  unfold copyBase cap
  omega

theorem copiedSub {w : Window} {S : ℕ} (hi : copyBase S+max 256 S+1 ≤ w.hi) :
    copiedCells S ⊆ Finset.range w.hi := by
  intro i hs
  simp only [copiedCells,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at hs ⊢
  unfold copyBase at hi hs
  omega

theorem rawRead {a : Input} {m : Memory} (h : holds (raw a) m) {i : ℕ}
    (hi : i < (rootWindow a).hi) : m i = loadBits (encodeBasis a.B) i := by
  change i < cap a.n a.S at hi
  exact holds_read h (fun _ hh => by rw [hh]; simp [Heap.slice,hi])

theorem rawSmall {a : Input} {m : Memory} (h : holds (raw a) m) {i : ℕ}
    (lo : i ≠ 0) (hi : i < (rootWindow a).hi) : (m i).natAbs ≤ 2 := by
  rw [rawRead h hi]
  by_cases hlen : i ≤ a.S
  · let j : Fin a.S := ⟨i-1,by omega⟩
    have e : i = 1+j.val := by dsimp [j]; omega
    rw [e,loadBits_bit (encodeBasis a.B) j]
    split <;> decide
  · have out : i ∉ (loadBits (encodeBasis a.B)).support :=
      fun ha => hlen (Nat.lt_succ_iff.mp (Finset.mem_range.mp (loadBits_support_subset _ ha)))
    rw [Finsupp.notMem_support_iff.mp out]
    decide

theorem headTag (a : Input) : loadBits (encodeBasis a.B) 1 = 2 := by
  have positive := a.valid.1
  have bits : a.n.bits ≠ [] := List.ne_nil_of_length_pos
    ((Preprocessing.NatEncoding.bits_length_pos _).mpr (by omega))
  obtain ⟨b,bs,h⟩ := List.exists_cons_of_ne_nil bits
  have input : encodeBasis a.B = true :: (b :: (Preprocessing.NatEncoding.pairs bs ++
      [false] ++ (encNat a.n ++ (List.ofFn (fun i => encVec (a.B i))).flatten))) := by
    simp [encodeBasis,encBasis,encMat,encNat,h,Preprocessing.NatEncoding.pairs,List.append_assoc]
  simpa [input] using loadBits_bit (encodeBasis a.B) ⟨0,(by (rw [input]; simp))⟩

/-- Cell 1 originally contains the known first marker of the positive row
dimension. Use it as the only writable direct register while saving the bank. -/
def saveReg (r : Fin 256) : Ops :=
  [.const 1 (258+r.val : ℕ),.add 1 0 1,.store 1 r]

def saveText : List (Fin 256) → Text
  | [] => .skip
  | r :: rs => .seq (block (saveReg r)) (saveText rs)

theorem save_one {w : Window} {S : ℕ} {m : Memory} (r : Fin 256) (hr : 2 ≤ r.val)
    (hi : copyBase S+max 256 S+1 ≤ w.hi) (head : m 0 = S)
    (word : bits (m r.val) ≤ (w.env 0).width) :
    let u := evalBlock (saveReg r) m
    Steps w (block (saveReg r)) m u 3 ∧
      SameOutside ({1,copyBase S+r.val} : Finset ℕ) m u ∧
      u (copyBase S+r.val) = m r.val := by
  have pointer : copyBase S+r.val < w.hi := by omega
  have r1 : r.val ≠ 1 := by omega
  have imm := addrWord w (show 258+r.val ≤ w.hi by unfold copyBase at hi; omega)
  have len := addrWord w (show S ≤ w.hi by unfold copyBase at hi; omega)
  have add : (S : ℤ) + (258+(r.val : ℤ)) = ((copyBase S : ℤ)+r.val) := by
    unfold copyBase; push_cast; ring
  have tn : ((S : ℤ) + (258+(r.val : ℤ))).toNat = copyBase S+r.val := by
    unfold copyBase; omega
  have wi : bits (258+(r.val : ℤ)) ≤ (w.env 0).width := by simpa using imm
  have wp : bits ((copyBase S : ℤ)+r.val) ≤ (w.env 0).width := by simpa using addrWord w pointer.le
  have signed : (S : ℤ) + (258+(r.val : ℤ)) < w.hi := by
    unfold copyBase at pointer; omega
  have safe : safeBlock w (saveReg r) m := by
    simp (disch := omega) [saveReg,safeBlock,safeOp,Named.Op.lower,bankAddr,Op.instruction,Op.eval,
      Finsupp.update_apply,memoryAddresses,operands,head,add,r1,wi,len,wp,signed,word]
    repeat' apply And.intro
    all_goals first | assumption | omega
  refine ⟨Steps.block _ safe,evalBlock_frame ?_,?_⟩
  · simp (disch := omega) [saveReg,writesIn,Named.Op.lower,bankAddr,Op.writeAddress,Op.eval,
      Finsupp.update_apply,head,tn]
  · have hh : copyBase S+r.val ≠ 1 := by unfold copyBase; omega
    simp (disch := omega) [saveReg,evalBlock,Named.Op.lower,bankAddr,Op.eval,
      Finsupp.update_apply,head,tn,hh,r1]

theorem save_regs {w : Window} {S : ℕ} {m : Memory}
    (hi : copyBase S+max 256 S+1 ≤ w.hi) (head : m 0 = S)
    (regs : List (Fin 256)) (lower : ∀ r ∈ regs, 2 ≤ r.val)
    (word : ∀ r ∈ regs, bits (m r.val) ≤ (w.env 0).width) (distinct : regs.Nodup) :
    Path w ({1} ∪ (regs.map (fun i => copyBase S+i.val)).toFinset) (saveText regs) m (3*regs.length)
      (fun u => u 0 = S ∧
        (∀ r ∈ regs, u (copyBase S+r.val) = m r.val) ∧
        ∀ i, 2 ≤ i → i ≤ 256 → u i = m i) := by
  induction regs generalizing m with
  | nil =>
    exact ⟨m,0,Steps.skip _ _,by simp,SameOutside.refl _ _,head,by simp,fun _ _ _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨s,hstep,same,value⟩ :
        ∃ u, Steps w (block (saveReg r)) m u 3 ∧
          SameOutside ({1,copyBase S+r.val} : Finset ℕ) m u ∧
          u (copyBase S+r.val) = m r.val := ⟨_,save_one r (lower r (by simp)) hi head (word r (by simp))⟩
    have low (i : ℕ) (h : 2 ≤ i) (hq : i ≤ 256) : s i = m i :=
      same i (by simp [copyBase]; omega)
    have h0 : s 0 = S := (same 0 (by simp [copyBase]; omega)).trans head
    obtain ⟨u,k,rest,hk,frame,hhead,hvalues,hkeep⟩ := ih h0
      (fun i hi' => lower i (by simp [hi']))
      (fun i hi' => low i.val (lower i (by simp [hi'])) i.isLt.le ▸ word i (by simp [hi']))
      distinct.of_cons
    refine ⟨u,3+k,hstep.seq rest,by simp at hk ⊢; omega,?_,hhead,?_,?_⟩
    · refine (same.mono ?_).trans (frame.mono ?_)
      · intro i hi'
        simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,List.map_cons,
          List.toFinset_cons] at hi' ⊢
        tauto
      · intro i hi'
        simp_all
    · intro i hi'
      rcases List.mem_cons.mp hi' with rfl | his
      · rw [frame _ ?_,value]
        intro hh
        simp only [Finset.mem_union,Finset.mem_singleton,List.mem_toFinset,List.mem_map] at hh
        obtain ⟨j,hj,he⟩ := hh.resolve_left (by simp [copyBase]; omega)
        exact (List.nodup_cons.mp distinct).1 ((Fin.ext (Nat.add_left_cancel he) : j = i) ▸ hj)
      · rw [hvalues i his,low _ (lower i (by simp [his])) i.isLt.le]
    · intro i hl hx
      rw [hkeep i hl hx,low i hl hx]

def savedRegs := (List.finRange 256).drop 2

theorem savedRegs_mem (r : Fin 256) : r ∈ savedRegs ↔ 2 ≤ r.val := by
  simp only [savedRegs,List.mem_drop_iff_getElem,List.getElem_finRange]
  constructor
  · rintro ⟨i,_,eq⟩
    have e : 2+i = r.val := congrArg Fin.val eq
    omega
  · intro h
    exact ⟨r.val-2,by simp; omega,Fin.ext (by change 2+(r.val-2) = r.val; omega)⟩

theorem savedRegs_distinct : savedRegs.Nodup :=
  (List.drop_sublist _ _).nodup (List.nodup_finRange _)

def setupCopy : Ops :=
  [.const 2 256,.load 2 2,.const 1 514,.add 1 0 1,.store 1 2,
   .const 1 259,.add 1 0 1,.const 2 2,.store 1 2,
   .const 20 257,.const 21 515,.add 21 0 21,.const 22 256,.sub 22 0 22,.const 23 1]

def copyItem : Ops :=
  [.load 24 20,.store 21 24,.add 20 20 23,.add 21 21 23,.sub 22 22 23]

def relocate : Text :=
  .seq (saveText savedRegs) (.seq (block setupCopy) (.whilePos 22 (block copyItem)))

def copyFootprint (q k : ℕ) := bankCells ∪ Finset.Ico q (q+k)

def copyRegs (p q : ℕ) (left : ℤ) (m : Memory) :=
  m 20 = p ∧ m 21 = q ∧ m 22 = left ∧ m 23 = 1

theorem copyStep {w : Window} {m : Memory} {p q k : ℕ}
    (ready : copyRegs p q (k+1 : ℕ) m) (above : 257 ≤ p) (sep : p < q)
    (room : q+1 ≤ w.hi) (left : k+1 ≤ w.hi) (val : bits (m p) ≤ (w.env 0).width) :
    let u := evalBlock copyItem m
    Steps w (block copyItem) m u 5 ∧ SameOutside (copyFootprint q 1) m u ∧
      copyRegs (p+1) (q+1) k u ∧ u q = m p ∧ u 0 = m 0 := by
  obtain ⟨src,dst,c,one⟩ := ready
  have bh : 257 < w.hi := by omega
  have wp := addrWord w (show p ≤ w.hi by omega)
  have wq := addrWord w (show q ≤ w.hi by omega)
  have wk := addrWord w left
  have w1 : bits 1 ≤ (w.env 0).width := addrWord w (show 1 ≤ w.hi by omega)
  have a20 : 20 ≠ q := by omega
  have a21 : 21 ≠ q := by omega
  have a22 : 22 ≠ q := by omega
  have a23 : 23 ≠ q := by omega
  have a0 : 0 ≠ q := by omega
  have safe : safeBlock w copyItem m := by
    unfold copyItem
    parse_eval
  refine ⟨Steps.block _ safe, evalBlock_frame ?_,?_,?_,?_⟩
  · unfold copyItem copyFootprint
    parse_eval
  · unfold copyRegs copyItem
    parse_eval
  · unfold copyItem
    parse_eval
  · unfold copyItem
    parse_eval

theorem copyLoop {w : Window} {m : Memory} {p q k : ℕ}
    (start : copyRegs p q k m) (above : 257 ≤ p) (sep : p+k ≤ q)
    (room : q+k ≤ w.hi) (word : ∀ i < k, bits (m (p+i)) ≤ (w.env 0).width) :
    Path w (copyFootprint q k) (.whilePos 22 (block copyItem)) m (8*k+3)
      (fun u => u 0 = m 0 ∧ ∀ i < k, u (q+i) = m (p+i)) := by
  induction k generalizing m p q with
  | zero =>
    have bh : 256 < w.hi := by omega
    obtain ⟨_,_,off,_⟩ := start
    have noWord : bits (m 22) ≤ (w.env 0).width := by rw [off]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 22) (by simp [off]) bh noWord,
      by simp,(SameOutside.refl _ _).update (Finset.mem_union_left _ ctlInBank) _,
      by simp [Finsupp.update_apply,ctl_eq]⟩
  | succ k ih =>
    have bh : 256 < w.hi := by omega
    let u := evalBlock copyItem m
    have pos : 0 < m 22 := by rw [start.2.2.1]; positivity
    have wg := addrWord w (show k+1 ≤ w.hi by omega)
    rw [← start.2.2.1] at wg
    obtain ⟨body,frame,done,stored,head⟩ := copyStep (w := w) start above (by omega) (by omega)
      (by omega) (by simpa using word 0 (by omega))
    have next : copyRegs (p+1) (q+1) k (u.update ctl 1) := by
      obtain ⟨a,b,c,d⟩ := done
      simp [u,copyRegs,Finsupp.update_apply,ctl_eq,a,b,c,d]
    have localFrame := frame.update (Finset.mem_union_left _ ctlInBank) 1
    have values (i : ℕ) (hi : i < k) : (u.update ctl 1) (p+1+i) = m (p+1+i) :=
      localFrame _ (by simp [copyFootprint,bankCells]; omega)
    obtain ⟨z,j,loop,hj,keep,hz,hcopy⟩ := ih next (by omega) (by omega) (by omega)
      (fun i hi => by rw [values i hi, Nat.add_assoc]; exact word (1+i) (by omega))
    refine ⟨z,1+5+2+j,Steps.whileMore (r := 22) pos bh wg body loop,by omega,?_,?_,?_⟩
    · refine (localFrame.mono ?_).trans (keep.mono ?_)
      all_goals intro i hi; simp [copyFootprint,bankCells] at hi ⊢; omega
    · simpa [Finsupp.update_apply,ctl_eq, u] using hz.trans
        (show (u.update ctl 1) 0 = m 0 by simpa [Finsupp.update_apply,ctl_eq,u] using head)
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,Nat.add_zero,keep _ ?_,Finsupp.update_apply,ite_eq_right (by rw [ctl_eq]; omega : q ≠ ctl)]
        · exact stored
        · simp [copyFootprint,bankCells]; omega
      | succ i =>
        have e := hcopy i (by omega)
        rw [values i (by omega)] at e
        simpa [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm i 1,Nat.add_comm i 1] using e

def setupCells (S : ℕ) := bankCells ∪ {copyBase S+1,copyBase S+256}

theorem setup_copy {w : Window} {S : ℕ} {m : Memory}
    (hi : copyBase S+max 256 S+1 ≤ w.hi) (head : m 0 = S) (old : bits (m 256) ≤ (w.env 0).width) :
    Path w (setupCells S) (block setupCopy) m 15
      (fun u => u 0 = S ∧ copyRegs 257 (copyBase S+257) ((S : ℤ)-256) u ∧
        u (copyBase S+1) = 2 ∧ u (copyBase S+256) = m 256) := by
  have wide := hi
  unfold copyBase at wide
  have wk (k : ℕ) (hk : k ≤ 515) : bits (k : ℤ) ≤ (w.env 0).width :=
    addrWord w (by omega)
  have wl := addrWord w (show S ≤ w.hi by omega)
  have wd (k : ℕ) (h : k ≤ 257) : bits ((copyBase S : ℤ)+k) ≤ (w.env 0).width :=
    by rw [← Nat.cast_add]; exact addrWord w (by omega)
  have h1 : S+259 = copyBase S+1 := by unfold copyBase; omega
  have h256 : S+514 = copyBase S+256 := by unfold copyBase; omega
  have h257 : S+515 = copyBase S+257 := by unfold copyBase; omega
  have f1 : (S : ℤ)+259 = (copyBase S+1 : ℕ) := by exact_mod_cast h1
  have f256 : (S : ℤ)+514 = (copyBase S+256 : ℕ) := by exact_mod_cast h256
  have f257 : (S : ℤ)+515 = (copyBase S+257 : ℕ) := by exact_mod_cast h257
  have f1' : ((S : ℤ)+259).toNat = copyBase S+1 := by rw [f1,Int.toNat_natCast]
  have f256' : ((S : ℤ)+514).toNat = copyBase S+256 := by rw [f256,Int.toNat_natCast]
  have m1 : copyBase S+1 < w.hi := by omega
  have m256 : copyBase S+256 < w.hi := by omega
  have hbase : 258 ≤ copyBase S := by unfold copyBase; omega
  have w256 : bits 256 ≤ (w.env 0).width := wk 256 (by decide)
  have w514 : bits 514 ≤ (w.env 0).width := wk 514 (by decide)
  have w259 : bits 259 ≤ (w.env 0).width := wk 259 (by decide)
  have w515 : bits 515 ≤ (w.env 0).width := wk 515 (by decide)
  have w2 : bits 2 ≤ (w.env 0).width := wk 2 (by decide)
  have w1 : bits 1 ≤ (w.env 0).width := wk 1 (by decide)
  have wd256 : bits ((copyBase S : ℤ)+256) ≤ (w.env 0).width := wd 256 (by decide)
  have sq : bits ((S : ℤ)+514) ≤ (w.env 0).width := by
    rw [f256,Nat.cast_add]; exact wd 256 (by decide)
  have sr : bits ((S : ℤ)+259) ≤ (w.env 0).width := by
    rw [f1,Nat.cast_add]; exact wd 1 (by decide)
  apply Path.ofBlock (paid := by decide)
  · unfold setupCopy
    parse_eval
  · unfold setupCopy setupCells
    parse_eval
  · unfold setupCopy copyRegs
    parse_eval

theorem tail_copy {w : Window} {S : ℕ} {m : Memory}
    (hi : copyBase S+max 256 S+1 ≤ w.hi)
    (start : copyRegs 257 (copyBase S+257) ((S : ℤ)-256) m)
    (word : ∀ i < S-256, bits (m (257+i)) ≤ (w.env 0).width) :
    Path w (copyFootprint (copyBase S+257) (S-256)) (.whilePos 22 (block copyItem)) m (8*(S-256)+3)
      (fun u => u 0 = m 0 ∧ ∀ i < S-256, u (copyBase S+257+i) = m (257+i)) := by
  have base : 258+S = copyBase S := rfl
  by_cases h : 256 ≤ S
  · have eq : (S:ℤ)-256 = ((S-256 : ℕ) : ℤ) := by omega
    rw [eq] at start
    exact copyLoop start le_rfl (by omega) (by omega) word
  · have bh : 256 < w.hi := by omega
    have off : ¬0 < m 22 := by have := start.2.2.1; omega
    have small : (m 22).natAbs ≤ 256 := by rw [start.2.2.1]; omega
    refine ⟨_,3,Steps.whileDone (r := 22) off bh (absWord small (addrWord w (by omega))),
      by omega,(SameOutside.refl _ _).update (Finset.mem_union_left _ ctlInBank) _,?_⟩
    refine ⟨by simp [Finsupp.update_apply,ctl_eq],?_⟩
    intro i hi'
    omega

open Implementation.PacketParsing (StreamAt tag pairs)

theorem relocate_spec (a : Input) (m : Memory) (rawIn : holds (raw a) m) :
    Path (rootWindow a) (Finset.range (rootWindow a).hi) relocate m (800+8*a.S)
      (fun u => u 0 = a.S ∧ StreamAt u (copyBase a.S+1) (encodeBasis a.B)) := by
  let w := rootWindow a
  let S := a.S
  have hi : copyBase S+max 256 S+1 ≤ w.hi := copyHi a
  have base : copyBase S = 258+S := rfl
  have baseMin : 258 ≤ copyBase S := by rw [base]; omega
  have room0 : 0 < (rootWindow a).hi := by change 0 < w.hi; omega
  have header : m 0 = S := (rawRead rawIn room0).trans (loadBits_header _)
  have small (i : ℕ) (pos : i ≠ 0) (use : i < w.hi) : bits (m i) ≤ (w.env 0).width :=
    absWord (rawSmall rawIn pos use) (addrWord w (by omega : 2 ≤ w.hi))
  obtain ⟨s,k,first,hk,fs,sh,save,low⟩ := save_regs hi header savedRegs
    (fun r hr => (savedRegs_mem r).mp hr)
    (fun r hr => small r.val (by have := (savedRegs_mem r).mp hr; omega) (by have := r.isLt; omega))
    savedRegs_distinct
  have s256 : bits (s 256) ≤ (w.env 0).width := by rw [low 256 (by decide) (by decide)]; exact small 256 (by decide) (by omega)
  obtain ⟨u,l,setup,hl,fu,uh,regs,at1,at256⟩ := setup_copy hi sh s256
  have source (i : ℕ) (h : i < S-256) : u (257+i) = m (257+i) := by
    rw [fu _ (by simp [setupCells,bankCells,base]; omega),
      fs _ (by
        simp only [Finset.mem_union,Finset.mem_singleton,List.mem_toFinset,List.mem_map,not_or]
        refine ⟨by omega,?_⟩
        rintro ⟨r,_,eq⟩
        have := r.isLt
        omega)]
  obtain ⟨z,j,last,hj,fz,zh,bytes⟩ := tail_copy hi regs
    (fun i h => by rw [source i h]; exact small (257+i) (by omega) (by omega))
  have cs : copiedCells S ⊆ Finset.range w.hi := copiedSub hi
  have saveSub : ({1} ∪ (savedRegs.map (fun i => copyBase S+i.val)).toFinset) ⊆ copiedCells S := by
    intro i hi'
    simp only [Finset.mem_union,Finset.mem_singleton,List.mem_toFinset,List.mem_map] at hi'
    rcases hi' with rfl | ⟨r,hr,rfl⟩
    · exact Finset.mem_union_left _ (by decide)
    · have l := (savedRegs_mem r).mp hr; have h := r.isLt
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr (by omega))
  have setupSub : setupCells S ⊆ copiedCells S := by
    intro i hi'
    simp only [setupCells,copiedCells,bankCells,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Ico,Finset.mem_range] at hi' ⊢
    omega
  have tailSub : copyFootprint (copyBase S+257) (S-256) ⊆ copiedCells S := by
    intro i hi'
    simp only [copyFootprint,copiedCells,bankCells,Finset.mem_union,Finset.mem_Ico,Finset.mem_range] at hi' ⊢
    omega
  have rsLen : savedRegs.length = 254 := by simp [savedRegs]
  refine ⟨z,k+(l+j),first.seq (setup.seq last),by omega,
    ((fs.mono saveSub).trans ((fu.mono setupSub).trans (fz.mono tailSub))).mono cs,
    zh.trans uh,?_⟩
  intro i
  have iS : i.val < S := i.isLt
  have addr : 1+i.val < (rootWindow a).hi := by change 1+i.val < w.hi; omega
  have old : m (1+i.val) = tag (encodeBasis a.B)[i] :=
    (rawRead rawIn addr).trans (loadBits_bit _ i)
  have target : copyBase S+1+i.val = copyBase S+(1+i.val) := Nat.add_assoc ..
  rw [target]
  apply Eq.trans _ old
  let d := 1+i.val
  change z (copyBase S+d) = m d
  by_cases tail : 257 ≤ d
  · have id : d-257 < S-256 := by dsimp [d]; omega
    have eq : 257+(d-257) = d := by omega
    have out := (bytes (d-257) id).trans (source (d-257) id)
    simpa only [Nat.add_assoc,eq] using out
  · rw [fz _ (by simp [copyFootprint,bankCells]; omega)]
    by_cases h : d = 1
    · have addr1 : 1 < (rootWindow a).hi := by change 1 < w.hi; omega
      rw [h,at1,rawRead rawIn addr1,headTag a]
    · by_cases hc : d = 256
      · rw [hc,at256,low 256 (by decide) (by decide)]
      · let r : Fin 256 := ⟨d,by omega⟩
        rw [fu _ (by simp [setupCells,bankCells]; omega)]
        exact save r ((savedRegs_mem r).mpr (by change 2 ≤ d; dsimp [d]; omega))

theorem StreamAt.keep {m u : Memory} {p : ℕ} {bs : List Bool} {d : Finset ℕ}
    (read : StreamAt m p bs) (same : SameOutside d m u)
    (outside : ∀ i < bs.length, p+i ∉ d) : StreamAt u p bs := by
  intro i
  rw [same _ (outside i.val i.isLt)]
  exact read i

def natCells : Finset ℕ := {1,2,3,7,8,256}

theorem wordTwo {w : Window} (hi : 256 < w.hi) : bits (2 : ℤ) ≤ (w.env 0).width :=
  addrWord w (n := 2) (by omega)

theorem tag_bits (b : Bool) : (tag b).natAbs ≤ 2 := by cases b <;> decide

def startNat : Ops := [.const 2 0,.const 7 1,.load 3 1,.sub 3 3 4]

def nextBit : Ops :=
  [.add 1 1 4,.load 8 1,.sub 8 8 4,.mul 8 8 7,.add 2 2 8,.mul 7 7 5,
   .add 1 1 4,.load 3 1,.sub 3 3 4]

def endNat : Ops := [.add 1 1 4]

def takeNat : Text :=
  .seq (block startNat) (.seq (.whilePos 3 (block nextBit)) (block endNat))

def marker (bs : List Bool) : Bool := !bs.isEmpty

theorem markerStream {m : Memory} {p : ℕ} {bs tail : List Bool}
    (stream : StreamAt m p (pairs bs ++ false :: tail)) : m p = tag (marker bs) := by
  cases bs <;> exact stream.head

def NatState (p acc exp : ℕ) (bs : List Bool) (m : Memory) : Prop :=
  m 1 = p ∧ m 2 = acc ∧ m 3 = tag (marker bs)-1 ∧
  m 4 = 1 ∧ m 5 = 2 ∧ m 7 = ((2^exp : ℕ) : ℤ)

theorem init_nat {w : Window} {m : Memory} {p : ℕ} {bs tail : List Bool}
    (cur : m 1 = p) (one : m 4 = 1) (two : m 5 = 2) (lo : 257 ≤ p) (hi : p < w.hi)
    (stream : StreamAt m p (pairs bs ++ false :: tail)) :
    Path w natCells (block startNat) m 4 (NatState p 0 0 bs) := by
  have wp := addrWord w hi.le
  have h := markerStream stream
  have wt := absWord (tag_bits (marker bs)) (wordTwo (w := w) (by omega))
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := by exact Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have p2 : p ≠ 2 := by omega
  have p7 : p ≠ 7 := by omega
  apply Path.ofBlock (paid := by decide)
  · unfold startNat
    parse_eval
  · unfold startNat natCells
    parse_eval
  · unfold startNat NatState
    parse_eval

def binaryDigit (b : Bool) : ℕ := if b then 1 else 0

theorem tag_sub_one (b : Bool) : tag b - 1 = (binaryDigit b : ℤ) := by
  cases b <;> rfl

theorem binaryDigit_le (b : Bool) : binaryDigit b ≤ 1 := by cases b <;> decide

theorem expWord {w : Window} {x S : ℕ} (hx : x ≤ 2^S)
    (space : S+1 ≤ (w.env 0).width) : bits (x : ℤ) ≤ (w.env 0).width :=
  ((Nat.size_le_size hx).trans_eq Nat.size_pow).trans space

theorem step_nat {w : Window} {m : Memory} {p a e T : ℕ} {b : Bool} {bs tail : List Bool}
    (input : NatState p a e (b::bs) m) (lo : 257 ≤ p) (hi : p+2 < w.hi)
    (space : T+1 ≤ (w.env 0).width) (eT : e ≤ T) (small : a < 2^e)
    (stream : StreamAt m p (pairs (b::bs) ++ false :: tail)) :
    Path w natCells (block nextBit) m 9 (NatState (p+2) (a+binaryDigit b*2^e) (e+1) bs) := by
  obtain ⟨cp,acc,g,one,two,power⟩ := input
  have digitRead : m (p+1) = tag b := stream.tail.head
  have markerRead : m (p+2) = tag (marker bs) := by
    simpa only [Nat.add_assoc] using markerStream stream.tail.tail
  have addr (i : ℕ) (h : i ≤ 2) : bits ((p : ℤ)+i) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]; exact addrWord w (by omega)
  have tag1 := absWord (tag_bits b) (wordTwo (w := w) (by omega))
  have tag2 := absWord (tag_bits (marker bs)) (wordTwo (w := w) (by omega))
  have twoW := wordTwo (w := w) (by omega)
  have oneW : bits (1 : ℤ) ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have powB := Nat.pow_le_pow_right (by decide : 0 < 2) eT
  have powerW := expWord powB space
  have accW := expWord (small.le.trans powB) space
  have digitW := addrWord w ((binaryDigit_le b).trans (by omega))
  have mulW := expWord ((Nat.mul_le_mul_right (2^e) (binaryDigit_le b)).trans (by simpa using powB)) space
  have wp : bits (p : ℤ) ≤ (w.env 0).width := addrWord w (by omega)
  have p1 : bits ((p : ℤ)+1) ≤ (w.env 0).width := addr 1 (by decide)
  have p2 : bits ((p : ℤ)+2) ≤ (w.env 0).width := addr 2 (by decide)
  have p0 : p ≠ 0 := by omega
  have disjoint1 (j : ℕ) (hj : j ≤ 8) : p+1 ≠ j := by omega
  have disjoint2 (j : ℕ) (hj : j ≤ 8) : p+2 ≠ j := by omega
  have digitEq := tag_sub_one b
  have mulW' : bits ((binaryDigit b : ℤ)*((2^e : ℕ) : ℤ)) ≤ (w.env 0).width := by
    exact_mod_cast mulW
  have t1 : ((p : ℤ)+1).toNat = p+1 := by omega
  have t2 : ((p : ℤ)+1+1).toNat = p+2 := by omega
  have t2' : ((p : ℤ)+2).toNat = p+2 := by omega
  have t2'' : (2+(p : ℤ)).toNat = p+2 := by omega
  have x1 : (p : ℤ)+1+1 = (p : ℤ)+2 := by omega
  have p2' : bits (2+(p : ℤ)) ≤ (w.env 0).width := by simpa [add_comm] using p2
  apply Path.ofBlock (paid := by decide)
  · unfold nextBit
    parse_eval
  · unfold nextBit natCells
    parse_eval
  · unfold NatState nextBit
    have ne0 : p+2 ≠ 1 := disjoint2 1 (by decide)
    have ne1 : p+2 ≠ 2 := disjoint2 2 (by decide)
    have ne2 : p+2 ≠ 7 := disjoint2 7 (by decide)
    have ne3 : p+2 ≠ 8 := disjoint2 8 (by decide)
    have ne5 : p ≠ 5 := by omega
    have ne6 : p ≠ 6 := by omega
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals simp [evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,
      cp,acc,one,two,power,p0,t1,t2,t2',t2'',x1,ne0,ne1,ne2,ne3,ne5,ne6,digitRead,markerRead,digitEq]
    all_goals first | (rw [pow_succ]; ring) | ring

theorem nat_loop {w : Window} {m : Memory} {p a e T : ℕ} {bs tail : List Bool}
    (state : NatState p a e bs m) (lo : 257 ≤ p)
    (hi : p+(pairs bs ++ false :: tail).length ≤ w.hi)
    (space : T+1 ≤ (w.env 0).width) (hb : e+bs.length ≤ T) (small : a < 2^e)
    (stream : StreamAt m p (pairs bs ++ false :: tail)) :
    Path w natCells (.whilePos 3 (block nextBit)) m (12*bs.length+3)
      (fun u => u 1 = (p+2*bs.length : ℕ) ∧
        u 2 = (a+2^e*bitsToNat bs : ℕ)) := by
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; simp at hi; omega
  induction bs generalizing m p a e with
  | nil =>
    have g0 : m 3 = 0 := by simpa [marker,tag] using state.2.2.1
    have gW : bits (m 3) ≤ (w.env 0).width := by rw [g0]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 3) (by simp [g0]) ctlHi gW,by simp,
      (SameOutside.refl _ _).update (by decide) _,?_⟩
    simp [Finsupp.update_apply,ctl_eq,state.1,state.2.1,bitsToNat]
  | cons b bs ih =>
    have nextHi : p+2 < w.hi := by simp [pairs,Preprocessing.NatEncoding.pairs_length] at hi; omega
    obtain ⟨u,k,body,hk,frame,next⟩ := step_nat (w := w) state lo nextHi space (by simp at hb; omega) small stream
    have updated : NatState (p+2) (a+binaryDigit b*2^e) (e+1) bs (u.update ctl 1) := by
      obtain ⟨a,b,c,d,f,j⟩ := next
      simp [NatState,Finsupp.update_apply,ctl_eq,a,b,c,d,f,j]
    have small' : a+binaryDigit b*2^e < 2^(e+1) := by
      rw [pow_succ]
      have v := Nat.mul_le_mul_right (2^e) (binaryDigit_le b)
      omega
    have short : p+2+(pairs bs ++ false :: tail).length ≤ w.hi := by
      simp [pairs,Preprocessing.NatEncoding.pairs_length] at hi ⊢
      omega
    have left0 : StreamAt m (p+2) (pairs bs ++ false :: tail) := by
      change StreamAt m p (true::b::(pairs bs ++ false :: tail)) at stream
      simpa only [Nat.add_assoc] using stream.tail.tail
    have left : StreamAt (u.update ctl 1) (p+2) (pairs bs ++ false :: tail) :=
      StreamAt.keep left0 (frame.update (by decide) _) (by
        intro i _
        simp [natCells]
        omega)
    obtain ⟨z,l,rest,hl,keep,ptr,ans⟩ := ih updated (by omega) short (by simp at hb; omega) small' left
    have g1 : m 3 = 1 := by simpa [marker,tag] using state.2.2.1
    have gW : bits (m 3) ≤ (w.env 0).width := by
      rw [g1]
      exact addrWord w (n := 1) (by rw [ctl_eq] at ctlHi; omega)
    refine ⟨z,1+k+2+l,Steps.whileMore (r := 3) (by simp [g1]) ctlHi
      gW body rest,by simp; omega,
      (frame.update (by decide) _).trans keep,?_,?_⟩
    · rw [show p+2+2*bs.length = p+2*(bs.length+1) by omega] at ptr
      exact ptr
    · have num : a+binaryDigit b*2^e+2^(e+1)*bitsToNat bs = a+2^e*bitsToNat (b::bs) := by
        cases b <;> simp [binaryDigit,bitsToNat,pow_succ] <;> ring
      rwa [num] at ans

theorem nat_field {w : Window} {m : Memory} {p v T : ℕ} {tail : List Bool}
    (cursor : m 1 = p) (one : m 4 = 1) (two : m 5 = 2) (lo : 257 ≤ p)
    (room : p+((encNat v) ++ tail).length ≤ w.hi)
    (space : T+1 ≤ (w.env 0).width) (limit : v.bits.length ≤ T)
    (read : StreamAt m p (encNat v ++ tail)) :
    Path w natCells takeNat m (12*v.bits.length+8)
      (fun u => u 1 = (p+(encNat v).length : ℕ) ∧ u 2 = v) := by
  have read' : StreamAt m p (pairs v.bits ++ false :: tail) := by
    rw [Preprocessing.NatEncoding.encNat_eq,List.append_assoc] at read
    exact read
  have room' : p+(pairs v.bits ++ false :: tail).length ≤ w.hi := by
    rw [Preprocessing.NatEncoding.encNat_eq,List.append_assoc] at room
    exact room
  have hi : p < w.hi := by simp [Preprocessing.NatEncoding.encNat_length] at room; omega
  obtain ⟨u,k,start,hk,fs,state⟩ := init_nat (w := w) cursor one two lo hi read'
  have readU := StreamAt.keep read' fs (by intro i _; simp [natCells]; omega)
  obtain ⟨z,j,loop,hj,fl,cp,val⟩ := nat_loop state lo room' space (by simpa using limit) (by decide) readU
  have zn : z 2 = v := by simpa [bitsToNat_bits] using val
  have z4 : z 4 = 1 := ((fs.trans fl) 4 (by decide)).trans one
  let q := p+2*v.bits.length
  have qhi : q < w.hi := by dsimp [q]; simp [pairs] at room'; omega
  have qw := addrWord w qhi.le
  have oneW : bits (1:ℤ) ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have ctlHi : 257 ≤ w.hi := by omega
  refine ⟨_,k+(j+1),start.seq (loop.seq (Steps.block _ (by (unfold endNat; parse_eval)))),by omega,
    fs.trans (fl.trans (evalBlock_frame (by (unfold endNat natCells; parse_eval)))),?_⟩
  dsimp only [endNat]
  constructor
  · simp [evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,cp,z4,
      Preprocessing.NatEncoding.encNat_length,q]
    ring
  · simp [evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,zn]

open Implementation.MatrixParsing (matrixValues encoded)

/- The window is implicit on the public input. Compute its exact high address
from the parsed dimension and original stream length before publishing it. -/
end LinftySVP.Layered.Main.Impl.Parse
