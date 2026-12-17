import ExactCVP.ReleaseAuxFinishCaller

/-! Per-tick observations of the actual indirect instructions. These
logs are proof objects and never appear in the machine state. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open Edge (Observed Log)
open Chunks (Access blockLog indirect Follows)
open LinftySVP.Algorithm.Structured (Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)

def journal (f : ℕ → Access) : ℕ → Log
  | 0 => []
  | n+1 => journal f n ++ [none,none,some (f n)]

theorem journal_length (f : ℕ → Access) (n : ℕ) : (journal f n).length = n*3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [journal,List.length_append,ih,Nat.succ_mul]; rfl

theorem journal_at {f : ℕ → Access} {i n : ℕ} (lt : i < n) :
    (journal f n)[i*3+2]? = some (some (f i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [journal]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | lt
    · rw [List.getElem?_append_right (by rw [journal_length];omega),journal_length,
        Nat.add_sub_cancel_left]; rfl
    · rw [List.getElem?_append_left (by rw [journal_length];omega)]
      exact ih lt

variable {s : Memory} {W : Window} {n F i m l : ℕ} {D : Problem m l}

private theorem series_observed {f : ℕ → Ops} {g : ℕ → Access} {dst : ℕ}
    (one : ∀ i < 8, ∀ u, SameOutside (touched dst i) s u →
      ExactRun W (block (f i)) u (evalBlock (f i) u) 3 {20,dst+i} ∧
      Observed (block (f i)) u [none,none,some (g i)]) (hn : n ≤ 8) :
    ExactRun W (series f n) s (effects f s n) (n*3) (touched dst n) ∧
    Observed (series f n) s (journal g n) := by
  induction n with
  | zero => exact ⟨ExactRun.ofBlock [] trivial trivial, Observed.ops [] (by simp) rfl⟩
  | succ n ih =>
    obtain ⟨pre,obs⟩ := ih (by omega)
    obtain ⟨last,access⟩ := one n hn _ pre.frame
    rw [Nat.succ_mul]
    refine ⟨(TabAllocate.ExactRun.join pre last).enlarge ?_,
      obs.seq pre (journal_length ..) access⟩
    intro q
    simp only [touched,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg]
    omega

def stores (F : ℕ) (s : Memory) := journal (fun i => .write (F+i) (s (140+i))) 8
def loads (F : ℕ) (s : Memory) := journal (fun i => .read (F+i) (s (F+i))) 8

theorem observed_save (high : 257 ≤ F) (endp : F+8 ≤ W.hi) (ptr : s 113 = (F : ℤ))
    (fit : ∀ i < 8, bits (s (140+i)) ≤ (W.env 0).width) :
    Observed save s (stores F s) := by
  refine (series_observed (W := W) (dst := F) (f := put)
    (g := fun i => .write (F+i) (s (140+i))) ?_ le_rfl).2
  intro i hi u fr
  have p := (fr 113 (by simp only [touched,Finset.mem_insert,mem_rg]; omega)).trans ptr
  have src := fr (140+i) (by simp only [touched,Finset.mem_insert,mem_rg]; omega)
  have path := put_exact high endp hi p (by rw [src];exact fit i hi)
  refine ⟨path.1.toExactRun, Observed.ops (put i) (by simp [put,lower]) ?_⟩
  have reg : (port i).val = 140+i := Nat.mod_eq_of_lt (by omega)
  have nat : ((F : ℤ)+i).toNat = F+i := by omega
  simp [put,blockLog,lower,Op.instruction,Op.eval,indirect,Finsupp.update_apply,
    reg,p,src,nat,show 140+i ≠ 20 by omega]

theorem observed_restore (high : 257 ≤ F) (endp : F+8 ≤ W.hi) (ptr : s 118 = ((F+8 : ℕ) : ℤ))
    (fit : ∀ i < 8, bits (s (F+i)) ≤ (W.env 0).width) :
    Observed restore s (loads F s) := by
  refine (series_observed (W := W) (dst := 140) (f := get)
    (g := fun i => .read (F+i) (s (F+i))) ?_ le_rfl).2
  intro i hi u fr
  have p := (fr 118 (by simp only [touched,Finset.mem_insert,mem_rg];omega)).trans ptr
  have src := fr (F+i) (by simp only [touched,Finset.mem_insert,mem_rg];omega)
  have path := get_exact high endp hi p (by rw [src];exact fit i hi)
  refine ⟨path.1.toExactRun, Observed.ops (get i) (by simp [get,lower]) ?_⟩
  have eq : ((F : ℤ)+8-↑(8-i : ℕ)).toNat = F+i := by omega
  simp [get,blockLog,lower,Op.instruction,Op.eval,indirect,Finsupp.update_apply,
    p,src,eq,show F+i ≠ 20 by omega]

variable {P : Program} {a b : State}

theorem save_boundary (h : Input D F i a.mem) (live : a.halted = false)
    (site : At P a.pc (initProgram a.pc)) :
    Follows P a (stores F a.mem ++ List.replicate 10 none) ∧
    ∃ u, run P 24 a = PMF.pure u ∧ u.pc = a.pc+24 ∧ u.halted = false ∧
      u.mem 146 = D.c.b ∧ u.mem 113 = (F : ℤ) ∧ WordsAt u.mem F D.fields ∧
      SameOutside (touched F 8) a.mem u.mem ∧ DenomRAM.Billed P a u 24 := by
  let W := initWindow F l i (D.width [])
  have hi := h.src.high
  have stride : addressBits l ≤ (W.env 0).width := by
    simp only [W,initWindow,Window.env,TabSelect.digits_eq]
    change l.size ≤ _
    omega
  have data : D.width [] ≤ (W.env 0).width := by
    simp only [W,initWindow,Window.env]
    omega
  have bank := Problem.bank_iff.mp h.bank
  have fit := Problem.fields_fit h.src bank (W := W) (Nat.le_add_right ..) stride
    (TabSelect.bounds_data D.c D.X D.y []) data
  obtain ⟨path,cp⟩ := save_exact (W := W) (by omega) le_rfl h.ptr fit
  have obs := observed_save (W := W) (by omega) le_rfl h.ptr fit
  have log := obs.seq path.toExactRun (journal_length _ 8)
    (Observed.ops repack (l := List.replicate 10 none) (by simp [repack,lower]) rfl)
  obtain ⟨u,pre,mem⟩ := TabSelect.segment_exact path.toExactRun le_rfl live site.first le_rfl
  have fr := pre.actual.frame
  refine ⟨log P a rfl live site,u,pre.span.run,pre.pc,pre.live,?_,?_,?_,fr,
    QueryRAM.billed pre.actual save_clean live site.first pre.span.run pre.live⟩
  · exact (fr 146 (by simp only [touched,Finset.mem_insert,mem_rg];omega)).trans h.bank.numerator
  · exact (fr 113 (by simp only [touched,Finset.mem_insert,mem_rg];omega)).trans h.ptr
  · rw [mem]; exact Problem.copy_fields bank cp

/-- No size premise on metadata is needed to identify the observed reads. -/
theorem restore_reads {t : Batch} {step : ℕ} {old : Memory} {xs : List t.Row}
    (r : ForestLoop.Ready t old step 0 xs a) (site : At P a.pc (program a.pc)) :
    Follows P a (loads (t.base-8) a.mem) := by
  let f (i : Fin 8) := bits (a.mem (t.base-8 + i.val))
  let W : Window := ⟨258,t.base,Finset.univ.sup f,by decide⟩
  have high := r.high
  have eq : t.base-8+8 = t.base := by omega
  refine observed_restore (W := W) (by omega : 257 ≤ t.base-8) eq.le
    (by rw [eq];exact r.control.ptr) ?_ P a rfl r.live site.first
  intro j hj
  exact data_word (Finset.le_sup (f := f) (Finset.mem_univ (⟨j,hj⟩ : Fin 8)))

#print axioms observed_save
#print axioms observed_restore
#print axioms save_boundary
#print axioms restore_reads
end CVPRelease.AuxFinish
