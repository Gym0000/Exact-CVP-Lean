import ExactCVP.ReleaseColdCachePack

/-! # Tick-by-tick observations of the two existing transfer scans -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

open Edge (Observed Log loopLog loopLog_length)
open Chunks (blockLog indirect)
open WarmClear (offset MoveSpace MoveArgs Source Progress moving moveBody move scanTicks)
variable {p q a b l : ℕ} {v s : Memory} {W : Window} {x : Fin l → ℤ} {ops : Ops}

/-- The zero bias still costs an arithmetic instruction between load and store. -/
def itemLog (p q a b : ℕ) (x : Fin l → ℤ) (i : Fin l) : Log :=
  List.replicate 7 none ++
    [some (.read (q + offset a b i.val) (x i)), none, some (.write (p+i.val) (x i))]

def scanLog (p q a b : ℕ) (x : Fin l → ℤ) : Log :=
  List.replicate 5 none ++ ([none, none] ++ (loopLog (itemLog p q a b x) l le_rfl ++ [none]))

theorem item_length (i : Fin l) : (itemLog p q a b x i).length = 10 := rfl

theorem scan_length (p q a b : ℕ) (x : Fin l → ℤ) :
    (scanLog p q a b x).length = scanTicks l := by
  rw [scanLog, List.length_append, List.length_append, List.length_append,
    loopLog_length item_length]
  rfl

theorem item_observed (space : MoveSpace W p q l a b 0) (i : Fin l)
    (h : Progress W p q a b 0 x (i.val+1) s) :
    Observed moveBody s (itemLog p q a b x i) := by
  obtain ⟨u, path, _, _, src, dst⟩ := WarmClear.index_exact space h.args i h.one h.count
  have head : Observed (block WarmClear.indexOps) s (List.replicate 7 none) :=
    Observed.ops _ (by simp [WarmClear.indexOps, Named.Op.lower]) rfl
  have fr := path.frame.mono (show WarmClear.localRegs ⊆ moving p l from Finset.subset_union_left)
  have data := (h.src.keep space fr).value i
  rw [sub_zero] at data
  have bias := (h.args.keep space.high fr).bias
  have read : (u 36).toNat = q + offset a b i.val := by rw [src, Int.toNat_natCast]
  have write : (u 37).toNat = p + i.val := by rw [dst, Int.toNat_natCast]
  apply head.seq path rfl
  apply Observed.ops _ (by simp [WarmClear.transferOps, Named.Op.lower])
  simp [WarmClear.transferOps, blockLog, Named.Op.lower, instruction, eval, indirect,
    Finsupp.update_apply, read, write, bias, data]

theorem scan_observed (space : MoveSpace W p q l a b 0)
    (source : Source W q a b 0 x s)
    (setup : ∃ v, ExactRun W (block ops) s v 5 WarmClear.initBank ∧ MoveArgs p q l a b 0 v)
    (direct : Observed (block ops) s (List.replicate 5 none)) :
    Observed (.seq (block ops) move) s (scanLog p q a b x) := by
  obtain ⟨u, path, args⟩ := setup
  have head := space.low
  have high := space.high
  have top := space.top
  have equal (i : Fin l) : u (q + offset a b i.val) = s (q + offset a b i.val) :=
    path.frame _ (by rw [WarmClear.initBank, mem_rg]; omega)
  have data : Source W q a b 0 x u := ⟨fun i => by rw [equal]; exact source.value i,
    fun i => by rw [equal]; exact source.small i, source.result⟩
  have room : 256 < W.hi := by omega
  have len : l ≤ W.hi := by omega
  obtain ⟨v, start, one, cnt⟩ := WarmClear.start_exact room len args.len
  have fr := start.frame.mono (show WarmClear.localRegs ⊆ moving p l from Finset.subset_union_left)
  have init : Progress W p q a b 0 x l v :=
    ⟨args.keep high fr, data.keep space fr, one, cnt, fun i hi => (i.isLt.not_ge hi).elim⟩
  have beginLog : Observed (block WarmClear.startOps) u [none, none] :=
    Observed.ops _ (by simp [WarmClear.startOps, Named.Op.lower]) rfl
  have loopObs := Observed.countdown (W := W) (b := moveBody) (reg := r[30])
    (E := moving p l) (I := Progress W p q a b 0 x) (f := itemLog p q a b x)
    item_length (fun _ _ h => h.count) (fun _ _ h => h.control space)
    (fun _ _ hk h => h.round space hk) (fun i _ h => item_observed space i h) init
  obtain ⟨z, loop, _, _⟩ := ExactRun.countdown (r := r[30]) (b := moveBody)
    (ticks := 10) (I := Progress W p q a b 0 x) room WarmClear.ctrl_moving len
    (fun _ _ h => h.count) (fun _ _ h => h.control space) (fun _ _ hk h => h.round space hk) init
  have endLog : Observed (block WarmClear.advanceOps) z [none] :=
    Observed.ops _ (by simp [WarmClear.advanceOps, Named.Op.lower]) rfl
  exact direct.seq path rfl (beginLog.seq start rfl
    (loopObs.seq loop (loopLog_length item_length _ _) endLog))

theorem scan_stores (p q a b : ℕ) (x : Fin l → ℤ) :
    (scanLog p q a b x).filterMap DenomRAM.storeAddress =
      (List.range l).reverse.map (p + ·) := by
  have loop (j : ℕ) (hj : j ≤ l) :
      (loopLog (itemLog p q a b x) j hj).filterMap DenomRAM.storeAddress =
        (List.range j).reverse.map (p + ·) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [loopLog, List.filterMap_append, List.filterMap_append, List.filterMap_append,
        ih, List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append]
      rfl
  rw [scanLog, List.filterMap_append, List.filterMap_append, List.filterMap_append, loop]
  exact List.append_nil _

#print axioms item_observed
#print axioms scan_observed
#print axioms scan_stores
end CVPRelease.ColdCache
