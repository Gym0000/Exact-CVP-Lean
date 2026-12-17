import ExactCVP.ReleaseSlotsTrace

/-!
# One pass, in sorted order

After discarding register instructions and control transfers the trace consists
exactly of triples. Row `k` reads `dst+k`, reads `src+id`, then writes `out+id`.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Slots

variable {w : Window} {u src dst out k j : ℕ} {f : Fin u → ℕ}
variable {m : Memory} {ys : List (Fin u)}

def rowAccess (src dst out k : ℕ) (i : Fin u) : List Access :=
  [.other, .read (dst+k), .other, .read (src+i.val),
   .other, .other, .other, .other, .other, .other, .other, .write (out+i.val), .other, .other]

def remaining (src dst out : ℕ) : List (Fin u) → ℕ → List Access
  | [], _ => [.other, .other, .other]
  | i :: tail, k => .other :: (rowAccess src dst out k i ++
      ([.other, .other] ++ remaining src dst out tail (k+1)))

def schedule (src dst out : ℕ) (ys : List (Fin u)) : List Access :=
  [.other, .other, .other, .other, .other] ++ remaining src dst out ys 0

theorem remaining_length (src dst out : ℕ) (ys : List (Fin u)) (k : ℕ) :
    (remaining src dst out ys k).length = 17*ys.length+3 := by
  induction ys generalizing k with
  | nil => rfl
  | cons i tail ih =>
    simp only [remaining, List.length_cons, List.length_append, ih,
      show (rowAccess src dst out k i).length = 14 from rfl, List.length_nil]
    omega

theorem schedule_length (src dst out : ℕ) (ys : List (Fin u)) :
    (schedule src dst out ys).length = 17*ys.length+8 := by
  simp only [schedule, List.length_append, List.length_cons, List.length_nil, remaining_length]
  omega

private def rowOps : Ops :=
  fetch ++ changeKey ++ selectStart ++ put ++ Radix.nextOps

theorem round_trace (lay : Layout w src dst out f) (hk : k < ys.length)
    (s : StateAt src dst out f ys k j m) :
    TraceIn round m (rowAccess src dst out k ys[k]) := by
  have low := lay.destHigh
  have id := Radix.ids_iff.mpr s.data.ids k hk
  have ptr : ((dst : ℤ)+(k : ℤ)).toNat = dst+k := by omega
  have key : ((src : ℤ)+(ys[k].val : ℤ)).toNat = src+ys[k].val := by omega
  have outPtr : ((out : ℤ)+(ys[k].val : ℤ)).toNat = out+ys[k].val := by omega
  have diff : dst+k ≠ 24 := by omega
  have shape : blockAccess rowOps m = rowAccess src dst out k ys[k] := by
    simp [rowOps, fetch, Groups.fetch, changeKey, selectStart, put, Radix.nextOps, rowAccess,
      blockAccess, observe, Named.Op.lower, Op.instruction, Op.eval, Finsupp.update_apply,
      s.pos.idx, s.data.dest, s.data.source, s.data.table, ptr, diff, id, key, outPtr]
  rw [← shape]
  intro P initial hm live atPC
  exact block_trace rowOps rfl m P initial hm live atPC

theorem loop_trace (lay : Layout w src dst out f) (ord : Ordered f ys)
    (balance : k+j = u) (s : StateAt src dst out f ys k j m) :
    TraceIn (.whilePos r[21] round) m (remaining src dst out (ys.drop k) k) := by
  have len := ord.length
  induction j generalizing k m with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega : ys.length ≤ k), remaining]
    apply trace_done
    change ¬0 < m 21
    rw [s.pos.rem]
    simp
  | succ j ih =>
    have hk : k < ys.length := by omega
    have on : 0 < m (r[21] : Fin 256).val := by
      change 0 < m 21
      rw [s.pos.rem]
      omega
    obtain ⟨v,body,⟨next,_⟩,_⟩ := round_exact lay ord hk (by omega) s
    have tail := ih (by omega : k+1+j = u) (next.ctrl lay ord)
    rw [List.drop_eq_getElem_cons hk, remaining]
    exact trace_more on (round_trace lay hk s) body tail

/-- The full instruction schedule is valid at every live placement, with no
extra reads of a previous ID or key when a run boundary is encountered. -/
theorem scan_trace (lay : Layout w src dst out f) (ord : Ordered f ys)
    (input : Groups.Input m src dst out f ys) : TraceIn scan m (schedule src dst out ys) := by
  obtain ⟨v,path,⟨pos,prev,start⟩,fr,_⟩ := setup_exact lay.room lay.count input.rows
  have s : StateAt src dst out f ys 0 u v :=
    ⟨save_input lay ord.length input (fr.mono (startup_sub.trans regs_sub)), pos,
      0, 0, .initial, prev, start⟩
  have tail := loop_trace lay ord (Nat.zero_add u) s
  rw [List.drop_zero] at tail
  have first : TraceIn (block setup) m [.other,.other,.other,.other,.other] :=
    block_trace setup rfl m
  exact first.seq path tail

/-- Keep just the indirect operations, preserving the interleaving of reads and writes. -/
def indirect : Access → Bool
  | .other => false
  | _ => true

def triple (src dst out : ℕ) (row : Fin u × ℕ) : List Access :=
  [.read (dst+row.2), .read (src+row.1.val), .write (out+row.1.val)]

theorem remaining_indirect (src dst out : ℕ) (ys : List (Fin u)) (k : ℕ) :
    (remaining src dst out ys k).filter indirect =
      (ys.zipIdx k).flatMap (triple src dst out) := by
  induction ys generalizing k with
  | nil => rfl
  | cons i tail ih =>
    simp [remaining, rowAccess, indirect, List.filter_cons, List.zipIdx_cons, triple, ih]

theorem schedule_indirect (src dst out : ℕ) (ys : List (Fin u)) :
    (schedule src dst out ys).filter indirect = ys.zipIdx.flatMap (triple src dst out) := by
  simp [schedule, indirect, remaining_indirect]

def storeAddress : Access → Option ℕ
  | .write a => some a
  | _ => none

theorem remaining_stores (src dst out : ℕ) (ys : List (Fin u)) (k : ℕ) :
    (remaining src dst out ys k).filterMap storeAddress = ys.map (fun i => out+i.val) := by
  induction ys generalizing k with
  | nil => rfl
  | cons i tail ih => simp [remaining, rowAccess, storeAddress, List.filterMap_cons, ih]

theorem schedule_stores (src dst out : ℕ) (ys : List (Fin u)) :
    (schedule src dst out ys).filterMap storeAddress = ys.map (fun i => out+i.val) := by
  simp [schedule, storeAddress, List.filterMap_cons, remaining_stores]

theorem stores_once (ord : Ordered f ys) (src dst out : ℕ) :
    ((schedule src dst out ys).filterMap storeAddress).Nodup ∧
    ∀ i : Fin u, out+i.val ∈ (schedule src dst out ys).filterMap storeAddress := by
  rw [schedule_stores]
  exact ⟨ord.nodup.map (fun _ _ eq => Fin.ext (Nat.add_left_cancel eq)),
    fun i => List.mem_map.mpr ⟨i,ord.mem i,rfl⟩⟩

end CVPRelease.Slots
