import ExactCVP.ReleaseMiddleAccess

/-! Branches, visits, and the complete access schedule. The guard values
come from the reached machine states at the two nested tests. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

open Slots (Access TraceIn blockAccess observe block_trace trace_done trace_more)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

theorem taken_trace {r : Fin 256} {body : Text} {xs : List Access}
    (on : 0 < m r.val) (obs : TraceIn body m xs) (path : Steps w body m v xs.length)
    (reset : v r.val = 0) : TraceIn (.whilePos r body) m (taken xs) := by
  have ne : r.val ≠ ctl := ne_of_lt r.isLt
  exact trace_more on obs path (trace_done (by simp [ne, reset]))

theorem partner_trace {o : Option (Fin u)} (sp : Space w p u) (hn : n < u)
    (ptr : m 209 = (p.out : ℤ)) (unit : m 23 = 1) (idx : m 20 = (i.val : ℤ))
    (count : m 22 = (n : ℤ)) (flag : m 25 = (b.toNat : ℤ))
    (partner : m 29 = (encode o : ℤ)) (off : m 28 = 0) :
    TraceIn (.whilePos r[29] emit) m (partnerAccess p n o) := by
  cases o with
  | none =>
    apply trace_done
    change ¬0 < m 29
    rw [partner, encode]
    simp
  | some y =>
    have on : 0 < m (r[29] : Fin 256).val := by
      change 0 < m 29
      rw [partner, encode]
      omega
    obtain ⟨v,path,⟨zero,_⟩,_,_⟩ := emit_exact (y := y) sp hn ptr unit idx count flag partner off
    exact taken_trace on (emit_trace (y := y) sp hn ptr unit idx count flag partner) path zero

theorem first_trace (sp : Space w p u) (hn : hs.length < u) (old : Stored p s hs m)
    (ptr : m 209 = (p.out : ℤ)) (pos : Groups.Position i.val j m)
    (h : Probed p x b (s x) m) :
    TraceIn first m (firstAccess p hs.length x b (s x)) := by
  have high := sp.tmpHigh
  have addr := mem_rg.mp (slot_mem p x b)
  obtain ⟨v,path,⟨off,_,partner⟩,fv,_⟩ :=
    claim_exact sp old.cells pos.unit pos.idx h.own h.other
  have reg (q : ℕ) (ok : q = 209 ∨ q = 23 ∨ q = 20 ∨ q = 22 ∨ q = 25) : v q = m q :=
    fv _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  exact (claim_trace sp h.own h.other).seq path (partner_trace sp hn
    ((reg _ (by decide)).trans ptr) ((reg _ (by decide)).trans pos.unit)
    ((reg _ (by decide)).trans pos.idx) ((reg _ (by decide)).trans old.count)
    ((reg _ (by decide)).trans h.flag) partner off)

theorem check_trace (sp : Space w p u) (hn : hs.length < u) (old : Stored p s hs m)
    (ptr : m 209 = (p.out : ℤ)) (pos : Groups.Position i.val j m)
    (h : Probed p x b (s x) m) :
    TraceIn (.whilePos r[28] first) m (checkAccess p hs.length x b (s x)) := by
  unfold checkAccess
  cases e : lane (s x) b with
  | some y =>
    apply trace_done
    change ¬0 < m 28
    rw [h.test, e]
    simp [fresh]
  | none =>
    have on : 0 < m (r[28] : Fin 256).val := by
      change 0 < m 28
      rw [h.test, e]
      simp [fresh]
    obtain ⟨v,path,⟨zero,_⟩,_,_⟩ := first_exact sp hn old ptr pos h
    rw [← first_length p hs.length x b (s x) i] at path
    exact taken_trace on (first_trace sp hn old ptr pos h) path zero

theorem visit_trace (sp : Space w p u) (st : StateAt p a side i.val j s hs m) :
    TraceIn visit m (visitAccess p a side s hs.length i) := by
  obtain ⟨v,path,h,fr,_⟩ := inspect_exact sp st.data st.pos st.stored.cells
  have sub : rg 24 5 ⊆ regs := by
    intro q hq
    have := mem_rg.mp hq
    rw [mem_regs]
    omega
  have old := st.stored.keep sp (fr.mono sub) (fr _ (by simp))
  have pos := st.pos.keep fr (by intro q hq; rw [mem_rg]; omega)
  exact (inspect_trace sp st.data st.pos.idx).seq path (check_trace sp (st.bound.trans_lt i.isLt)
    old ((fr _ (by simp)).trans st.data.out) pos h)

theorem round_trace (sp : Space w p u) (st : StateAt p a side i.val j s hs m) :
    TraceIn round m (roundAccess p a side s hs.length i) := by
  obtain ⟨v,path,_⟩ := visit_exact sp st
  rw [← visit_length p a side s hs.length i] at path
  have move : TraceIn (block Radix.nextOps) v [.other,.other] := block_trace Radix.nextOps rfl v
  exact (visit_trace sp st).seq path move

theorem loop_trace (sp : Space w p u) (balance : k+j = u) (st : StateAt p a side k j s hs m) :
    TraceIn (.whilePos r[21] round) m
      (remaining p a side s hs.length ((List.finRange u).drop k)) := by
  induction j generalizing m k s hs with
  | zero =>
    rw [List.drop_eq_nil_of_le (by rw [List.length_finRange]; omega :
      (List.finRange u).length ≤ k), remaining]
    apply trace_done
    change ¬0 < m 21
    rw [st.pos.rem]
    simp
  | succ j ih =>
    have hk : k < u := by omega
    let i : Fin u := ⟨k,hk⟩
    have on : 0 < m (r[21] : Fin 256).val := by
      change 0 < m 21
      rw [st.pos.rem]
      omega
    obtain ⟨v,path,next,_,_⟩ := round_exact (i := i) sp (by omega : j < u) st
    rw [← round_length p a side s hs.length i] at path
    have tail := ih (by omega : k+1+j = u) (next.ctrl sp)
    rw [List.length_append] at tail
    rw [suffix_cons hk, remaining]
    exact trace_more on (round_trace (i := i) sp st) path tail

theorem scan_trace (sp : Space w p u) (data : Input p a side m)
    (blank : Cells (u := u) p (fun _ => .blank) m) :
    TraceIn scan m (scanAccess p a side) := by
  obtain ⟨v,path,⟨pos,zero⟩,fr,_⟩ := setup_exact sp data.rows
  have init : StateAt p a side 0 u (fun _ => .blank) [] v :=
    ⟨data.frame sp (fr.mono regs_sub), pos, ⟨blank.keep sp.tmpHigh fr, zero, by
      intro l hl
      simp at hl⟩, le_rfl⟩
  have rest := loop_trace sp (Nat.zero_add u) init
  rw [List.drop_zero] at rest
  have start : TraceIn (block setup) m [.other,.other,.other,.other] := block_trace setup rfl m
  exact start.seq path rest

/-- At every clock before return, the actual fetched opcode has the
specified indirect address, or has no indirect memory access. -/
theorem middle_trace (sp : Space w p u) (data : Input p a side m) :
    TraceIn middle m (schedule p a side) := by
  obtain ⟨v,path,⟨saved,blank⟩,_,_⟩ := clear_exact sp data
  rw [← clear_length] at path
  exact (clear_trace sp data).seq path (scan_trace sp saved blank)

end CVPRelease.Middle
