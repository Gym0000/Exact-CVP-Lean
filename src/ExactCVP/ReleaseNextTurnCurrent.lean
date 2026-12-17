import ExactCVP.ReleaseNextTurnTable

/-! # Reading a suffix and handing its tail to the caller -/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open TurnTable (requests encode pair read readAt interpret count fallback trial)
open GridRAM (pack)

variable {m v : Memory} {X Y N f d F n L k : ℕ} {xs ys : List Grid.Width}
  {rs skip rest : List Request} {r : Request} {a : Action} {P : Program} {s t : State} {e : Exits}

/-- Entry convention independent of the current request. -/
structure Ports (m : Memory) (F n L : ℕ) : Prop where
  free : m 212 = (F:ℤ)
  rank : m 240 = (n:ℤ)
  tags : m 122 = (L:ℤ)
  high : 258 ≤ F
  clean : Guest.Clean F m

/-- Interpret only the active pair addresses. The physical program has
already been defined independently of this specification. -/
def resolve (m : ℕ → ℤ) (r : Request) : Action :=
  if r.kind = 1 then .direct r.x (pair m r.x)
  else if r.kind = 2 then .hot r.x r.y (pair m r.x) (pair m r.y) (m 122).toNat
  else .pick (m 212).toNat (m 240).toNat

def current (m : ℕ → ℤ) : List Request → Action
  | [] => .done
  | r::_ => resolve m r

def nextFront (F : ℕ) : Action → ℕ
  | .pick f n => f+n
  | _ => F

theorem current_advance (m : ℕ → ℤ) (rs : List Request) :
    (current m rs).advance = 3*(rs.take 1).length := by
  cases rs with
  | nil => rfl
  | cons r rs => simp only [current,resolve]; split_ifs <;> rfl

theorem Table.input (h : Table m X xs Y ys N d rs) (ports : Ports m F n L) :
    Input m d rs.length (current m rs) ∧ (current m rs).wire = rs.head? := by
  cases rs with
  | nil => exact ⟨.done h.base h.length,rfl⟩
  | cons r rs =>
    have o := h.valid r List.mem_cons_self
    cases o with
    | pick =>
      have eq : current m (fallback::rs) = .pick F n := by
        simp [current,resolve,TurnTable.fallback,ports.free,ports.rank]
      rw [eq]
      exact ⟨.pick h.head ports.free ports.rank ports.high ports.clean,rfl⟩
    | direct i hi =>
      have row := h.cold i hi
      have eq : current m (TurnTable.direct X i::rs) = .direct (X+2*i) xs[i] := by
        simp [current,resolve,TurnTable.direct,row.pair_eq]
      rw [eq]
      exact ⟨.direct h.head row,rfl⟩
    | hot i j hi hj copies =>
      have first := h.cold i hi
      have second := h.hot j hj
      have eq : current m (trial X Y i j::rs) = .hot (X+2*i) (Y+2*j) xs[i] ys[j] L := by
        simp [current,resolve,TurnTable.trial,first.pair_eq,second.pair_eq,ports.tags]
      rw [eq]
      exact ⟨.hot h.head first second ports.tags,rfl⟩

theorem Ports.atSuffix (p : Ports m F n L) (d : ℕ) (skip rest : List Request) :
    Ports (NextTurn.atSuffix m d skip rest) F n L := by
  refine ⟨?_,?_,?_,p.high,?_⟩
  · simp [NextTurn.atSuffix,Finsupp.update_apply,p.free]
  · simp [NextTurn.atSuffix,Finsupp.update_apply,p.rank]
  · simp [NextTurn.atSuffix,Finsupp.update_apply,p.tags]
  · intro i hi
    have := p.high
    simp [NextTurn.atSuffix,Finsupp.update_apply,show i ≠ 150 by omega,
      show i ≠ 151 by omega,p.clean i hi]

theorem Result.ports (h : Result P e s t d k a) (p : Ports s.mem F n L) :
    Ports t.mem (nextFront F a) n L := by
  have fr := h.preserved
  have clean : Guest.Clean F t.mem := fun i hi =>
    (fr.high _ (by have := p.high; omega)).trans (p.clean i hi)
  have rank := (fr.upper 240 (by decide) (by decide) (by decide)).trans p.rank
  have labels := (fr.low 122 (by decide) (by decide)).trans p.tags
  cases a with
  | pick f k =>
    obtain ⟨_,_,free,_,high,_,_,tail⟩ := h.out
    exact ⟨free,rank,labels,by change 258 ≤ f+k; omega,tail⟩
  | _ => exact ⟨(fr.other (by simp)).2.1.trans p.free,rank,labels,p.high,clean⟩

/-- This is the actual return memory, with no header reinitialization. -/
theorem Table.after (h : Table s.mem X xs Y ys N d rs)
    (path : Result P e s t d rs.length (current s.mem rs)) :
    Table t.mem X xs Y ys N (d+(current s.mem rs).advance) rs.tail := by
  rw [current_advance]
  have fr := path.preserved
  apply h.suffix (skip:=rs.take 1) (by cases rs <;> rfl)
    (fun i lo hi => fr.low i (by omega) (by omega)) fr.high
  · rw [← current_advance s.mem rs]
    exact path.cursor
  · rw [List.length_tail]
    exact path.remaining

/-- An actual call on any chronological suffix. The tail can be empty,
and calling on an empty suffix leaves both header words unchanged. -/
theorem Table.dispatch (h : Table s.mem X xs Y ys N d rs) (p : Ports s.mem F n L)
    (live : s.halted = false) (here : At P s.pc (code s.pc e)) :
    let a := current s.mem rs
    ∃ t, Result P e s t d rs.length a ∧ Local P s t (a.fee s.pc e d rs.length) ∧
      a.wire = rs.head? ∧ Table t.mem X xs Y ys N (d+a.advance) rs.tail ∧
      read t.mem = rs.tail ∧ Ports t.mem (nextFront F a) n L ∧
      Input t.mem (d+a.advance) rs.tail.length (current t.mem rs.tail) := by
  obtain ⟨input,wire⟩ := h.input p
  obtain ⟨t,path,paid⟩ := NextTurn.dispatch input live here
  have table := h.after path
  have ports := path.ports p
  exact ⟨t,path,paid,wire,table,table.read_eq,ports,(table.input ports).1⟩

/-- A readback from a genuine result at every list split, including
the empty suffix. No width witnesses are supplied for the current head. -/
theorem every_suffix (out : TurnTable.Result X xs.length Y ys.length N f m) (hf : 258 ≤ f)
    (cold : Rows m X xs) (hot : Rows m Y ys) (p : Ports m F n L)
    (eq : requests X xs.length Y ys.length N = skip ++ rest) :
    let v := atSuffix m f skip rest
    let d := f + 3*skip.length
    Table v X xs Y ys N d rest ∧ read v = rest ∧
    Input v d rest.length (current v rest) ∧ (current v rest).wire = rest.head? ∧
    (∀ r ∈ rest, Origin X xs.length Y ys.length N r) ∧
    ∀ (P : Program) (s : State) (e : Exits), s.mem = v → s.halted = false →
      At P s.pc (code s.pc e) →
      ∃ t, Result P e s t d rest.length (current v rest) ∧
        Table t.mem X xs Y ys N (d+(current v rest).advance) rest.tail ∧
        read t.mem = rest.tail := by
  intro v d
  have tab := (of_result out hf cold hot).atSuffix eq
  have ports := p.atSuffix f skip rest
  obtain ⟨inp,wire⟩ := tab.input ports
  refine ⟨tab,tab.read_eq,inp,wire,tab.valid,?_⟩
  intro P s e mem live here
  rw [← mem]
  have start : Table s.mem X xs Y ys N d rest := mem.symm ▸ tab
  obtain ⟨t,path,_,_,after,readback,_⟩ := start.dispatch (F:=F) (n:=n) (L:=L) (by rw [mem]; exact ports) live here
  exact ⟨t,path,after,readback⟩

#print axioms resolve
#print axioms current
#print axioms Table.input
#print axioms Table.after
#print axioms Table.dispatch
#print axioms every_suffix

end CVPRelease.NextTurn
