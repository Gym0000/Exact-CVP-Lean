import ExactCVP.ReleaseVectorCall

/-!
# Physical tag scan

The only indirect reads are the header and the descending payload. Register
224 retains the export authorization. The gate returns a bit in 225, the
tail pointer in 226 and the signed header minus one in 227. It initializes
all its own constants. Even the last marker is initialized for an empty reply.
-/

namespace CVPRelease.Tags

open Guest
open LinftySVP.Algorithm (Program Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- The signed quotient is -1 for false, 1 for true and 0 for junk.
Its denominator is odd. Its square is the tag membership bit. -/
def sign (z : ℤ) : ℤ := 1 / (z + z - 3)

def IsTag (z : ℤ) : Prop := z = 1 ∨ z = 2
def IsBit (a : ℤ) : Prop := a = 0 ∨ a = 1
def Reports (a : ℤ) (p : Prop) : Prop := IsBit a ∧ (a = 1 ↔ p)

def keep (a z : ℤ) := a * (sign z * sign z)
def finish (a z : ℤ) := a * ((sign z + 1) / 2)

theorem sign_eq (z : ℤ) : sign z = if z = 1 then -1 else if z = 2 then 1 else 0 := by
  unfold sign
  split_ifs with h k
  · subst z
    decide
  · subst z
    decide
  · apply Int.ediv_eq_zero_of_lt_abs (by decide)
    rw [lt_abs]
    omega

theorem keep_spec {a : ℤ} (ha : IsBit a) (z : ℤ) :
    Reports (keep a z) (a = 1 ∧ IsTag z) := by
  unfold Reports IsBit keep IsTag
  rw [sign_eq]
  rcases ha with rfl | rfl <;> split_ifs <;> norm_num <;> omega

theorem finish_spec {a : ℤ} (ha : IsBit a) (z : ℤ) :
    Reports (finish a z) (a = 1 ∧ z = 2) := by
  unfold Reports IsBit finish
  rw [sign_eq]
  rcases ha with rfl | rfl <;> split_ifs <;> norm_num <;> omega

def setupOps : Ops :=
  let one : Fin 256 := ⟨230, by decide⟩
  let two : Fin 256 := ⟨231, by decide⟩
  let n : Fin 256 := ⟨228, by decide⟩
  let dst : Fin 256 := ⟨216, by decide⟩
  let last : Fin 256 := ⟨229, by decide⟩
  [.load n dst, .const one 1, .const two 2, .const ⟨232, by decide⟩ 3, .const last 0,
   .add ⟨226, by decide⟩ dst two, .sub ⟨227, by decide⟩ n one,
   .add ⟨225, by decide⟩ ⟨224, by decide⟩ last]

def fetchOps : Ops :=
  let ptr : Fin 256 := ⟨233, by decide⟩
  let n : Fin 256 := ⟨228, by decide⟩
  [.add ptr ⟨216, by decide⟩ n, .load ⟨234, by decide⟩ ptr, .sub n n ⟨230, by decide⟩]

/-- The only multiplication involving the current tag is on the bounded
quotient. In particular the machine never squares a raw guest word. -/
def checkOps : Ops :=
  let z : Fin 256 := ⟨234, by decide⟩
  let q : Fin 256 := ⟨229, by decide⟩
  let ok : Fin 256 := ⟨235, by decide⟩
  let acc : Fin 256 := ⟨225, by decide⟩
  [.add q z z, .sub q q ⟨232, by decide⟩, .ediv q ⟨230, by decide⟩ q,
   .mul ok q q, .mul acc acc ok]

def finishOps : Ops :=
  let q : Fin 256 := ⟨229, by decide⟩
  let acc : Fin 256 := ⟨225, by decide⟩
  [.add q q ⟨230, by decide⟩, .ediv q q ⟨231, by decide⟩, .mul acc acc q]

def setupText : Text := block setupOps
def fetchText : Text := block fetchOps
def checkText : Text := block checkOps
def finishText : Text := block finishOps

/-- Absolute targets refer only to the three internal block boundaries. -/
def code (pc : ℕ) : Program :=
  Export.emit setupOps ++
  ([.jmpPos 228 (pc+10), .jmpPos 230 (pc+19)] ++
  (Export.emit fetchOps ++
  (Export.emit checkOps ++
  ([.jmpPos 230 (pc+8)] ++ Export.emit finishOps))))

theorem code_length (pc : ℕ) : (code pc).length = 22 := rfl

theorem code_text (pc : ℕ) : code pc =
    [.load 228 216, .const 230 1, .const 231 2, .const 232 3, .const 229 0,
     .add 226 216 231, .sub 227 228 230, .add 225 224 229,
     .jmpPos 228 (pc+10), .jmpPos 230 (pc+19),
     .add 233 216 228, .load 234 233, .sub 228 228 230,
     .add 229 234 234, .sub 229 229 232, .ediv 229 230 229,
     .mul 235 229 229, .mul 225 225 235, .jmpPos 230 (pc+8),
     .add 229 229 230, .ediv 229 229 231, .mul 225 225 229] := rfl

theorem placed_code (pre post : Program) :
    Placed (pre ++ code pre.length ++ post) pre.length (code pre.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

structure Layout (P : Program) (pc : ℕ) : Prop where
  setup : Placed P pc (Export.emit setupOps)
  test : P[pc+8]? = some (.jmpPos 228 (pc+10))
  exit : P[pc+9]? = some (.jmpPos 230 (pc+19))
  fetch : Placed P (pc+10) (Export.emit fetchOps)
  check : Placed P (pc+13) (Export.emit checkOps)
  back : P[pc+18]? = some (.jmpPos 230 (pc+8))
  finish : Placed P (pc+19) (Export.emit finishOps)

theorem layout {P : Program} {pc : ℕ} (pl : Placed P pc (code pc)) : Layout P pc := by
  have get := pl
  unfold code at pl
  have f := Address.placed_right (Address.placed_right pl)
  have c := Address.placed_right f
  have e := Address.placed_right (Address.placed_right c)
  exact ⟨Address.placed_left pl, get 8 (by rw [code_length]; decide),
    get 9 (by rw [code_length]; decide), Address.placed_left f, Address.placed_left c,
    get 18 (by rw [code_length]; decide), e⟩

def writes : Finset ℕ := Finset.Icc 225 235
def work : Finset ℕ := {225, 228, 229, 233, 234, 235}

theorem work_sub : work ⊆ writes := by
  intro i hi
  simp only [work, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [writes, Finset.mem_Icc]
  omega

theorem setup_fixed : Export.Fixed setupOps := by
  intro op hop r
  simp only [setupOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h

theorem fetch_fixed : Export.Fixed fetchOps := by
  intro op hop r
  simp only [fetchOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> intro h <;> cases h

theorem check_fixed : Export.Fixed checkOps := by
  intro op hop r
  simp only [checkOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h

theorem finish_fixed : Export.Fixed finishOps := by
  intro op hop r
  simp only [finishOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> intro h <;> cases h

theorem setup_writes (m : Memory) : writesIn writes setupOps m := by
  simp [setupOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, writes]

theorem fetch_writes (m : Memory) : writesIn work fetchOps m := by
  simp [fetchOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, work]

theorem check_writes (m : Memory) : writesIn work checkOps m := by
  simp [checkOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, work]

theorem finish_writes (m : Memory) : writesIn work finishOps m := by
  simp [finishOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, work]

/-- Each block has a real library run, prefix, frame and exact physical
charge at its own offset, for any pre-memory, including dirty scratch. -/
theorem text_certificates {P : Program} {pc : ℕ} (pl : Placed P pc (code pc)) (m : Memory) :
    Export.TextAt P pc setupText m (evalBlock setupOps m) 8
      (Address.blockCharge setupOps m) writes ∧
    Export.TextAt P (pc+10) fetchText m (evalBlock fetchOps m) 3
      (Address.blockCharge fetchOps m) work ∧
    Export.TextAt P (pc+13) checkText m (evalBlock checkOps m) 5
      (Address.blockCharge checkOps m) work ∧
    Export.TextAt P (pc+19) finishText m (evalBlock finishOps m) 3
      (Address.blockCharge finishOps m) work := by
  have l := layout pl
  exact ⟨Export.textAt setup_fixed l.setup (setup_writes m),
    Export.textAt fetch_fixed l.fetch (fetch_writes m),
    Export.textAt check_fixed l.check (check_writes m),
    Export.textAt finish_fixed l.finish (finish_writes m)⟩

#print axioms code
#print axioms setupText
#print axioms fetchText
#print axioms checkText
#print axioms finishText
#print axioms text_certificates

end CVPRelease.Tags
