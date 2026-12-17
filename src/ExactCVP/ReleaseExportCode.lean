import ExactCVP.ReleaseExportTrace

/-!
# Code and layout of the returning export routine

216 and 217 are the output address and capacity. 220 through 222 retain
the guest ABI. 223 counts down, 224 returns the status, 225 through 227
are temporaries. The register bank and the output may initially be dirty.
The existing one in 222 supplies unconditional branches, preserving 256.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- Read the header exactly once and form signed rejection tests. -/
def probeOps : Ops :=
  let len : Fin 256 := ⟨223, by decide⟩
  let status : Fin 256 := ⟨224, by decide⟩
  [.load len ⟨220, by decide⟩, .const status 0,
   .sub ⟨225, by decide⟩ status len, .sub ⟨226, by decide⟩ len ⟨217, by decide⟩]

/-- This subtraction is reached only for lengths in the capacity interval. -/
def countOps : Ops :=
  [.sub ⟨227, by decide⟩ ⟨223, by decide⟩ ⟨221, by decide⟩]

def acceptOps : Ops :=
  [.const ⟨224, by decide⟩ 1, .store ⟨216, by decide⟩ ⟨223, by decide⟩]

def rejectOps : Ops :=
  [.store ⟨216, by decide⟩ ⟨224, by decide⟩]

/-- At counter j+1, copy guest word j+1 to out+j+1 and decrement.
The old destination never occurs as a source operand. -/
def bodyOps : Ops :=
  let len : Fin 256 := ⟨223, by decide⟩
  let src : Fin 256 := ⟨225, by decide⟩
  let word : Fin 256 := ⟨226, by decide⟩
  let dst : Fin 256 := ⟨227, by decide⟩
  [.add src len len, .add src ⟨220, by decide⟩ src, .load word src,
   .add dst ⟨216, by decide⟩ len, .sub len len ⟨222, by decide⟩, .store dst word]

def probeText : Text := block probeOps
def countText : Text := block countOps
def acceptText : Text := block acceptOps
def rejectText : Text := block rejectOps
def bodyText : Text := block bodyOps

theorem probe_fixed : Fixed probeOps := by
  intro op hop r
  simp only [probeOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl <;> intro h <;> cases h

theorem count_fixed : Fixed countOps := by
  intro op hop r
  obtain rfl := List.mem_singleton.mp hop
  intro h
  cases h

theorem accept_fixed : Fixed acceptOps := by
  intro op hop r
  simp only [acceptOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl <;> intro h <;> cases h

theorem reject_fixed : Fixed rejectOps := by
  intro op hop r
  obtain rfl := List.mem_singleton.mp hop
  intro h
  cases h

theorem body_fixed : Fixed bodyOps := by
  intro op hop r
  simp only [bodyOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h

/-- Twenty concrete instructions, with absolute targets relative to the placement. -/
def code (pc : ℕ) : Program :=
  emit probeOps ++
  ([.jmpPos 225 (pc+19), .jmpPos 226 (pc+19)] ++
  (emit countOps ++
  ([.jmpPos 227 (pc+19)] ++
  (emit acceptOps ++
  ([.jmpPos 223 (pc+12), .jmpPos 222 (pc+20)] ++
  (emit bodyOps ++
  ([.jmpPos 222 (pc+10)] ++ emit rejectOps)))))))

theorem code_length (pc : ℕ) : (code pc).length = 20 := rfl

theorem code_text (pc : ℕ) :
    code pc =
    [.load 223 220, .const 224 0, .sub 225 224 223, .sub 226 223 217,
     .jmpPos 225 (pc+19), .jmpPos 226 (pc+19), .sub 227 223 221,
     .jmpPos 227 (pc+19), .const 224 1, .store 216 223,
     .jmpPos 223 (pc+12), .jmpPos 222 (pc+20),
     .add 225 223 223, .add 225 220 225, .load 226 225,
     .add 227 216 223, .sub 223 223 222, .store 227 226,
     .jmpPos 222 (pc+10), .store 216 224] := rfl

theorem placed_code (pre post : Program) :
    Placed (pre ++ code pre.length ++ post) pre.length (code pre.length) := by
  intro j hj
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

structure Layout (P : Program) (pc : ℕ) : Prop where
  probe : Placed P pc (emit probeOps)
  neg : P[pc+4]? = some (.jmpPos 225 (pc+19))
  oversize : P[pc+5]? = some (.jmpPos 226 (pc+19))
  count : Placed P (pc+6) (emit countOps)
  long : P[pc+7]? = some (.jmpPos 227 (pc+19))
  accept : Placed P (pc+8) (emit acceptOps)
  test : P[pc+10]? = some (.jmpPos 223 (pc+12))
  exit : P[pc+11]? = some (.jmpPos 222 (pc+20))
  body : Placed P (pc+12) (emit bodyOps)
  back : P[pc+18]? = some (.jmpPos 222 (pc+10))
  reject : Placed P (pc+19) (emit rejectOps)

theorem layout {P : Program} {pc : ℕ} (pl : Placed P pc (code pc)) : Layout P pc := by
  have fetch := pl
  unfold code at pl
  have c := Address.placed_right (Address.placed_right pl)
  have a := Address.placed_right (Address.placed_right c)
  have b := Address.placed_right (Address.placed_right a)
  have r := Address.placed_right (Address.placed_right b)
  exact ⟨Address.placed_left pl, fetch 4 (by rw [code_length]; decide),
    fetch 5 (by rw [code_length]; decide), Address.placed_left c,
    fetch 7 (by rw [code_length]; decide), Address.placed_left a,
    fetch 10 (by rw [code_length]; decide), fetch 11 (by rw [code_length]; decide),
    Address.placed_left b, fetch 18 (by rw [code_length]; decide), r⟩

/-- The loop does not modify the status or header. -/
def work : Finset ℕ := {223, 225, 226, 227}

def loopWrites (out n : ℕ) : Finset ℕ :=
  work ∪ Finset.Ioc out (out+n)

/-- The permitted prefix shrinks on the failure path and for short outputs. -/
def writes (out n : ℕ) : Finset ℕ :=
  insert 224 (insert out (loopWrites out n))

theorem mem_loopWrites {a out n : ℕ} :
    a ∈ loopWrites out n ↔ a = 223 ∨ a = 225 ∨ a = 226 ∨ a = 227 ∨
      (out < a ∧ a ≤ out+n) := by
  simp [loopWrites, work]

theorem mem_writes {a out n : ℕ} :
    a ∈ writes out n ↔ (223 ≤ a ∧ a ≤ 227) ∨ (out ≤ a ∧ a ≤ out+n) := by
  simp only [writes, Finset.mem_insert, mem_loopWrites]
  omega

theorem writes_mono {out i j : ℕ} (le : i ≤ j) : writes out i ⊆ writes out j := by
  intro a ha
  rw [mem_writes] at ha ⊢
  omega

/-- Runtime inputs. The natural capacity is supplied as an integer register. -/
structure Input (F out cap : ℕ) (g : Memory) (xs : List ℕ) (m : Memory) : Prop where
  regs : Regs F xs.length m
  image : Image F g xs m
  dst : m 216 = (out : ℤ)
  limit : m 217 = (cap : ℤ)
  low : 257 ≤ out
  room : out + 1 + cap ≤ F

variable {F out cap n : ℕ} {g m u : Memory} {xs : List ℕ}

theorem Input.base (h : Input F out cap g xs m) : 257 ≤ F := by
  have := h.low
  have := h.room
  omega

theorem Input.preserve (h : Input F out cap g xs m) (le : n ≤ cap)
    (fr : SameOutside (writes out n) m u) : Input F out cap g xs u := by
  have := h.low
  have := h.room
  have keep (a : ℕ) (small : a < 223 ∨ F ≤ a) : u a = m a :=
    fr a (by rw [mem_writes]; omega)
  refine ⟨?_, Heap.image_of_agree h.image (fun a ha => keep a (.inr ha)),
    (keep 216 (by omega)).trans h.dst, (keep 217 (by omega)).trans h.limit, h.low, h.room⟩
  unfold Guest.Regs
  rw [keep 220 (by omega), keep 221 (by omega), keep 222 (by omega)]
  exact h.regs

end CVPRelease.Export
