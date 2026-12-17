import ExactCVP.ReleaseBoolCall

/-!
# One static decision call with a physical back edge

The caller supplies the number of rounds in 218 and the source pointer in 219.
The tally in 216 and countdown in 217 survive the call. Register 221 is
initialized to zero here and restored to zero by every returning call.
The first transfer goes straight to the test, even for an empty vote.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm Guest

def callPC (pc : ℕ) := pc + 6
def postPC (pc n : ℕ) := callPC pc + (42 + 16*n)
def testPC (pc n : ℕ) := postPC pc n + 2
def endPC (pc n : ℕ) := testPC pc n + 6

def setup : Program := [.const 216 0, .add 217 218 216, .const 221 0, .const 222 1]
def reload : Program := [.add 228 219 221]
def update : Program := [.add 216 216 229, .sub 217 217 222]
def compareVotes : Program := [.add 223 216 216, .sub 223 223 218, .const 229 1]
def reject : Program := [.const 229 0]

/-- A taken final jump preserves the one in 229. A tie falls through to zero. -/
def code (pc : ℕ) (G : Program) : Program :=
  setup ++ ([.jmpPos 222 (testPC pc G.length)] ++ (reload ++
    (BoolCall.code (callPC pc) G ++ (update ++ ([.jmpPos 217 (pc+5)] ++
    (compareVotes ++ ([.jmpPos 223 (endPC pc G.length)] ++ reject)))))))

theorem size (pc : ℕ) (G : Program) :
    (code pc G).length = (BoolCall.code (callPC pc) G).length + 14 := by
  simp only [code, List.length_append, List.length_cons, List.length_nil,
    show setup.length = 4 from rfl, show reload.length = 1 from rfl,
    show update.length = 2 from rfl, show compareVotes.length = 3 from rfl,
    show reject.length = 1 from rfl]
  omega

theorem nextPC (pc : ℕ) (G : Program) :
    endPC pc G.length = pc + (code pc G).length := by
  rw [size, BoolCall.size]
  unfold endPC testPC postPC callPC
  omega

theorem placed_code (before G after : Program) :
    Placed (before ++ code before.length G ++ after) before.length (code before.length G) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

structure Layout (H G : Program) (pc : ℕ) : Prop where
  initAt : Placed H pc setup
  enter : H[pc+4]? = some (.jmpPos 222 (testPC pc G.length))
  copyAt : Placed H (pc+5) reload
  guestAt : Placed H (callPC pc) (BoolCall.code (callPC pc) G)
  countAt : Placed H (postPC pc G.length) update
  test : H[testPC pc G.length]? = some (.jmpPos 217 (pc+5))
  compareAt : Placed H (testPC pc G.length + 1) compareVotes
  branch : H[testPC pc G.length + 4]? = some (.jmpPos 223 (endPC pc G.length))
  clearAt : Placed H (testPC pc G.length + 5) reject

theorem layout {H G : Program} {pc : ℕ} (pl : Placed H pc (code pc G)) :
    Layout H G pc := by
  unfold code at pl
  have a := Compile.placed_right pl
  have b := Compile.placed_right a
  have c := Compile.placed_right b
  have d := Compile.placed_right c
  rw [BoolCall.size] at d
  have e := Compile.placed_right d
  have f := Compile.placed_right e
  have g := Compile.placed_right f
  exact ⟨Compile.placed_left pl, a 0 (by simp), Compile.placed_left b, Compile.placed_left c,
    Compile.placed_left d, e 0 (by simp), Compile.placed_left f, g 0 (by simp),
    Compile.placed_right g⟩

/-- No restriction on the initial scratch contents, including 216 and 217. -/
structure Start (F p L : ℕ) (s : State) (x : List Bool) : Prop where
  live : s.halted = false
  well : WellFormed s
  bank : s.mem 220 = F
  ptr : s.mem 219 = p
  rounds : s.mem 218 = L
  low : 257 ≤ p
  fits : p + 1 + x.length ≤ F
  header : s.mem p = (x.length : ℤ)
  tags : Pilot.B.Tagged s.mem (p+1) x
  clean : Clean F s.mem

theorem Start.high {F p L : ℕ} {s : State} {x : List Bool} (h : Start F p L s x) :
    257 ≤ F := by
  have := h.low
  have := h.fits
  omega

#print axioms code
#print axioms layout
#print axioms nextPC

end CVPRelease.Repeat
