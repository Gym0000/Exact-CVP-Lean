import ExactCVP.ReleaseIncumbentOrder

/-! # The two fixed returning fragments and their exact path lengths -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

/-- Compute the raw index and subtract the last valid index from it.
The two clamp paths each take three ticks including the conditional jump. -/
def rawOps (n g i dst : Fin 256) : Ops :=
  [.mul r[20] g r[134], .add dst r[20] i, .const r[20] 1,
   .sub r[20] n r[20], .sub r[20] dst r[20]]

def lastOps (n dst : Fin 256) : Ops :=
  [.const r[20] 1, .sub dst n r[20]]

def axis (n g i dst : Fin 256) : Text :=
  .seq (block (rawOps n g i dst)) (.ifPos r[20] (block (lastOps n dst)) .skip)

def liftText : Text :=
  .seq (axis r[130] r[138] r[251] r[30])
    (.seq (axis r[131] r[139] r[252] r[31]) (axis r[132] r[140] r[253] r[32]))

/-- Register 133 gives the stride of all three original tables. -/
def pointerOps : Ops :=
  [.mul r[26] r[30] r[133], .add r[26] r[135] r[26],
   .mul r[27] r[31] r[133], .add r[27] r[136] r[27],
   .mul r[28] r[32] r[133], .add r[28] r[137] r[28]]

def startOps : Ops :=
  [.const r[20] 1, .mul r[21] r[133] r[20], .const r[22] 0]

def readOps : Ops :=
  [.sub r[21] r[21] r[20],
   .add r[23] r[26] r[21], .add r[24] r[27] r[21], .add r[25] r[28] r[21],
   .load r[23] r[23], .load r[24] r[24], .load r[25] r[25]]

def squareOps : Ops :=
  [.add r[23] r[23] r[24], .add r[23] r[23] r[25],
   .mul r[23] r[23] r[23], .add r[22] r[23] r[22]]

def body : Text := .seq (block readOps) (block squareOps)
def scoreText : Text := .seq (block startOps) (.whilePos r[21] body)

def installOps : Ops :=
  [.const r[141] 1, .mul r[142] r[30] r[141], .mul r[143] r[31] r[141],
   .mul r[144] r[32] r[141], .mul r[145] r[22] r[141]]

def difference : Ops := [.sub r[23] r[145] r[22]]

/-- Only the occupied arm reads the saved key. Strict improvement means
that old minus new is positive. -/
def compareText : Text :=
  .seq (block difference) (.ifPos r[23] (block installOps) .skip)

def saveText : Text := .ifPos r[141] compareText (block installOps)

def candidateText : Text :=
  .seq liftText (.seq (block pointerOps) (.seq scoreText saveText))

/-- The first jump protects the entire candidate path, including all
descriptor and incumbent reads. -/
def text : Text := .ifPos r[250] candidateText .skip

def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

def zeroOps : Ops := [.const r[142] 0, .const r[143] 0, .const r[144] 0]

/-- At the final return, 141 still identifies whether the triple is a
real candidate. On the empty path all three coordinates are initialized. -/
def extractText : Text := .ifPos r[141] .skip (block zeroOps)

def extractCode (pc : ℕ) : Program := fragment ctl (lowered extractText) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem extract_clean : coinFree (lowered extractText) = true := rfl
theorem size : (lowered text).size = 75 := rfl
theorem extract_size : (lowered extractText).size = 6 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 75 := by
  rw [code, fragment_length, size]
theorem extractCode_length (pc : ℕ) : (extractCode pc).length = 6 := by
  rw [extractCode, fragment_length, extract_size]

def work : Finset ℕ := rg 20 9 ∪ {256}
def scratch : Finset ℕ := rg 20 13 ∪ {256}
def writes : Finset ℕ := scratch ∪ rg 141 5
def extractWrites : Finset ℕ := rg 142 3 ∪ {256}

theorem mem_work {i : ℕ} : i ∈ work ↔ (20 ≤ i ∧ i < 29) ∨ i = 256 := by
  simp only [work, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_scratch {i : ℕ} : i ∈ scratch ↔ (20 ≤ i ∧ i < 33) ∨ i = 256 := by
  simp only [scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_writes {i : ℕ} :
    i ∈ writes ↔ ((20 ≤ i ∧ i < 33) ∨ i = 256) ∨ 141 ≤ i ∧ i < 146 := by
  simp only [writes, Finset.mem_union, mem_scratch, mem_rg]

theorem mem_extract {i : ℕ} : i ∈ extractWrites ↔ (142 ≤ i ∧ i < 145) ∨ i = 256 := by
  simp only [extractWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem work_sub : work ⊆ scratch := by
  intro i hi
  rw [mem_work] at hi
  rw [mem_scratch]
  omega

theorem scratch_sub : scratch ⊆ writes := Finset.subset_union_left

variable {a b c d T : ℕ} {α : Type}

def scoreTicks (d : ℕ) := 3 + (d * (11+3) + 3)

def saveTicks (f : α → ℤ) (q : Option α) (p : α) : ℕ :=
  match q with
  | none => 8
  | some x => if f x ≤ f p then 5 else 8

def ticks (J : Split.IntInput a b c d) (hT : 0 < T) (g : Split.BlockId a b c T)
    (q : Option (TripleIndex a b c)) : Option (Coord T) → ℕ
  | none => 3
  | some p => 1 + (24 + (6 + (scoreTicks d + saveTicks J.cost q ((J.search hT).lift g p))))

def extractTicks (q : Option α) : ℕ := if q.isSome then 1 else 6

theorem ticks_le (J : Split.IntInput a b c d) (hT : 0 < T) (g : Split.BlockId a b c T)
    (q : Option (TripleIndex a b c)) (o : Option (Coord T)) :
    ticks J hT g q o ≤ 14*d + 45 := by
  cases o <;> cases q <;> simp only [ticks, scoreTicks, saveTicks] <;> first | omega | split <;> omega

/-- Prefix-preserving branch rules for the exact run interface. -/
theorem positive {W : Window} {m u : Memory} {k : ℕ} {E : Finset ℕ}
    {r : Fin 256} {yes no : Text} (path : ExactRun W yes m u k E)
    (on : 0 < m r.val) (room : 256 < W.hi) (width : bits (m r.val) ≤ (W.env 0).width) :
    ExactRun W (.ifPos r yes no) m u (1+k) E := by
  have tr : Build.Trace W E yes m u k := ⟨path.steps, path.frame, path.writes⟩
  have h := tr.ifPos (r := r) (b := no) on room width
  exact ⟨h.steps, h.frame, h.writes⟩

theorem nonpositive {W : Window} {m u : Memory} {k : ℕ} {E : Finset ℕ}
    {r : Fin 256} {yes no : Text} (path : ExactRun W no m u k E)
    (off : ¬0 < m r.val) (room : 256 < W.hi) (width : bits (m r.val) ≤ (W.env 0).width)
    (ctrl : 256 ∈ E) : ExactRun W (.ifPos r yes no) m (u.update 256 1) (1+k+2) E := by
  have tr : Build.Trace W E no m u k := ⟨path.steps, path.frame, path.writes⟩
  have h := tr.ifNonpos (r := r) (a := yes) off room width ctrl
  exact ⟨h.steps, h.frame, h.writes⟩

theorem skip_exact (W : Window) (E : Finset ℕ) (m : Memory) : ExactRun W .skip m m 0 E :=
  ⟨Steps.skip W m, SameOutside.refl _ _, (Build.Trace.skip W E m).writes⟩

#print axioms text
#print axioms code
#print axioms extractText
#print axioms extractCode
#print axioms ticks
#print axioms extractTicks
#print axioms ticks_le

end CVPRelease.Incumbent
