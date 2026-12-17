import ExactCVP.ReleaseSpineRiseChain

/-! # Meaning of the published words and the edges between them -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}

open NextNorm (pack)

def inputPair (m : ℕ → ℤ) : Fraction := ⟨m 171,m 172⟩
def targetPair (m : ℕ → ℤ) : Fraction := ⟨m 177,m 178⟩
def ratio (p : Fraction) : ℚ := (p.num : ℚ) / p.den

/-- Interpretation of the mode, current rank and index by the two public
ForestArgs interfaces. The outer split and cap parameter remain caller data. -/
def arguments (m : ℕ → ℤ) (split cap free : ℕ) : ForestArgs.Args :=
  if m 179 = 0 then ForestArgs.listArgs (m 205).toNat split cap (m 173).toNat free
  else ForestArgs.emitArgs (m 205).toNat (m 176).toNat (m 173).toNat free

variable {hj : j < fs.length} {hi' : i+1 < fs.length}

theorem Loaded.pair (r : Loaded d j f p v) : inputPair v = p := by
  rw [inputPair,r.num,r.den]

theorem Loaded.words (r : Loaded d j f p v) :
    WordsAt v 170 (record f p ++ [(f.cols : ℤ)]) := by
  simp only [record, List.cons_append, List.nil_append, wordsAt_cons, wordsAt_nil, and_true]
  exact ⟨r.start,r.num,r.den,r.index,r.cut,r.flag,r.cols⟩

theorem Result.value (r : Result d p fs j hj v) (h : Schedule sq p fs b) :
    ratio (inputPair v) = fs[j].variance := by
  rw [r.loaded.pair]
  exact h.value hj

theorem Result.terminal (r : Result d p fs j hj v) (h : Schedule sq p fs b) :
    (v 175 = 1 ↔ j+1 = fs.length) ∧ (v 175 = 1 ↔ fs[j].finish = n) ∧
    (v 175 = 1 ↔ v 174 = v 176) ∧
    SpineRAM.readSuccessor v (top d j) = fs[j].result.variance.map pack := by
  have stop : v 175 = 1 ↔ fs[j].result.variance = none := by
    rw [r.loaded.flag]
    cases fs[j].result.variance <;> simp
  have same : fs[j].result.variance = none ↔ fs[j].cut = fs[j].cols :=
    fs[j].none_iff sq (h.ctx hj).computed
  refine ⟨stop.trans ?_, stop.trans (h.ctx hj).terminal,
    by rw [stop, same, r.loaded.cut,r.loaded.cols, Nat.cast_inj], r.rows.successor h.trace j hj⟩
  constructor
  · intro none
    by_contra ne
    have eq := (h.trace.chain.getElem j (by omega)).variance
    rw [none] at eq; contradiction
  · intro last
    by_contra no
    obtain ⟨lt,_⟩ := r.rows.adjacent h.trace j hj no
    exact lt.ne last

theorem Result.mode (r : Result d p fs j hj v) :
    v 179 = (if j = 0 then 0 else 1) ∧ (v 179 = 0 ↔ v 218 = 0) := by
  have eq : v 179 = (if j = 0 then 0 else 1) := by
    cases j with
    | zero => exact (r.choice.original rfl).2.2
    | succ i => exact (r.choice.emit i rfl (by omega)).2.2
  exact ⟨eq,by rw [eq,r.loaded.count]; split <;> omega⟩

/-- First in chronology means last in the reader, even if another row
also has offset zero. The raw input survives without rescaling. -/
theorem Result.original {hz : 0 < fs.length} (r : Result d p fs 0 hz v)
    (h : Schedule sq p fs b) :
    v 217 = (d : ℤ) ∧ v 218 = 0 ∧ v 170 = 0 ∧ v 171 = p.num ∧ v 172 = p.den ∧
    v 176 = (n : ℤ) ∧ Original v ∧
    ∀ split cap free, arguments v split cap free =
      ForestArgs.listArgs n split cap (Next.step sq (ratio p) n).index free := by
  have first := h.head hz
  have st : fs[0].start = 0 := by rw [first]; rfl
  have idx : fs[0].result.index = (Next.step sq (ratio p) n).index := by
    rw [first, Spine.initial_result]; rfl
  have no := r.choice.original rfl
  refine ⟨r.loaded.ptr,r.loaded.count,by rw [r.loaded.start,st]; rfl,r.loaded.num,
    r.loaded.den,by rw [r.loaded.cols,Frame.cols,st,Nat.sub_zero],no,?_⟩
  intro split cap free
  simp [arguments,no.2.2,r.loaded.rank,r.loaded.index,idx]

/-- A descriptor with a parent links two *different* scales. The current
input is the normalized successor of the parent. The target is made with
the parent's actual input pair and its winning index. -/
structure Emit (d b : ℕ) (p : Fraction) (f g : Frame n) (i : ℕ) (v : Memory) : Prop where
  follows : Spine.Follows f g
  mode : v 179 = 1
  start : v 170 = (f.finish : ℤ)
  rank : v 176 = (f.remaining : ℤ)
  current : inputPair v = pack g.variance
  successor : f.result.variance.map pack = some (inputPair v)
  stored : SpineRAM.readSuccessor v (top d i) = some (inputPair v)
  previous : SpineRAM.readInput v (top d i) = actual p i f
  previousIndex : v (top d i+3) = (f.result.index : ℤ)
  exactPair : targetPair v = target (actual p i f) n f.result.index
  positive : 0 < v 177 ∧ 0 < v 178
  scale : ratio (targetPair v) = Pick.qSq f.variance n f.result.index
  width : Fits (2*b+depthBound n+1) (targetPair v)
  args : ∀ split cap free, arguments v split cap free =
    ForestArgs.emitArgs n g.cols g.result.index free

theorem Result.emit (r : Result d p fs (i+1) hi' v) (h : Schedule sq p fs b) :
    Emit d b p (fs[i]'(Nat.lt_of_succ_lt hi')) fs[i+1] i v := by
  have lt : i < fs.length := by omega
  have edge := h.trace.chain.getElem i hi'
  have pair : inputPair v = pack fs[i+1].variance := r.loaded.pair
  have succ : fs[i].result.variance.map pack = some (inputPair v) := by
    rw [edge.variance,pair]; rfl
  obtain ⟨num,den,mode⟩ := r.choice.emit i rfl lt
  have out : targetPair v = target (actual p i fs[i]) n fs[i].result.index := by
    rw [targetPair,num,den]
  obtain ⟨repr,pos⟩ := target_spec (h.ctx lt).positive (h.value lt) n fs[i].result.index
  refine ⟨edge,mode,by rw [r.loaded.start,edge.start],by rw [r.loaded.cols,edge.cols],
    pair,succ,(r.rows.successor h.trace i lt).trans succ,SpineRAM.read_input (r.rows i lt),
    (SpineRAM.row_fields (r.rows i lt)).2.2.2.1,out,⟨by rw [num]; exact pos,
      by rw [den]; exact repr.den⟩,by rw [out]; exact repr.exactValue,
    by rw [out]; exact target_bits (h.fields i lt) (h.index lt).2,?_⟩
  intro split cap free
  simp [arguments,mode,r.loaded.rank,r.loaded.cols,r.loaded.index]

/-- Consecutive physical publications reindex the current suffix exactly,
including all local columns and all three fields of the local search. -/
theorem Emit.reindex (e : Emit d b p f g i v) (ctx : Spine.Context sq n g) :
    ∃ eq : g.cols = f.cols - f.cut,
      (∀ a : Fin g.cols, g.data sq a =
        Pick.suffixData (f.data sq) f.cut (Fin.cast eq a)) ∧
      let next := Next.step (Pick.suffixData (f.data sq) f.cut) g.variance n
      g.result.index = next.index ∧ g.cut = next.cut.val ∧
      g.result.variance = next.variance :=
  ⟨e.follows.cols.trans f.remaining_eq, e.follows.data_eq sq, e.follows.step_eq ctx⟩

/-- One time-indexed return per element of the reversed list. The occurrence
is selected by its ordinal even when two offsets are equal. -/
theorem Chain.reverse (h : Chain d b sq p fs fs.length P entry z L)
    (r : ℕ) (hr : r < fs.reverse.length) :
    let j := fs.length-1-r
    ∃ start stop, run P (arrival fs fs.length j + 1) entry = PMF.pure start ∧
      start.pc = entry.pc+3 ∧ run P (ticks fs j) start = PMF.pure stop ∧
      run P (arrival fs fs.length j+1+ticks fs j) entry = PMF.pure stop ∧
      stop.pc = entry.pc+73 ∧
      Loaded d j fs.reverse[r] (actual p j fs.reverse[r]) stop.mem ∧
      stop.mem 170 = (fs.reverse[r].start : ℤ) ∧
      stop.mem 176 = ((n-fs.reverse[r].start : ℕ) : ℤ) ∧
      (stop.mem 175 = 1 ↔ r = 0) ∧ (stop.mem 179 = 0 ↔ r+1 = fs.length) ∧
      ratio (inputPair stop.mem) = fs.reverse[r].variance ∧
      ∀ i, i+1 = j → ∀ hi : i < fs.length, Emit d b p fs[i] fs.reverse[r] i stop.mem := by
  intro j
  have lt : r < fs.length := by simpa using hr
  have hj : j < fs.length := by unfold j; omega
  obtain ⟨a,c,y,t,reach,pc,round,returned,_⟩ := h.visit hj
  have result := round.visit.one.result
  have loc := round.visit.placed.exec.pc
  rw [text_size,round.pc,pc] at loc
  rw [List.getElem_reverse]
  refine ⟨c,y,SpineRAM.join_run reach round.enter,by rw [round.pc,pc],
    round.visit.placed.exec.span.run,returned,loc,result.loaded,result.loaded.start,
    result.loaded.cols,?_,?_,result.value h.schedule,?_⟩
  · rw [(result.terminal h.schedule).1]
    unfold j; omega
  · rw [result.mode.2,result.loaded.count]
    unfold j; omega
  · intro i eq hi
    have convert : ∀ (k : ℕ) (hk : k < fs.length), Result d p fs k hk y.mem →
        i+1 = k → Emit d b p fs[i] fs[k] i y.mem := by
      rintro k hk res rfl
      exact res.emit h.schedule
    exact convert j hj result eq

#print axioms arguments
#print axioms Result.terminal
#print axioms Result.original
#print axioms Result.emit
#print axioms Chain.reverse

end CVPRelease.SpineRise
