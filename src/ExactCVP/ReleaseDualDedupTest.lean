import ExactCVP.ReleaseDualDedupBoundary

/-! # Distinct representative sets in one dirty-memory execution -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

namespace Test

open DedupPayload.Test (coefficients cleared repeated mid diff)
open LinftySVP.Algorithm (init)

theorem layout : Layout 258 264 270 282 6 1 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Six pairs in one label class. In particular positions 0 and 1 are
opposite orientations, and positions 0 and 3 are identical occurrences. -/
theorem independent :
    (∀ i, Twice.label (coefficients (repeated i).1) (coefficients (repeated i).2) = 0) ∧
    kept mid = [2,3,5] ∧ kept diff = [1,3,4,5] ∧
    (kept mid).map repeated = [(1,2),(0,1),(0,2)] ∧
    (kept diff).map repeated = [(1,0),(0,1),(2,0),(0,2)] := by
  refine ⟨DedupPayload.Test.one_group, ?_⟩
  decide

/-- Only the entry bank and the three inputs are installed. -/
noncomputable def install (s : Memory) : Memory :=
  let a := (((((s.update 258 2).update 259 2).update 260 6).update 261 2).update 262 4).update 263 4
  let b := (((((a.update 264 (-2)).update 265 2).update 266 (-2)).update 267 (-2)).update 268 4).update 269 (-4)
  let c := (((((b.update 270 0).update 271 1).update 272 1).update 273 0).update 274 1).update 275 2
  let d := (((((c.update 276 0).update 277 1).update 278 2).update 279 0).update 280 0).update 281 2
  let e := ((d.update 22 6).update 210 1).update 231 258
  ((e.update 232 264).update 233 270).update 234 282

theorem installed (s : Memory) :
    Input 258 264 270 282 mid diff (idTable repeated) (install s) := by
  have mw : mid = ![![2], ![2], ![6], ![2], ![4], ![4]] := by decide
  have dz : diff = ![![-2], ![2], ![-2], ![-2], ![4], ![-4]] := by decide
  rw [mw, dz]
  refine ⟨?_, ?_, ?_, DedupPayload.ids_table.mp ?_⟩
  · constructor <;> simp [install, Finsupp.update_apply]
  · intro i e
    fin_cases i <;> fin_cases e <;> simp [install, Finsupp.update_apply]
  · intro i e
    fin_cases i <;> fin_cases e <;> simp [install, Finsupp.update_apply]
  · intro i
    fin_cases i <;> simp [install, Finsupp.update_apply, repeated]

theorem dirty (s : Memory) (a : ℕ) (hi : a = 213 ∨ 282 ≤ a ∨ 120 ≤ a ∧ a < 200) :
    install s a = s a := by
  have ne (i : ℕ) (h : i = 22 ∨ i = 210 ∨ 231 ≤ i ∧ i ≤ 281) : a ≠ i := by omega
  simp [install, Finsupp.update_apply, ne]

def Check (v : Memory) : Prop :=
  v 235 = 3 ∧ v 22 = 4 ∧ v 234 = 354 ∧ v 236 = 300 ∧ v 237 = 306 ∧
  v 217 = 336 ∧ v 221 = 342 ∧
  WordsAt v 294 [2,3,5] ∧ WordsAt v 300 [6,2,4] ∧ WordsAt v 306 [1,2,0,1,0,2] ∧
  WordsAt v 330 [1,3,4,5] ∧ WordsAt v 336 [2,-2,4,-4] ∧ WordsAt v 342 [1,0,0,1,2,0,0,2]

theorem read_back {v : Memory} (o : Result 282 mid diff (idTable repeated) v) : Check v := by
  have wc := o.w.count
  have zc := o.z.count
  obtain ⟨wp, wx, wi⟩ := o.mid.words
  obtain ⟨zp, zx, zi⟩ := o.delta.words
  rw [independent.2.1] at wc wp wx wi
  rw [independent.2.2.1] at zc zp zx zi
  exact ⟨wc, zc, o.next, o.w.dest, o.w.ids, o.z.dest, o.z.ids, wp, wx, wi, zp, zx, zi⟩

theorem cost : ticks mid diff = 5245 := by decide

/-- Check both dense arrays, both source streams, a hole in each dense
allocation, the untouched caller bank and the next unallocated word. -/
theorem signed (s : Memory) :
    Runs (window 282 mid diff (idTable repeated)) dualDedup (install s) 5245
      (writes 258 264 282 mid diff)
      (fun z => Check z ∧ z 303 = s 303 ∧ z 312 = s 312 ∧ z 340 = s 340 ∧ z 350 = s 350 ∧
        z 354 = s 354 ∧ ∀ a, 120 ≤ a → a < 200 → z a = s a) := by
  rw [← cost]
  apply (runs layout (installed s)).result
  intro z fr out
  have keep := preserved layout.high fr
  obtain ⟨w, d⟩ := keep.tails layout.high
  exact ⟨read_back out,
    (w.1 3 (by decide) (by decide)).trans (dirty s 303 (by decide)),
    (w.2 6 (by decide) (by decide)).trans (dirty s 312 (by decide)),
    (d.1 4 (by decide) (by decide)).trans (dirty s 340 (by decide)),
    (d.2 8 (by decide) (by decide)).trans (dirty s 350 (by decide)),
    (keep.future 354 (by decide)).trans (dirty s 354 (by decide)),
    fun i lo hi => (keep.caller i lo hi).trans (dirty s i (.inr (.inr ⟨lo, hi⟩)))⟩

/-- The next host instruction would clobber the returned frontier. -/
def host : Program := [.halt,.halt] ++ program 2 ++ [.const 234 (-1),.halt]

theorem in_host (q : Program) :
    At (([.halt,.halt] : Program) ++ q ++ ([.const 234 (-1),.halt] : Program)) 2 q :=
  (At.self (([.halt,.halt] : Program) ++ q ++ ([.const 234 (-1),.halt] : Program))).left.right

theorem here : At host 2 (program 2) := in_host _

theorem embedded (s : Memory) :
    let t := {init (install s) with pc := 2}
    ∃ v k, Returned 258 264 270 282 mid diff (idTable repeated) host t v k ∧
      run host k t = PMF.pure v ∧ v.pc = 665 ∧ host[v.pc]? = some (.const 234 (-1)) ∧
      Check v.mem := by
  intro t
  obtain ⟨v, k, ret, out⟩ := placed (t := t) layout (installed s) rfl here
  have pc : v.pc = 665 := ret.returnPC
  have len : (([.halt,.halt] : Program) ++ program 2).length = 665 := by
    rw [List.length_append, program_length]
    rfl
  refine ⟨v, k, ret, ret.path, pc, ?_, read_back out⟩
  rw [pc, host, List.getElem?_append_right len.le, len]
  rfl

end Test

#print axioms Test.host
#print axioms Test.layout
#print axioms Test.in_host
#print axioms Test.here
#print axioms Test.independent
#print axioms Test.installed
#print axioms Test.dirty
#print axioms Test.cost
#print axioms Test.read_back
#print axioms Test.signed
#print axioms Test.embedded

end CVPRelease.DualDedup
