import ExactCVP.ReleaseTinyScanClients

/-! # Rank zero and a signed singleton at nonzero placement -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)


variable {p : Ports} {s : State} {P : Program}

/-- At zero there is exactly one pass. Both kernel calls run and the
whole writable high region is empty. No target certificate is needed. -/
theorem empty (l : Separate p 0) (args : Args p 0 s.mem) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) :
    ∃ z, Execution (n := 0) (machineWindow p 0 0) (s.pc+102) p 0 (fun _ _ => 0) (fun _ => 0) P s z ∧
      run P 44 s = PMF.pure z ∧ z.mem 215 = 1 ∧ z.mem 220 = 1 ∧
      z.mem 214 = (p.free : ℤ) ∧ z.mem 216 = (p.free : ℤ) ∧
      readRows z.mem 0 = [fun _ => 0] ∧
      ∀ j ≤ 44, ∀ v ∈ (run P j s).support, ∀ x, 256 < x → v.mem x = s.mem x := by
  let C : Table 0 := fun _ _ => 0
  let b : Vec 0 := fun _ => 0
  have input : Input p C b s.mem := ⟨args, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have fit : Fits 0 C b := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨z, e⟩ := execution l input fit live code
  refine ⟨z, e, e.span.run, e.out.table.args.count, e.out.count, e.out.table.args.coeff,
    e.out.table.args.dest, ?_, ?_⟩
  · rw [e.out.ordered]
    rfl
  · intro j hj v hv x hi
    apply e.frame j hj v hv
    rw [mem_writes, mem_low]
    have : stop p 0 = p.free := rfl
    omega

namespace Test

/-- Data and header only. In particular the incoming values in 211, 220,
the whole result interval and the control register are unrestricted. -/
noncomputable def header (m : Memory) (p : Ports) (n : ℕ) : Memory :=
  (((m.update 210 n).update 213 p.target).update 216 p.free).update 218 p.matrix

theorem header_args (m : Memory) (p : Ports) (n : ℕ) : Args p n (header m p n) := by
  constructor <;> simp [header, Finsupp.update_apply]

def single : Ports := ⟨258,259,260⟩
def matrix : Table 1 := fun _ _ => 2
def rhs : Vec 1 := fun _ => -3

noncomputable def entry (m : Memory) : Memory :=
  header ((m.update 258 2).update 259 (-3)) single 1

theorem single_input (m : Memory) : Input single matrix rhs (entry m) := by
  refine ⟨header_args .., ?_, ?_⟩
  · intro i j
    fin_cases i
    fin_cases j
    norm_num [entry, single, header, Finsupp.update_apply, matrix]
  · intro i
    fin_cases i
    norm_num [entry, single, header, Finsupp.update_apply, rhs]

theorem single_sep : Separate single 1 := ⟨by decide,by decide,by decide,by decide⟩
theorem single_fit : Fits 2 matrix rhs :=
  ⟨fun _ _ => by unfold matrix; decide, fun _ => by unfold rhs; decide⟩

/-- The half-integer -3/2 rounds to -1 before adding each offset.
The last filled address is exactly one below the exclusive endpoint. -/
theorem signed (m : Memory) :
    Runs (machineWindow single 1 2) text (entry m) 291 (writes single 1) (fun u =>
      u 214 = 261 ∧ u 215 = 3 ∧ u 216 = 264 ∧ u 220 = 3 ∧
      u 261 = -2 ∧ u 262 = -1 ∧ u 263 = 0 ∧ u 264 = m 264 ∧
      u 240 = m 240 ∧ u 255 = m 255 ∧ u 257 = m 257) := by
  obtain ⟨u, path, out⟩ := exact_run (concrete single_sep 2) (single_input m) single_fit
    (wide_enough ..)
  have keep (x : ℕ) (free : x ∉ writes single 1) (lo : 218 < x) (ex : x ≠ 258 ∧ x ≠ 259) : u x = m x := by
    rw [path.frame x free]
    have ne (a : ℕ) (h : a ≤ 218) : x ≠ a := by omega
    simp [entry, header, Finsupp.update_apply, ex.1, ex.2, ne 210 (by decide), ne 213 (by decide),
      ne 216 (by decide), ne 218 (by decide)]
  exact path.runs ⟨out.table.args.coeff, out.table.args.count, out.table.args.dest, out.count,
    (out.values ⟨0,by decide⟩ 0).trans (by decide), (out.values ⟨1,by decide⟩ 0).trans (by decide),
    (out.values ⟨2,by decide⟩ 0).trans (by decide), keep 264 (by decide) (by decide) (by decide),
    keep 240 (by decide) (by decide) (by decide), keep 255 (by decide) (by decide) (by decide),
    keep 257 (by decide) (by decide) (by decide)⟩

def caller : Program := [.halt, .halt, .halt] ++ (program 3 ++ [.halt])

theorem nonzero_pc (pc : s.pc = 3) (live : s.halted = false) (m : Memory)
    (mem : s.mem = entry m) :
    ∃ z, run caller 291 s = PMF.pure z ∧ z.pc = 105 ∧ z.halted = false ∧
      z.mem 215 = 3 ∧ z.mem 261 = -2 ∧ z.mem 262 = -1 ∧ z.mem 263 = 0 ∧
      z.time ≤ s.time + tickPrice single 1 2 105 * 291 := by
  have code : At caller s.pc (program s.pc) := by
    rw [pc]
    exact (At.self caller).right.left
  have h : Input single matrix rhs s.mem := mem.symm ▸ single_input m
  obtain ⟨z, e⟩ := execution single_sep h single_fit live code
  have paid := e.paid.2.2.1
  rw [pc] at paid
  exact ⟨z,e.span.run,e.next.trans (by rw [pc]), e.live, e.out.table.args.count,
    (e.out.values ⟨0,by decide⟩ 0).trans (by decide), (e.out.values ⟨1,by decide⟩ 0).trans (by decide),
    (e.out.values ⟨2,by decide⟩ 0).trans (by decide), paid⟩

#print axioms empty
#print axioms signed
#print axioms caller
#print axioms nonzero_pc

end Test

end CVPRelease.TinyScan
