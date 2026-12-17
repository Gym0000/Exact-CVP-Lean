import ExactCVP.ReleaseDirectPickBridge

/-! # A separately charged caller for an unspecified instance bank -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)
open FlagImage (Local)
open CorrSpace (Plan)
open ListFuel (actual)

open scoped RSA.Machine.Primitives

def links : List Transfers.Link :=
  [(r[165],r[120]),(r[166],r[121]),(r[167],r[122]),(r[168],r[123])]

def refresh (pc : ℕ) := Transfers.program links pc

def refreshWidth (D : Site) (m n : ℕ) := m.size + n.size + D.matrix.size + D.target.size

def refreshPrice (D : Site) (m n : ℕ) :=
  Transfers.price links (refreshWidth D m n)

theorem refresh_length (pc : ℕ) : (refresh pc).length = 5 := by
  rw [refresh,Transfers.length]
  rfl

theorem valid : Transfers.valid links := by
  simp [Transfers.valid,links,Transfers.src,Transfers.dest]

theorem mem_refresh {i : ℕ} :
    i ∈ Transfers.touched links ↔ i = 20 ∨ 165 ≤ i ∧ i ≤ 168 := by
  simp [Transfers.touched,Transfers.writes,links,Transfers.dest]
  omega

variable {m n : ℕ} {P : Program} {s z : State} {v : Memory}
  {A : Basis m n} {t : Fin m → ℚ} {xs : List (Coeff n)} {D : Site}

theorem bounded (h : Sources D m n v) : Transfers.bounded links (refreshWidth D m n) v := by
  intro link hl
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;>
    simp [Transfers.read,Transfers.src,h.dim,h.stride,h.matrix,h.target]
  all_goals
    change Nat.size _ ≤ refreshWidth D m n
    unfold refreshWidth
    omega

abbrev Refresh (D : Site) (m n : ℕ) (P : Program) (s z : State) :=
  ScheduleRAM.Return P (Transfers.ops links) (refreshWidth D m n) 5
    (Transfers.touched links) s z

theorem install (r : Ready D A t xs s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (refresh s.pc)) :
    ∃ z, Refresh D m n P s z ∧ Local P s z (refreshPrice D m n) ∧ Input D A t xs z.mem := by
  obtain ⟨z,ret,act,moved⟩ := Transfers.execute valid (bounded r.src) live site
  have inst : Instance D m n z.mem := by
    simp [Transfers.loaded,links,Transfers.read,Transfers.src,Transfers.dest,
      r.src.dim,r.src.stride,r.src.matrix,r.src.target] at moved
    exact ⟨moved.1,moved.2.1,moved.2.2.1,moved.2.2.2⟩
  have upper (i : ℕ) (lo : 257 ≤ i) : z.mem i = s.mem i :=
    ret.frame i (by rw [mem_refresh]; omega)
  refine ⟨z,ret,act,r.bounds,⟨inst,(ret.frame _ (by decide)).trans r.list.count,
    (ret.frame _ (by decide)).trans r.list.source,(ret.frame _ (by decide)).trans r.list.free⟩,
    ?_,?_,?_,?_⟩
  · intro i j
    exact (upper _ (by have := r.bounds.rows; omega)).trans (r.list.rows i j)
  · intro i j
    exact (upper _ (by have := r.bounds.matrix; omega)).trans (r.matrix i j)
  · intro i
    exact (upper _ (by have := r.bounds.target; omega)).trans (r.target i)
  · intro i hi
    exact (upper _ (by have := r.bounds.high; omega)).trans (r.list.tail i hi)

#print axioms links
#print axioms refresh
#print axioms valid
#print axioms install

end CVPRelease.DirectPick
