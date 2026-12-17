import ExactCVP.ReleaseChartPackHeader

/-! # Producing a simultaneous variance entry from just the cache and registers -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

theorem mem_canonical {i : ℕ} : i ∈ canonicalWrites ↔
    (20 ≤ i ∧ i ≤ 40) ∨ i = 256 ∨ i = 204 ∨ i = 205 := by
  simp only [canonicalWrites,Finset.mem_union,mem_scratch,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem mem_header {i : ℕ} : i ∈ headerRegs ↔
    (200 ≤ i ∧ i ≤ 203) ∨ i = 226 ∨ i = 251 ∨ i = 252 ∨ i = 255 := by
  simp only [headerRegs,sourceRegs,destRegs,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem Input.keep (h : Input a C s) (fr : SameOutside canonicalWrites s u) : Input a C u := by
  refine ⟨keepCache (a:=a) h.cache fr (fun i hi _ => by rw [mem_canonical]; omega),
    (fr _ (by decide)).trans h.dim,(fr _ (by decide)).trans h.rest,
    (fr _ (by decide)).trans h.level,(fr _ (by decide)).trans h.cursor,
    (fr _ (by decide)).trans h.rank,(fr _ (by decide)).trans h.orig,
    (fr _ (by decide)).trans h.cut,(fr _ (by decide)).trans h.base,
    (fr _ (by decide)).trans h.num,(fr _ (by decide)).trans h.den⟩

def entryText : Text := .seq canonical (.seq copyText (.seq header diagText))
def entryTicks (a : Plan d r c) :=
  normTicks a.rawBits + (copyTicks (15*d+r) c + ((4+(4+2))+diagTicks a))
def entryWrites (a : Plan d r c) :=
  canonicalWrites ∪ (copyArea a ∪ (headerRegs ∪ diagArea a))

structure Entry (a : Plan d r c) (C : Cache (15*d+r)) (s : Memory) : Prop extends Copied a C s where
  published : s 155 = (a.F : ℤ)
  source : VarianceRAM.Input (a.fields C) a.bases a.precision s
  fit : (a.fields C).fieldBits ≤ a.H C

theorem after_copy {v : Memory} (h : Input a C s) (q : Canonical a s)
    (fr : SameOutside (copyArea a) s v) (got : Moved a C v) :
    Runs (a.window C) (.seq header diagText) v ((4+(4+2))+diagTicks a)
      (headerRegs ∪ diagArea a) (Entry a C) := by
  have high := a.front
  have prior : ∀ i, 257 < i → i < a.F → i ∉ copyArea a :=
    fun i hi lt => by rw [mem_copy]; omega
  have cache := keepCache (a:=a) h.cache fr prior
  have kept (i : ℕ) (lo : 100 ≤ i) (hi : i < 210) (ne : i ≠ 155) : v i = s i :=
    fr _ (by rw [mem_copy]; omega)
  apply (header_run got cache ((kept _ (by decide) (by decide) (by decide)).trans h.rank)
    ((kept _ (by decide) (by decide) (by decide)).trans h.cut)
    ((kept _ (by decide) (by decide) (by decide)).trans h.orig)).seq
  intro w g hdr
  have saved (i : ℕ) (lo : 100 ≤ i) (hi : i ≤ 205) (ne : i ≠ 155)
      (ok : i < 200 ∨ i > 203) : w i = s i :=
    (g _ (by rw [mem_header]; omega)).trans (kept _ lo (by omega) ne)
  have dims : Dimensions a w := by
    refine ⟨(saved _ ?_ ?_ ?_ ?_).trans h.dim,(saved _ ?_ ?_ ?_ ?_).trans h.rest,
      (saved _ ?_ ?_ ?_ ?_).trans h.level,(saved _ ?_ ?_ ?_ ?_).trans h.cut⟩ <;> decide
  obtain ⟨u,p,diag⟩ := diagonal C dims hdr.diag
  have low : 256 < a.delta := a.separate.deltaHigh
  have pre (i : ℕ) (lo : 41 ≤ i) (up : i ≤ 255) : u i = w i :=
    p.frame _ (by rw [mem_diag]; omega)
  have fg := frame_union_trans g p.frame
  have miss (i : ℕ) (hi : 257 < i) (lt : i < a.delta) : i ∉ headerRegs ∪ diagArea a := by
    rw [Finset.mem_union,mem_header,mem_diag]
    omega
  have fresh := keepCache (a:=a) cache fg
    (fun i hi lt => miss i hi (lt.trans_le (by unfold Plan.delta Plan.target; omega)))
  apply p.runs
  refine ⟨got.toCopied.keep fg (fun i hi lt => miss i (high.trans_le hi) lt),
    (pre _ (by decide) (by decide)).trans ((g _ (by decide)).trans got.published),
    ⟨(pre _ (by decide) (by decide)).trans hdr.dp,(pre _ (by decide) (by decide)).trans hdr.ep,
     (pre _ (by decide) (by decide)).trans hdr.diag,(pre _ (by decide) (by decide)).trans hdr.scale,
     (pre _ (by decide) (by decide)).trans ((saved 204 (by decide) (by decide)
        (by decide) (by decide)).trans q.num),
     (pre _ (by decide) (by decide)).trans ((saved 205 (by decide) (by decide)
        (by decide) (by decide)).trans q.den),
     (pre _ (by decide) (by decide)).trans hdr.cut,(pre _ (by decide) (by decide)).trans hdr.dst,
     (pre _ (by decide) (by decide)).trans hdr.prec,
     fun i => fresh.prev (i.castLE a.hk),fun i => fresh.diag (i.castLE a.hk),diag⟩,
    a.fits C q.small⟩

theorem entry_runs (h : Input a C s) :
    Runs (a.window C) entryText s (entryTicks a) (entryWrites a) (Entry a C) := by
  apply (norm_run a C h.num h.den).seq
  intro v f canonical
  have src := h.keep f
  apply (copy_runs src).seq
  exact fun _ fr got => after_copy src canonical fr got

#print axioms entryText
#print axioms entry_runs

end CVPRelease.ChartPack
