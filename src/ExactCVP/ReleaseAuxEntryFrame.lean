import ExactCVP.ReleaseAuxEntryFeed

/-! # The exact write allowance and the protected memory ranges -/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

variable {m n : ℕ} {j : Job m n} {v u : Memory} {s a z : State} {i : ℕ}

def writes (ok : Valid j) :=
  LayerCache.writes j.free m n j.cur.start ∪ (installWrites ∪ tableWrites ok)

theorem order (ok : Valid j) :
    265 ≤ j.free ∧ j.free ≤ j.afterCache ∧ j.afterCache ≤ (plan ok).F ∧
    (plan ok).F ≤ (plan ok).next :=
  ⟨ok.layout.front,j.extent,Nat.le_add_right ..,(plan ok).front_le⟩

theorem table_excludes (ok : Valid j) (hi : (140 ≤ i ∧ i < 150) ∨ (160 ≤ i ∧ i < 200) ∨
    (257 ≤ i ∧ (i < j.afterCache ∨ (plan ok).next ≤ i))) : i ∉ tableWrites ok := by
  obtain ⟨ha,hb,hc,hd⟩ := order ok
  have chart : i ∉ ChartPack.writes (plan ok) := by
    rcases hi with lo | lo | lo
    · exact ChartPack.reserved (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact ChartPack.reserved (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [ChartPack.high_iff (by omega)]
    omega
  have load : i ∉ Transfers.touched LayerScale.load := by
    simp [LayerScale.load,Transfers.touched,Transfers.writes,Transfers.dest]
    omega
  have wire : i ∉ Transfers.touched LayerTables.wire := by
    simp [LayerTables.wire,Transfers.touched,Transfers.writes,Transfers.dest]
    omega
  have weight : i ∉ WeightFrame.writes j.afterCache m j.rank j.cur.cut j.rows.length := by
    rw [WeightFrame.mem_writes]
    change ¬ (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ j.afterCache ≤ i ∧ i < (plan ok).F)
    omega
  have scale : i ∉ LayerScale.writes := by rw [LayerScale.mem_writes]; omega
  change i ∉ ((LayerScale.writes ∪ Transfers.touched LayerScale.load) ∪
    WeightFrame.writes j.afterCache m j.rank j.cur.cut j.rows.length) ∪
    (Transfers.touched LayerTables.wire ∪ ChartPack.writes (plan ok))
  simp only [Finset.mem_union,not_or]
  exact ⟨⟨⟨scale,load⟩,weight⟩,wire,chart⟩

theorem excludes (ok : Valid j) (hi : (160 ≤ i ∧ i < 180) ∨
    (257 ≤ i ∧ i < j.free) ∨ (plan ok).next ≤ i) : i ∉ writes ok := by
  obtain ⟨ha,hb,hc,hd⟩ := order ok
  rw [writes,Finset.mem_union,not_or,Finset.mem_union,not_or]
  refine ⟨?_,?_,table_excludes ok (by omega)⟩
  · change i ∉ LayerCache.region j.free j.afterCache
    rw [LayerCache.mem_region]
    omega
  · rw [installWrites,mem_rg]
    omega

/-- The caller keeps the full interval, including gaps and the words
holding both scales, even at intermediate instruction boundaries. -/
structure Preserved (ok : Valid j) (v u : Memory) : Prop where
  main : ∀ i, 160 ≤ i → i < 180 → u i = v i
  prior : ∀ i, 257 ≤ i → i < j.free → u i = v i
  beyond : ∀ i, (plan ok).next ≤ i → u i = v i
  sources : Sources j u
  record : Record j u
  clean : Guest.Clean (plan ok).next u

theorem preserved (ok : Valid j) (input : Input j s)
    (fr : SameOutside (writes ok) s.mem u) : Preserved ok s.mem u := by
  have main (i) (lo : 160 ≤ i) (hi : i < 180) := fr i (excludes ok (.inl ⟨lo,hi⟩))
  have prior (i) (lo : 257 ≤ i) (hi : i < j.free) := fr i (excludes ok (.inr (.inl ⟨lo,hi⟩)))
  have last (i) (hi : (plan ok).next ≤ i) := fr i (excludes ok (.inr (.inr hi)))
  obtain ⟨_,b,c,d⟩ := order ok
  exact ⟨main,prior,last,input.sources.keep ok (fun i lo hi => main i lo (by omega)) prior,
    input.record.keep (fun i lo hi => main i (by omega) hi),
    fun i hi => (last i hi).trans (input.clean i (b.trans (c.trans (d.trans hi))))⟩

theorem tables_keep (ok : Valid j) (h : Ready j a)
    (fr : SameOutside (tableWrites ok) a.mem u) :
    Resident j u ∧ ForestArgs.Input j.args u := by
  have low (i : ℕ) (lo : 140 ≤ i) (hi : i < 150) :=
    fr i (table_excludes ok (.inl ⟨lo,hi⟩))
  have high := ok.layout.front
  refine ⟨h.resident.keep ok (fun i lo hi => fr i (table_excludes ok (by omega)))
    (fun i lo hi => fr i (table_excludes ok (by omega))),?_⟩
  have arg := h.feed.input
  constructor <;> rw [low _ (by decide) (by decide)]
  exacts [arg.rank,arg.current,arg.depth,arg.exponent,arg.index,arg.confidence,arg.pointer,arg.mode]

#print axioms excludes
#print axioms preserved
#print axioms tables_keep

end CVPRelease.AuxEntry
