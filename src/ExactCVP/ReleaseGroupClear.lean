import ExactCVP.ReleaseGroupLoop
import ExactCVP.ReleaseRectPorts

/-! # Bound every input to the spill, including unused low memory -/
namespace CVPRelease.GroupClear
open LinftySVP.Algorithm (Program State Memory bits)
open FlagImage (Local)
open Transfers (Link)
open scoped RSA.Machine.Primitives

/-- Spilling all 66 words would otherwise price the initial contents of
these scratch locations. The fresh zero in 20 also overwrites the two
debit outputs once the successful branch has consumed them. -/
def vacant := List.range' 136 29 ++ List.range' 189 11

def link (j : ℕ) : Link := (if h : j < 256 then ⟨j,h⟩ else r[20], r[20])

def links := vacant.map link
def code (pc : ℕ) := Transfers.program links pc
def fee := Transfers.price links 0

theorem vacant_at {i : ℕ} :
    i ∈ vacant ↔ (136 ≤ i ∧ i < 165) ∨ (189 ≤ i ∧ i < 200) := by
  simp only [vacant,List.mem_append,List.mem_range'_1]

theorem destinations : links.map Transfers.dest = vacant := by
  rw [links,List.map_map]
  have h : ∀ i ∈ vacant, (Transfers.dest ∘ link) i = i := by
    intro i hi
    rw [vacant_at] at hi
    simp only [Function.comp_apply,link,Transfers.dest,dite_eq_left (show i < 256 by omega)]
  exact (List.map_congr_left (g:=id) h).trans (List.map_id _)

theorem valid : Transfers.valid links := by
  rw [Transfers.valid,destinations]
  refine ⟨by rw [vacant_at];omega,?_,?_⟩
  · rw [vacant,List.nodup_append]
    refine ⟨List.nodup_range' ..,List.nodup_range' ..,?_⟩
    intro i h _ g
    rw [List.mem_range'_1] at h g
    omega
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    change 20 ∉ vacant
    rw [vacant_at];omega

theorem length (pc : ℕ) : (code pc).length = 41 := by
  rw [code,Transfers.length,links,List.length_map,vacant,List.length_append,
    List.length_range',List.length_range']

variable {P : Program} {v z : State} {i : ℕ} {s u : Memory}

structure Done (s u : Memory) : Prop where
  zero : ∀ i ∈ vacant, u i = 0
  keep : ∀ i, i ≠ 20 → i ∉ vacant → u i = s i

theorem Done.live (h : Done s u) (i : ℕ)
    (hi : i = 22 ∨ (120 ≤ i ∧ i ≤ 135) ∨ (165 ≤ i ∧ i ≤ 188) ∨ 200 ≤ i) :
    u i = s i :=
  h.keep i (by omega) (by rw [vacant_at];omega)

theorem Done.width (h : Done s u) {w : ℕ}
    (bound : ∀ i, (134 ≤ i ∧ i ≤ 135) ∨ (165 ≤ i ∧ i ≤ 188) → bits (s i) ≤ w) :
    ∀ i, 134 ≤ i → i < 200 → bits (u i) ≤ w := by
  intro i lo hi
  by_cases hit : i ∈ vacant
  · rw [h.zero i hit];exact Nat.zero_le _
  rw [h.keep i (by omega) hit]
  rw [vacant_at] at hit
  exact bound i (by omega)

theorem execute (live : v.halted = false) (site : Guest.Placed P v.pc (code v.pc)) :
    ∃ z, Local P v z fee ∧ z.pc = v.pc+41 ∧ Done v.mem z.mem := by
  have b : Transfers.bounded links 0 v.mem := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact le_refl 0
  obtain ⟨z,r,run,out⟩ := Transfers.execute valid b live site
  have len : links.length = 40 := by
    rw [links,List.length_map,vacant,List.length_append,List.length_range',List.length_range']
  refine ⟨z,run,by rw [r.next,len],?_,?_⟩
  · intro i hi
    have hj := vacant_at.mp hi
    have atI := out (link i) (List.mem_map_of_mem hi)
    simpa only [link,Transfers.dest,Transfers.read,Transfers.src,
      dite_eq_left (show i < 256 by omega),ite_true] using atI
  · intro i nz miss
    exact r.frame i (by rw [Transfers.touched,Transfers.writes,destinations,Finset.mem_insert,
      List.mem_toFinset];tauto)

#print axioms links
#print axioms code
#print axioms execute
end CVPRelease.GroupClear
