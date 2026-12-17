import ExactCVP.ReleaseRootPassCaller

/-! The intermediate state is the actual return from the placed dictionary builder. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

variable {src dst L : ℕ} {ys xs : List (Fin u)} {P : Program} {s v' z : State}

structure BuiltAt (w : Window) (L : ℕ) (P : Program) (s : State) (p : Bases)
    (src dst : ℕ) (f : Fin u → ℕ) (ys : List (Fin u)) (side : Fin u → Bool) (B : ℕ)
    (v z : State) : Prop where
  build : Groups.Returned w L P s Slots.scan (17*u+8) (Slots.footprint p.home u)
    (Slots.Result src dst p.home f ys) v (17*u+8)
  pass : Placed w L P v p (byHome f) side B z
  total : Groups.Returned w L P s buildAndRoot (61*u+20*B+26) (buildWrites p f side B)
    (Built p src dst f ys side B) z (17*u+8+ticks (byHome f) side B)
  charge : z.time ≤ v.time + logCharge w.hi L * ticks (byHome f) side B
  parked : ∀ j ≤ ticks (byHome f) side B, ∀ t ∈ (run P j v).support,
    Pilot.B.KeysAt t.mem src f ∧ WordsAt t.mem dst (Radix.encode ys)

theorem buildAndRoot_placed (sp : CallerSpace w p src dst u B)
    (width : ∀ i, (f i).size ≤ (w.env 0).width) (ord : Slots.Ordered f ys)
    (input : Groups.Input s.mem src dst p.home f ys) (extra : Extra p side B s.mem)
    (live : s.halted = false) (atPC : At P s.pc (fragment ctl (lowered buildAndRoot) s.pc))
    (limit : s.pc+(lowered buildAndRoot).size ≤ L) :
    ∃ v z, BuiltAt w L P s p src dst f ys side B v z := by
  change s.pc+((lowered Slots.scan).size+(lowered root).size) ≤ L at limit
  obtain ⟨v,build⟩ := (Slots.scan_exact (sp.layout width) ord input).placed
    live atPC.first (L := L) (by omega)
  have pc := build.pc
  have code : At P v.pc (fragment ctl (lowered root) v.pc) := pc.symm ▸ atPC.second
  have len : v.pc+(lowered root).size ≤ L := by omega
  have data := from_slots (extra.build sp.toSpace build.frame) build.value
  have r : Ranks (byHome f) f := of_partition build.value.partition
  obtain ⟨z,pass⟩ := root_placed sp.toSpace r data build.live code len
  have log := pass.log_time sp.toSpace r data build.live code len
  have joined := build.span.join pass.returned.span
  have cost : 17*u+8+ticks (byHome f) side B ≤ 61*u+20*B+26 := by
    have le := ticks_le (byHome f) side B
    unfold budget at le
    omega
  obtain ⟨_,_,_,_,pre⟩ := buildAndRoot_exact sp width ord input extra
  have value := keep_dictionary sp build.value pass.returned.frame pass.returned.value
  refine ⟨v,z,build,pass,⟨?_,pass.returned.live,joined,cost,
    joined.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _),value,
    build.frame.union_trans pass.returned.frame,pre,pre P s rfl live atPC⟩,log,?_⟩
  · rw [pass.returned.pc,pc,Nat.add_assoc]
    rfl
  · intro j hj t ht
    have frame := (pass.returned.writes.frame j hj t ht).mono footprint_sub
    obtain ⟨keys,ids⟩ := Finset.disjoint_union_right.mp sp.protect
    refine ⟨?_,wordsAt_frame build.value.saved.ids frame ?_⟩
    · intro i
      have inside : src+i.val ∈ rg src u := mem_rg.mpr ⟨by omega,by omega⟩
      exact (frame _ (fun h => Finset.disjoint_left.mp keys h inside)).trans (build.value.saved.keys i)
    · simpa only [Radix.encode,List.length_map,ord.length] using ids

end CVPRelease.RootPass
