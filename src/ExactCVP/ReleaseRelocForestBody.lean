import ExactCVP.ReleaseRelocForestPrograms

/-!
# Installation of the auxiliary body

The earlier fragment is a parameter. Its size determines the chart entry.
All other addresses are obtained by linking the actual component lists.
-/

namespace CVPRelease.RelocForest

open LinftySVP.Algorithm (Program Instr)
open ForestLoop (Kernel)
open Guest (Placed)
open GaussRAM (relocate)

/-- The suffix following the projected entry, with no hard-coded link offsets. -/
def auxiliary : Kernel :=
  chain AuxChart.program (chain AuxPublish.program AuxWalk.program)

/-- Link the caller's assembler to the three resolved kernels. -/
def body (earlier : Kernel) : Kernel := chain earlier auxiliary

/-- The list to be relocated when the caller supplies only its origin image. -/
def origin (earlier : Program) : Program := earlier ++ auxiliary earlier.length

theorem auxiliary_relocatable : Relocatable auxiliary :=
  aux_chart.chain (aux_publish.chain aux_walk)

theorem body_relocatable {earlier : Kernel} (he : Relocatable earlier) :
    Relocatable (body earlier) := he.chain auxiliary_relocatable

theorem body_origin (earlier : Kernel) : body earlier 0 = origin (earlier 0) := by
  rw [body, chain, Nat.zero_add, origin]

theorem auxiliary_eq (pc : ℕ) :
    auxiliary pc = AuxChart.program pc ++
      (AuxPublish.program (pc + 223) ++ AuxWalk.program (pc + 271)) := by
  rw [auxiliary, chain, AuxChart.length, chain, AuxPublish.length]

theorem auxiliary_length (pc : ℕ) : (auxiliary pc).length = 3931 := by
  rw [auxiliary_eq, List.length_append, List.length_append, AuxChart.length,
    AuxPublish.length, AuxWalk.length]

theorem body_length (earlier : Kernel) (pc : ℕ) :
    (body earlier pc).length = (earlier pc).length + 3931 := by
  rw [body, chain, List.length_append, auxiliary_length]

variable {earlier : Program} {P : Program} {base pc : ℕ}

theorem origin_eq (size : earlier.length = 1082) :
    origin earlier = earlier ++ (AuxChart.program 1082 ++
      (AuxPublish.program 1305 ++ AuxWalk.program 1353)) := by
  rw [origin, size, auxiliary_eq]

theorem origin_length (size : earlier.length = 1082) : (origin earlier).length = 5013 := by
  rw [origin, List.length_append, auxiliary_length, size]

/-- Even a jump inside the earlier fragment is relocated. The destination
can be in the suffix or at the external continuation. -/
theorem map_origin (earlier : Program) (base : ℕ) :
    (origin earlier).map (relocate base) =
      earlier.map (relocate base) ++ auxiliary (base + earlier.length) := by
  rw [origin, List.map_append, auxiliary_relocatable base earlier.length]

/-- Exact absolute assembly of the installed 5013 instructions. -/
theorem map_body (size : earlier.length = 1082) (base : ℕ) :
    (origin earlier).map (relocate base) = earlier.map (relocate base) ++
      (AuxChart.program (base + 1082) ++
       (AuxPublish.program (base + 1305) ++ AuxWalk.program (base + 1353))) := by
  rw [map_origin, size, auxiliary_eq]

/-- The assembler interface also works when the earlier fragment is
already resolved at an arbitrary nonzero PC. -/
theorem map_from_pc {entry : Kernel} (he : Relocatable entry)
    (size : (entry pc).length = 1082) (base : ℕ) :
    (body entry pc).map (relocate base) = entry (base + pc) ++
      (AuxChart.program (base + pc + 1082) ++
       (AuxPublish.program (base + pc + 1305) ++ AuxWalk.program (base + pc + 1353))) := by
  rw [← body_relocatable he base pc, body, chain, he.length_add base pc, size, auxiliary_eq]

/-- Four consecutive sites in a single host. The first list may contain
arbitrary instructions, including jumps into other sites. -/
structure Sites (P : Program) (base : ℕ) (earlier : Program) : Prop where
  entry : Placed P base (earlier.map (relocate base))
  chart : Placed P (base + 1082) (AuxChart.program (base + 1082))
  publish : Placed P (base + 1305) (AuxPublish.program (base + 1305))
  walk : Placed P (base + 1353) (AuxWalk.program (base + 1353))

theorem body_sites (size : earlier.length = 1082)
    (site : Placed P base ((origin earlier).map (relocate base))) :
    Sites P base earlier := by
  rw [map_body size] at site
  have tail := Compile.placed_right site
  rw [List.length_map, size] at tail
  have publish := Compile.placed_right tail
  rw [AuxChart.length] at publish
  have walk := Compile.placed_right publish
  rw [AuxPublish.length] at walk
  exact ⟨Compile.placed_left site, Compile.placed_left tail, Compile.placed_left publish, walk⟩

/-- Split or reassemble a physical placement without assuming anything
about the rest of the host. -/
theorem placed_append_iff {a b : Program} :
    Placed P pc (a ++ b) ↔ Placed P pc a ∧ Placed P (pc + a.length) b := by
  refine ⟨fun h => ⟨Compile.placed_left h, Compile.placed_right h⟩, ?_⟩
  rintro ⟨left, right⟩ i hi
  rw [List.length_append] at hi
  by_cases first : i < a.length
  · rw [List.getElem?_append_left first, left i first]
  · rw [List.getElem?_append_right (by omega), ← right (i - a.length) (by omega)]
    congr 1
    omega

theorem body_placed_iff (size : earlier.length = 1082) :
    Placed P base ((origin earlier).map (relocate base)) ↔ Sites P base earlier := by
  refine ⟨body_sites size, fun h => ?_⟩
  rw [map_body size, placed_append_iff, List.length_map, size, placed_append_iff,
    AuxChart.length, placed_append_iff, AuxPublish.length]
  exact ⟨h.entry, h.chart, h.publish, h.walk⟩

theorem Sites.entry_fetch (h : Sites P base earlier) (size : earlier.length = 1082) :
    P[base]? = earlier[0]?.map (relocate base) :=
  fetch_installed (j := 0) h.entry (by rw [size]; decide)

theorem Sites.entry_op (h : Sites P base earlier) {i : Instr}
    (op : earlier[0]? = some i) : P[base]? = some (relocate base i) :=
  fetch_op h.entry op

theorem Sites.switch (h : Sites P base earlier) : SwitchFetch P false (base + 1353) :=
  (walk_sites h.walk).2.1

theorem Sites.finish (h : Sites P base earlier) :
    Placed P (base + 4528) (AuxFinish.program (base + 4528)) :=
  (walk_sites h.walk).2.2.2.1

/-- Each internal handoff lands on the actual first instruction there. -/
theorem Sites.entries (h : Sites P base earlier) :
    P[base + 1082]? = some (.const 20 0) ∧
    P[base + 1305]? = some (.const 20 0) ∧
    P[base + 1353]? = some (.jmpPos 150 (base + 2636)) ∧
    P[base + 1354]? = some (.const 117 0) ∧
    P[base + 2636]? = some (.const 117 0) ∧
    P[base + 4528]? = some (.const 20 8) := by
  have sw := h.switch
  exact ⟨h.chart 0 (by rw [AuxChart.length]; decide),
    h.publish 0 (by rw [AuxPublish.length]; decide), sw.dispatch,
    sw.vacantInit 0 (by rw [ForestArgs.image_length]; decide),
    sw.freshInit 0 (by rw [ForestArgs.image_length]; decide),
    h.finish 0 (by rw [AuxFinish.program_length]; decide)⟩

/-- Both loop exits and both backedges in the coordinates of the whole
body. The vacant loop takes an additional skip over the fresh loop. -/
theorem Sites.jumps (h : Sites P base earlier) :
    P[base + 1441]? = some (.jmpPos 119 (base + 1443)) ∧
    P[base + 1442]? = some (.jmpPos 113 (base + 2635)) ∧
    P[base + 2634]? = some (.jmpPos 113 (base + 1441)) ∧
    P[base + 2635]? = some (.jmpPos 113 (base + 4528)) ∧
    P[base + 2723]? = some (.jmpPos 119 (base + 2725)) ∧
    P[base + 2724]? = some (.jmpPos 113 (base + 4528)) ∧
    P[base + 4527]? = some (.jmpPos 113 (base + 2723)) := by
  have sw := h.switch
  exact ⟨sw.vacantTest, sw.vacantExit, sw.vacantBack, sw.skip,
    sw.freshTest, sw.freshExit, sw.freshBack⟩

theorem exit_labels (base : ℕ) :
    base + 1082 + (AuxChart.program (base + 1082)).length = base + 1305 ∧
    base + 1305 + (AuxPublish.program (base + 1305)).length = base + 1353 ∧
    ForestSwitch.exitPC false (base + 1353) = base + 4528 ∧
    base + 4528 + (AuxFinish.program (base + 4528)).length = base + 5013 ∧
    base + 1353 + (AuxWalk.program (base + 1353)).length = base + 5013 := by
  rw [AuxChart.length, AuxPublish.length, exit_eq, AuxFinish.program_length, AuxWalk.length]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A nonempty placement bounds its successor, without requiring a
continuation or a halt instruction at that address. -/
theorem placed_fits {code : Program} (site : Placed P pc code) (ne : 0 < code.length) :
    pc + code.length ≤ P.length := by
  have last := site (code.length - 1) (by omega)
  by_contra! bad
  rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem (by omega)] at last
  contradiction

theorem Sites.fits (h : Sites P base earlier) : base + 5013 ≤ P.length := by
  have fits := placed_fits h.walk (by rw [AuxWalk.length]; decide)
  rw [AuxWalk.length] at fits
  exact fits

theorem continuation {rest : Program} (size : earlier.length = 1082)
    (site : Placed P base ((origin earlier).map (relocate base) ++ rest)) :
    Sites P base earlier ∧ Placed P (base + 5013) rest := by
  have cont := Compile.placed_right site
  rw [List.length_map, origin_length size] at cont
  exact ⟨body_sites size (Compile.placed_left site), cont⟩

/-- The boundary fetch belongs to the caller, including the case of an
empty continuation. No padding or extra instruction has been inserted. -/
theorem host_boundary (before rest : Program) (size : earlier.length = 1082) (i : ℕ) :
    (before ++ ((origin earlier).map (relocate before.length) ++ rest))[
      before.length + 5013 + i]? = rest[i]? := by
  have boundary := fetch_boundary before ((origin earlier).map (relocate before.length)) rest i
  rwa [List.length_map, origin_length size] at boundary

#print axioms auxiliary
#print axioms body
#print axioms origin
#print axioms auxiliary_relocatable
#print axioms body_relocatable
#print axioms body_origin
#print axioms auxiliary_eq
#print axioms auxiliary_length
#print axioms body_length
#print axioms origin_eq
#print axioms origin_length
#print axioms map_origin
#print axioms map_body
#print axioms map_from_pc
#print axioms Sites
#print axioms body_sites
#print axioms placed_append_iff
#print axioms body_placed_iff
#print axioms Sites.entry_fetch
#print axioms Sites.entry_op
#print axioms Sites.switch
#print axioms Sites.finish
#print axioms Sites.entries
#print axioms Sites.jumps
#print axioms exit_labels
#print axioms placed_fits
#print axioms Sites.fits
#print axioms continuation
#print axioms host_boundary

end CVPRelease.RelocForest
