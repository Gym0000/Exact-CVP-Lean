module

public import LinftySVP.WordRAM.Procedures

@[expose] public section


/-! # Fixed code generation from the public integer RAM

Virtual data occupies the dense lane-zero descriptor table, magnitudes lane
one and all compiler registers lane two. The source PC is an actual private
native word. Source indirect addresses are decoded from the positive part,
matching `Int.toNat` even for negative source pointers.

This file defines the shared dispatcher. The companion modules prove local
arithmetic, literal, memory, jump and random-bit implementations. The dispatcher
definition itself does not assert a whole-program compiler theorem.
-/

namespace LinftySVP.WordRAM.Compiler

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

abbrev SourceInstr := Algorithm.Instr
end LinftySVP.WordRAM.Compiler
