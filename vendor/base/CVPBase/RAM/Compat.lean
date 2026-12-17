/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPMachine.Algorithm.SpaceFromTime
public import CVPMachine.Algorithm.Structured

/-!
# Source compatibility for users of the isolated machine

These are name-resolution aliases only. They introduce no declarations
in either upstream namespace. A real upstream declaration takes precedence
over a legacy alias in a mixed import. Use `CVPMachine.Algorithm`
and `CVPMachine.RAM` to unambiguously refer to this implementation.
-/

public section

namespace FasterSVP.RAM

export CVPMachine.RAM
  (bits bitsN Instr Program State space coin step run init prob step_halted run_halted run_add
   step_mono run_mono run_time_mono run_mono_halted)

end FasterSVP.RAM

namespace FasterSVP.RAM.Instr

export CVPMachine.RAM.Instr
  (cost exec const add sub mul ediv emod load store jmpPos randBit halt)

end FasterSVP.RAM.Instr

namespace FasterSVP.RAM.State

export CVPMachine.RAM.State
  (advance mk pc mem halted time peak)

end FasterSVP.RAM.State

namespace LinftySVP.Algorithm

export CVPMachine.Algorithm
  (Memory Program State Instr step run init space bits addressBits instructionCost coin
   WellFormed run_zero run_one run_add Execution mem_support_run_iff_execution step_halted
   run_halted run_add_fuel_of_halted run_fuel_independent run_resources_mono
   init_wellFormed advance_wellFormed step_wellFormed update_zero_eq_erase space_erase_le
   space_update_zero_le space_update_le constState step_const step_halt deterministicState
   step_deterministic exec_space_growth step_peak_time_invariant run_peak_time_invariant
   peak_le_initial_plus_twice_elapsed peak_le_input_plus_twice_time
   everyExecution_of_halt_legal_time loadBits_support_subset space_loadBits_le loadBits
   WellFormedBuffer readBits loadBits_header loadBits_bit loadBits_wellFormed
   readBits_loadBits buffer_length_le_space execute EveryExecution)

end LinftySVP.Algorithm

namespace LinftySVP.Algorithm.EveryExecution

export CVPMachine.Algorithm.EveryExecution
  (on_execution)

end LinftySVP.Algorithm.EveryExecution

namespace LinftySVP.Algorithm.Execution

export CVPMachine.Algorithm.Execution
  (refl cons)

end LinftySVP.Algorithm.Execution

namespace LinftySVP.Algorithm.Structured

export CVPMachine.Algorithm.Structured
  (Op Stmt Event locations locations_length sourceCode compileWith eventStep sourceStep
   sourceRun eventStep_eq compile_step compile_correct eventStep_time Protected
   eventStep_frame sourceStep_frame compile_frame fragment fragment_length
   compileWith_eq_fragment fragment_seq At run_atom Deterministic transfer transfer_pc
   transfer_mem transfer_running run_transfer testState testState_mem testState_pc
   fragment_ifPos fragment_whilePos loopExit run_while_false compileWith_halt)

end LinftySVP.Algorithm.Structured

namespace LinftySVP.Algorithm.Structured.At

export CVPMachine.Algorithm.Structured.At
  (left right self first second whileParts)

end LinftySVP.Algorithm.Structured.At

namespace LinftySVP.Algorithm.Structured.Deterministic

export CVPMachine.Algorithm.Structured.Deterministic
  (skip atom mk result steps result_pc result_running correct)

end LinftySVP.Algorithm.Structured.Deterministic

namespace LinftySVP.Algorithm.Structured.Event

export CVPMachine.Algorithm.Structured.Event
  (instruction cost writeAddress op test stop)

end LinftySVP.Algorithm.Structured.Event

namespace LinftySVP.Algorithm.Structured.Op

export CVPMachine.Algorithm.Structured.Op
  (instruction eval writeAddress registers eval_preserves const add sub mul ediv emod load
   store fairBit)

end LinftySVP.Algorithm.Structured.Op

namespace LinftySVP.Algorithm.Structured.Stmt

export CVPMachine.Algorithm.Structured.Stmt
  (registers size skip atom seq ifPos whilePos)

end LinftySVP.Algorithm.Structured.Stmt
