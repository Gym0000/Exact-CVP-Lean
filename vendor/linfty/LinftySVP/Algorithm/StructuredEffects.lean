module

public import LinftySVP.Algorithm.StructuredMemory
public import LinftySVP.Algorithm.StructuredSpec
public import LinftySVP.Implementation.RepresentationBounds

@[expose] public section


/-! Public source-effect equations for charged deterministic atoms and blocks.
Consumers may simplify these equations without opening machine instructions,
program counters, or operational `step`. -/

noncomputable section

namespace LinftySVP.Algorithm.Structured

@[simp] theorem Deterministic.atom_memory (control : ℕ) (op : Op)
    (h : ∀ d, op ≠ .fairBit d) (s : State) :
    ((Deterministic.atom control op h).result s).mem = op.eval s.mem false := rfl

@[simp] theorem Deterministic.atom_time (control : ℕ) (op : Op)
    (h : ∀ d, op ≠ .fairBit d) (s : State) :
    ((Deterministic.atom control op h).result s).time =
      s.time + instructionCost s.mem op.instruction := rfl

end LinftySVP.Algorithm.Structured
