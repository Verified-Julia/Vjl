import ModularLoop.Invariant

namespace ModularLoop

vjl_program

theorem count_steps.loop1.proof : count_steps.loop1.Obligations := by vjl_auto2

theorem verified : Claims := by vjl_verify

end ModularLoop
