# Local BSD arithmetic in Lean

[LocalReplay.lean](LocalReplay.lean) checks character and recurrence identities, counts, and selected witnesses. [Benchmarks.lean](Benchmarks.lean) checks small point counts and consequences of supplied integer bounds. Both use Std with Lean 4.34.1.

[Compiler and axiom receipt](local.log) lists 16 audited declarations. [Kernel replay receipt](finish.log) records both modules. To inspect them, compile each module in this directory with the pinned toolchain, for example

    LEAN_PATH=. lean -t0 -DwarningAsError=true -o LocalReplay.olean LocalReplay.lean
    LEAN_PATH=. leanchecker LocalReplay

Repeat for Benchmarks. The analytic interval inputs, theorems connecting the counts to ranks, and full BSD are outside these local declarations.
