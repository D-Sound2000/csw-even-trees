---
name: plan-math-search
description: Design, execute, and reassess exact investigations of finite mathematical conjectures, including graph enumeration, witness discovery, and structural proof attempts.
---
Turn the approved statement into a predicate on explicit admissible objects. Write its logical negation. Identify whether one witness suffices or whether a universal implication must be proved. Keep the conventions, quantifiers, parameter range and encoding in the handoff.

For each proposed branch, name the mathematical reason it could work, the smallest informative experiment, its cost, and what observation should end it. In graph problems consider components, complements, degree sequences, symmetry, and forbidden induced configurations. In discrete arithmetic consider congruences, monotonicity, parity, factorizations, and joining exact partial sums. Use a reduction only after specifying which direction of implication it preserves. An unproved restriction is a hunting heuristic. It never licenses an exhaustive conclusion.

Compare the reduced search against a naive oracle on tiny instances. Count objects before and after filtering, report the units of coverage, record seeds and boundaries, and distinguish canonical representatives from labeled objects. When a generator omits isomorphic copies, establish that the tested property is invariant and that every needed orbit occurs. A hash collision, solver timeout or floating-point equality cannot decide an exact claim.

Return a compact witness and mathematical explanation, or state exactly what the finite experiment rules out. Preserve the script, input, output and failed branches. Reduce a witness only while the complete hypothesis-and-failure predicate remains true. Minimality is a separate claim requiring evidence.

Reassess after each decisive observation. If all viable candidates now fail the same condition, isolate that obstruction as a lemma or change construction family. If the scan grows faster than its informative coverage, stop and try a structural reduction. Write down the next experiment that could change the conclusion, with a falsifiable stopping rule.
