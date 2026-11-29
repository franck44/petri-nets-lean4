# Petri Nets in Lean 4

[![Lean v4.36.0-rc2](https://img.shields.io/badge/Lean-v4.36.0--rc2-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0-rc2)
[![Mathlib 079459b](https://img.shields.io/badge/Mathlib-079459b-blue)](https://github.com/leanprover-community/mathlib4/commit/079459b14868f2c41fe80848321a4f152c8739b3)
[![CSLib e37c15a](https://img.shields.io/badge/CSLib-e37c15a-blue)](https://github.com/leanprover/cslib/commit/e37c15a8320f4c6ece5750c1447ec499755ff00e)

This Lean 4 library formalises weighted place/transition (P/T) nets and
their analysis. It uses Mathlib and Cslib.

## Main contributions

The library provides the foundations for defining Weighted P/T nets, their semantics, and analysis.
The main contribution is a proved Depth-First Karp-Miller algorithm.
The Karp-Miller algorithm enables to decide the _coverability problem_ for nets with finite sets of places and transitions. 

A marking $m$ _covers_ a marking $m'$, if $m' \leq m$ (pointwise ordering). 
The **coverability problem** is defined by:
> Given a an initial marking $m_0$ of a net, and a target marking $m_t$, is there a _reachable marking_ $m$ that covers  $m_t$?

The Karp-Miller algorithm computes a (provably) finite _tree of ω-markings_.
ω-markings  extend markings with a value that represents _unboundedness_, called ω.
An ω-marking like `(1, ω, 3)` represents a set of concrete markings `(1, v, 3)`where the first place has 1 token, the second place has an arbitrary number of tokens `v`, and the third place has 3 tokens.


The Karp–Miller algorithm generates a _tree of ω-markings_ that satisfies two key properties:
- **Soundness.** Every concrete marking below an ω-marking in the tree is coverable from the initial marking.
- **Completeness.** Every reachable concrete marking lies below some ω-marking in the tree.

In nurshell, the Karp-Miller algorithm computes an over-approximation (completeness) of the set of reachable concrete markings, and this over-approximation is not too coarse (soundness).

The library includes an [executable Depth-First Karp–Miller algorithm](PetriNets/KarpMiller.lean) with correctness and termination proofs. 

>[!NOTE]
> The Karp-Miller algorithm was originally defined for _Vector Addition Systems (VAS)_ in  
>
> Richard M. Karp and Raymond E. Miller, “Parallel program schemata,” *Journal of Computer and System Sciences* **3**(2), 1969, pp. 147–195. [doi:10.1016/S0022-0000(69)80011-5](https://doi.org/10.1016/S0022-0000%2869%2980011-5)
>
> VAS and Weighted P/T nets can simulate each other, and the Karp-Miller algorithm for VAS directly applies to Weighted P/T nets.

### Decidability results

For finitely many places and transitions, we can use the Karp-Miller algorithm and the finite set of tree ω-markings it computes to decide the following problems:

- **Place boundedness.** A place is _bounded_ iff every tree ω-marking has a finite token count at that place (no tree  ω-marking contains ω).
  [`WeightedNet.decidablePlaceBoundedFrom`](PetriNets/KarpMiller/Boundedness.lean)
- **Dead transitions.** A transition is _dead_ iff no tree ω-marking enables it.
  [`WeightedNet.decidableTransitionDeadFrom`](PetriNets/KarpMiller/TransitionDead.lean)
- **Simultaneous unboundedness.** A finite set of places $A$ can accumulate arbitrarily many tokens _at the same time_ iff there is a tree ω-marking that has ω at every place in the set $A$.
  [`WeightedNet.decidableSimultaneouslyUnboundedFrom`](PetriNets/KarpMiller/Boundedness.lean)
- **Finiteness of reachable markings.** The set of reachable concrete markings is _finite_ iff no tree ω-marking contains ω (equivalent to boundedness).
  [`WeightedNet.decidableFiniteReachable`](PetriNets/KarpMiller/Boundedness.lean)

### Other formalised results

- **Firing, reachability**, including weakest predecessor markings,
  monotonicity, and budgeted repetition of firing sequences.
- **Incidence matrix and state equations**, relating _firing counts_ to the total
  change in tokens.
- **Place invariants**, including their algebra, synthesis via the _kernel_
  of the incidence map, and their use in proving boundedness of a net.
- **Marking graphs**, for the semantics of nets, and properties of the net, including deadlock freedom, liveness, reversibility, and the equivalence between boundedness and finiteness.

The [examples](PetriNets/Examples) include mutual exclusion, place-invariant
synthesis, and Karp–Miller tree generation.

## Mathematical conventions

A weighted P/T net has a place type `P` and a transition type `T`.
A marking gives the state of the net and is a function `P → ℕ`.

The incidence functions `pre` and `post` describe how transitions change the marking.

```lean
pre  : P → T → ℕ
post : P → T → ℕ
```
The value zero for `pre` or `post` means that the corresponding arc is absent.
A transition `t` is enabled at a marking `m` if `pre p t ≤ m p` for every
place `p`. Firing an enabled transition consumes `pre p t` tokens and
produces `post p t` tokens at each place, giving a new marking `m'` with `m' p = m p - pre p t + post p t`.


In Lean, `Matrix P T ℕ` is definitionally a function `P → T → ℕ`, so these functions are also the pre- and post-incidence _matrices_. The integer incidence matrix `C` is oriented place-by-transition and is defined by

```text
C p t = post p t - pre p t.
```

## Building

Install the Lean toolchain through [elan](https://github.com/leanprover/elan),
then run:

```sh
lake update
lake build
```

The committed `lake-manifest.json` records the complete dependency graph.

## Versions

The project currently uses the following pinned versions:

- Lean: `v4.36.0-rc2`
- Mathlib commit:
  [`079459b14868f2c41fe80848321a4f152c8739b3`](https://github.com/leanprover-community/mathlib4/commit/079459b14868f2c41fe80848321a4f152c8739b3)
- Cslib commit:
  [`e37c15a8320f4c6ece5750c1447ec499755ff00e`](https://github.com/leanprover/cslib/commit/e37c15a8320f4c6ece5750c1447ec499755ff00e)

The Lean version is specified in `lean-toolchain`; the direct dependency commits are specified in `lakefile.toml`.

## References

The definitions, terminology, and standard results are guided principally by:


- Wolfgang Reisig, *Understanding Petri Nets: Modeling Techniques, Analysis
  Methods, Case Studies*, Springer, 2013.
  [doi:10.1007/978-3-642-33278-4](https://doi.org/10.1007/978-3-642-33278-4)
  The version used for this project is the English translation made available
  by the author on
  [ResearchGate](https://www.researchgate.net/publication/266860206_Understanding_Petri_nets_Modeling_techniques_analysis_methods_case_studies_Translated_from_the_German_by_the_author).
- Tadao Murata, “Petri Nets: Properties, Analysis and Applications,”
  *Proceedings of the IEEE* **77**(4), 1989, pp. 541–580.
  [doi:10.1109/5.24143](https://doi.org/10.1109/5.24143)
  The version used for this project is available as a
  [PDF from Universidade Federal de Campina Grande](https://www.dsc.ufcg.edu.br/~abrantes/CursosAnteriores/MVSRP/murata89.pdf).

Individual Lean modules give more precise references where a definition or result is introduced.

## AI assistance

I use OpenAI Codex (GPT-6.2 Sol/light) to help with formalisation and Lean syntax, and to generate small code snippets. I reviewed and edited the code, added descriptive documentation, and contributed original proofs, including the soundness proof.

I take responsibility for the definitions, theorem statements, proofs, examples and documentation in this repository.

## License

Copyright © 2026 Franck Cassez.

Released under the Apache License 2.0. See [LICENSE](LICENSE).
