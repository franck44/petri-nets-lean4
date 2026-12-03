/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.KarpMiller.TreeView
public meta import PetriNets.NetView
public meta import PetriNets.KarpMiller.TreeView

/-!
# Examples: executing the Karp–Miller algorithm

Provides two examples of Karp–Miller tree construction and Graphviz DOT output.

* The bounded net moves a single token back and forth between two places.
  Returning to the initial marking produces a leaf in the covering tree.
* The unbounded net cycles between two control places. Each completed cycle
  adds a token to the buffer. When the cycle returns to its starting control
  place, acceleration sets the buffer to ω. A repeated marking is a leaf.
-/

@[expose] public section

namespace PetriNet.KarpMillerExample

/-! ## Bounded loop -/

namespace Bounded

/-- The two places between which the token moves. -/
abbrev P := Fin 2

/-- Transition 0 moves the token from place 0 to 1, and transition 1 moves it back. -/
abbrev T := Fin 2

/-- Each transition consumes one token at its source and produces one at its destination. -/
def net : WeightedNet P T where
  pre p t := if p = t then 1 else 0
  post p t := if p = t then 0 else 1

/-- Start with one token at place 0. -/
def initial : Marking P := fun p => if p = 0 then 1 else 0

/-- Render the bounded net's covering tree as Graphviz DOT. -/
def dot : String :=
  (KarpMiller.karpMillerDFS net (KarpMiller.Branch.root initial)).toDot

#eval IO.println (net.toDot initial)
#eval IO.println dot

end Bounded

/-! ## Unbounded loop -/

namespace Unbounded

/-- Places 0, 1, and 2 are ready, busy, and buffer, respectively. -/
abbrev P := Fin 3

/-- Transition 0 starts a cycle and transition 1 finishes it. -/
abbrev T := Fin 2

scoped instance : ToString P := ⟨fun p => match p.val with
  | 0 => "ready"
  | 1 => "busy"
  | _ => "buffer"⟩

scoped instance : ToString T := ⟨fun t => if t = 0 then "start" else "finish"⟩

/-- The control token cycles from ready to busy and back again. -/
def net : WeightedNet P T where
  pre p t := match p.val, t.val with
    | 0, 0 | 1, 1 => 1
    | _, _ => 0
  post p t := match p.val, t.val with
    | 1, 0 | 0, 1 | 2, 1 => 1
    | _, _ => 0

/-- Start ready with an empty buffer. -/
def initial : Marking P := fun p => if p = 0 then 1 else 0

/-- Render the unbounded net's covering tree as Graphviz DOT. -/
def dot : String :=
  (KarpMiller.karpMillerDFS net (KarpMiller.Branch.root initial)).toDot

#eval IO.println (net.toDot initial)
#eval IO.println dot

end Unbounded

end PetriNet.KarpMillerExample
